-- Prove2me | Definitions.hex_d9.hex_2a.Def_NCTBatch129
-- name    : NCTBatch129
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:30:32.963093+00:00
-- url     : https://prove2.me/theorems/d92a6fdd-45d1-560d-b157-8ca290e0ed3c
-- title:
--   Unary loops and local extensions of a bipartite model
-- statement:
--   Bounded unary loops implement the finite parameter operations. On the strategy side a local ancillary register gives a dilation preserving the designated state expectations. Isomorphisms of models allow these expectations to be transported.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/ModelReading.lean
--   Companion modules in the same revision include MIPRE.Foundations.Pipeline.UnaryArith, MIPRE.Foundations.AncillaDilation, MIPRE.Foundations.ModelIso.

import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_38.hex_95.Def_NCTBatch091
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_7c.hex_69.Def_NCTBatch111
import Definitions.hex_94.hex_2d.Def_NCTBatch125
import Definitions.hex_37.hex_6d.Def_NCTBatch090

/- MIPRE.Foundations.Pipeline.UnaryArith -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Unary arithmetic by loops

The routines the pipeline's parameter computations need, whose running time is polynomial in the
*value* of their input rather than its size: writing a binary number in unary (`toUnaryProg`)
and raising a unary number to a binary power (`powProg`). Both are `whileProg` loops
(`MIPRE/Foundations/Cost/While`) of polynomial-time steps.
-/

namespace MIPRE.Pipeline

open Cost Cost.PolyTimeFun CL.Detyping.Program LowDegree.DegreeArithmetic

/-- A unary numeral, read off its encoding. -/
noncomputable def readUnary : PolyTimeFun Data Unary :=
  (map (const ())).comp (ofEncodeEq rawList encode_rawList)

theorem rawList_encode {α : Type*} [SizedEncoding α] (l : List α) :
    rawList (encode l) = l.map encode := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [encode_list_cons]; simp only [rawList, ih, List.map_cons]

@[simp] theorem readUnary_encode (u : Unary) : readUnary (encode u) = u := by
  change (rawList (encode u)).map (fun _ => ()) = u
  rw [rawList_encode, List.map_map]
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.map_cons, ih]

/-! ## Binary to unary -/

/-- One step of the conversion, on `(x, acc)`: stop with `acc` at `x = 0`, else move one unit. -/
noncomputable def toUnaryStep : PolyTimeFun Data (Bool × Data) :=
  let x := readNat.comp treeHead
  let acc := readUnary.comp treeTail
  ite (ap₂ SAT.ArrayProg.eqNat x (const 0)) ((const false).pair (encoded.comp acc))
    ((const true).pair (encoded.comp ((predN.comp x).pair ((const ()).cons acc))))

theorem toUnaryStep_zero (acc : Unary) :
    toUnaryStep (encode ((0 : ℕ), acc)) = (false, encode acc) := by
  simp [toUnaryStep, encode_prod, readNat_encode]

theorem toUnaryStep_succ (x : ℕ) (acc : Unary) :
    toUnaryStep (encode (x + 1, acc)) = (true, encode (x, () :: acc)) := by
  simp [toUnaryStep, encode_prod, readNat_encode]

/-- **Binary to unary**: `encode x ↦ encode (unary x)`. -/
noncomputable def toUnaryProg : Prog :=
  seqProg (encoded.comp ((readNat).pair (const ([] : Unary)))).code (whileProg toUnaryStep)

theorem toUnaryProg_closed : toUnaryProg.WellScoped 1 :=
  seqProg_closed (PolyTimeFun.closed _) (whileProg_closed _)

theorem toUnaryProg_runs (x : ℕ) : ∃ t, toUnaryProg.Runs (encode x) (encode (unary x)) t := by
  obtain ⟨t₀, -, h₀⟩ := (encoded.comp ((readNat).pair (const ([] : Unary)))).computes (encode x)
  have hi : (encoded.comp ((readNat).pair (const ([] : Unary)))) (encode x) =
      encode (x, ([] : Unary)) := by simp [readNat_encode]
  rw [hi] at h₀
  obtain ⟨t, -, hrun⟩ := whileProg_runs toUnaryStep x (fun i => encode (x - i, unary i))
    (encode (unary x)) (fun i hi => by
      obtain ⟨y, hy⟩ : ∃ y, x - i = y + 1 := ⟨x - i - 1, by omega⟩
      rw [hy, toUnaryStep_succ, show x - (i + 1) = y by omega]
      simp [unary, List.replicate_succ])
    (by simp only [Nat.sub_self, toUnaryStep_zero])
  exact ⟨_, seqProg_runs (whileProg_closed _) h₀ (by simpa [unary] using hrun)⟩

/-! ## Powers -/

/-- One step of the power, on `(e, acc, b)`: stop with `acc` at `e = 0`, else multiply by `b`. -/
noncomputable def powStep : PolyTimeFun Data (Bool × Data) :=
  let e := readNat.comp treeHead
  let acc := readUnary.comp (treeHead.comp treeTail)
  let b := readUnary.comp (treeTail.comp treeTail)
  ite (ap₂ SAT.ArrayProg.eqNat e (const 0)) ((const false).pair (encoded.comp acc))
    ((const true).pair (encoded.comp ((predN.comp e).pair ((mulUnaryProg.comp (acc.pair b)).pair
      b))))

theorem powStep_zero (acc b : Unary) :
    powStep (encode ((0 : ℕ), acc, b)) = (false, encode acc) := by
  simp [powStep, encode_prod, readNat_encode]

theorem powStep_succ (e : ℕ) (acc b : Unary) :
    powStep (encode (e + 1, acc, b)) = (true, encode (e, unary (acc.length * b.length), b)) := by
  simp [powStep, encode_prod, readNat_encode]

/-- **The power**: `encode (b, e) ↦ encode (unary (|b|^e))`. -/
noncomputable def powProg : Prog :=
  seqProg (encoded.comp ((readNat.comp treeTail).pair ((const (unary 1)).pair
    (readUnary.comp treeHead)))).code (whileProg powStep)

theorem powProg_closed : powProg.WellScoped 1 :=
  seqProg_closed (PolyTimeFun.closed _) (whileProg_closed _)

theorem powProg_runs (b : Unary) (e : ℕ) :
    ∃ t, powProg.Runs (encode (b, e)) (encode (unary (b.length ^ e))) t := by
  obtain ⟨t₀, -, h₀⟩ := (encoded.comp ((readNat.comp treeTail).pair ((const (unary 1)).pair
    (readUnary.comp treeHead)))).computes (encode (b, e))
  have hi : (encoded.comp ((readNat.comp treeTail).pair ((const (unary 1)).pair
      (readUnary.comp treeHead)))) (encode (b, e)) = encode (e, unary 1, b) := by
    simp [encode_prod, readNat_encode]
  rw [hi] at h₀
  obtain ⟨t, -, hrun⟩ := whileProg_runs powStep e
    (fun i => encode (e - i, unary (b.length ^ i), b)) (encode (unary (b.length ^ e)))
    (fun i hi => by
      obtain ⟨y, hy⟩ : ∃ y, e - i = y + 1 := ⟨e - i - 1, by omega⟩
      rw [hy, powStep_succ, show e - (i + 1) = y by omega, length_unary, pow_succ])
    (by simp only [Nat.sub_self, powStep_zero])
  exact ⟨_, seqProg_runs (whileProg_closed _) h₀ (by simpa using hrun)⟩

/-! ## Stages -/

/-- A stage of a routine: split the input into an argument and a context, run `p` on the
argument, and combine the context with its answer. -/
noncomputable def stageProg (pre : PolyTimeFun Data Data) (p : Prog)
    (post : PolyTimeFun (Data × Data) Data) : Prog :=
  seqProg pre.code (Prog.callWithContext p post)

theorem stageProg_closed (pre : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) : (stageProg pre p post).WellScoped 1 :=
  seqProg_closed pre.closed (Prog.callWithContext_closed hp post)

theorem stageProg_runs (pre : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1)
    (post : PolyTimeFun (Data × Data) Data) (X a ctx r : Data) (t : ℕ)
    (hpre : pre X = .cons a ctx) (hr : p.Runs a r t) :
    ∃ t', (stageProg pre p post).Runs X (post (ctx, r)) t' := by
  obtain ⟨t₀, -, h₀⟩ := pre.computes X
  rw [encode_data, hpre] at h₀
  obtain ⟨t₁, h₁⟩ := Prog.callWithContext_runs hp post a ctx r t hr
  exact ⟨_, seqProg_runs (Prog.callWithContext_closed hp post) h₀ h₁⟩

end MIPRE.Pipeline

end

/- MIPRE.Foundations.AncillaDilation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# A one-sided ancilla, and the fixed-state dilation in a bipartite model

Introspection's adaptive inductions replace a measurement of the first player by a projective one
acting on the old space and a fresh ancilla, prepared in one fixed state for every question
(`MIPRE.Introspection.extVecA` in the matrix analysis). In a bipartite model
(Phase 4 of `planning/mipco-track.md`):

* **The one-sided extension** `BipartiteModel.expandA M t₀`: the first player's register `T`,
  in the basis state `t₀`; the first player's algebra becomes the `T × T` matrices over `𝒜`, the
  second player's is unchanged, acting as `1 ⊗ b`. The state is `M.ψ ⊗ e_{t₀}`
  (`OperatorMatrix.emb`), so a quadratic form, a Born probability or a squared state norm on the
  extension is the one of the `(t₀, t₀)` entry, or of the `t₀`-th column
  (`qform_expandA`, `bornProb_expandA`, `stateSqNorm_expandA`).
* **The inert embedding** `BipartiteModel.inertA M t₀`, a local isometry `M → M.expandA t₀`
  carrying the state to the state, with the first player's operator `a` becoming `a ⊗ 1`.
* **Local isometries extend along registers** (`LocalIsometry.expand`), so the inert embedding
  of the ancilla is one of the register models too.

The fixed-state dilation itself is `MIPRE.exists_pvm_dilation`
(`MIPRE/Foundations/KrausDilation.lean`), in the first player's algebra.
-/

noncomputable section

namespace MIPRE

open Matrix OperatorMatrix
open scoped InnerProductSpace

section Hom

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The constant diagonal `X ↦ X ⊗ 1`, as a unital `⋆`-homomorphism. -/
def diagStarAlgHom : R →⋆ₐ[ℂ] Matrix α α R where
  toFun X := diagonal fun _ => X
  map_one' := diagonal_one
  map_mul' X Y := (diagonal_mul_diagonal _ _).symm
  map_zero' := diagonal_zero
  map_add' X Y := (diagonal_add _ _).symm
  commutes' r := by
    rw [Matrix.algebraMap_eq_diagonal]
    rfl
  map_star' X := by
    show diagonal (fun _ => star X) = star (diagonal fun _ => X)
    rw [star_eq_conjTranspose, diagonal_conjTranspose]
    rfl

@[simp]
theorem diagStarAlgHom_apply (X : R) : diagStarAlgHom (α := α) X = diagonal fun _ => X := rfl

end Hom

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- **The one-sided ancilla extension**: a register `T` for the first player only, in the basis
state `t₀`. The space is `H ⊗ ℂ^T`, the state `ψ ⊗ e_{t₀}`, the first player's operators the
`T × T` matrices over `𝒜`, and the second player's `b` acts as `1 ⊗ b`. -/
def expandA (M : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T) :
    BipartiteModel (Matrix T T 𝒞) (Matrix T T 𝒜) ℬ where
  H := Ampl T M.H
  ψ := emb t₀ M.ψ
  π := toCLMStarAlgHom.comp (mapMatrixStarAlgHom M.π)
  πA := mapMatrixStarAlgHom M.πA
  πB := diagStarAlgHom.comp M.πB
  commute X b := by
    show _ * _ = _ * _
    ext t s
    simp only [mapMatrixStarAlgHom_apply, StarAlgHom.comp_apply, diagStarAlgHom_apply,
      mul_diagonal, diagonal_mul, map_apply]
    exact (M.commute _ _).eq

variable (M : BipartiteModel 𝒞 𝒜 ℬ) (t₀ : T)

theorem expandA_πA (X : Matrix T T 𝒜) : (M.expandA t₀).πA X = X.map M.πA := rfl

theorem expandA_πB (b : ℬ) : (M.expandA t₀).πB b = diagonal fun _ => M.πB b := rfl

/-- The norm of the extended state is the norm of the state. -/
theorem norm_expandA_ψ : ‖(M.expandA t₀).ψ‖ = ‖M.ψ‖ := norm_emb t₀ M.ψ

/-- An operator matrix on an embedded vector: its `t₀`-th column. -/
theorem toCLM_emb_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : Matrix T T (H →L[ℂ] H)) (ξ : H) (t : T) :
    (toCLM N (emb t₀ ξ) : Ampl T H) t = N t t₀ ξ := by
  rw [toCLM_apply, Finset.sum_eq_single t₀]
  · rw [emb_apply_self]
  · intro s _ hs
    rw [emb_apply_of_ne hs, map_zero]
  · intro h
    exact absurd (Finset.mem_univ t₀) h

/-- **The quadratic form of the extension is that of the `(t₀, t₀)` entry.** -/
theorem qform_expandA (Z : Matrix T T 𝒞) : (M.expandA t₀).qform Z = M.qform (Z t₀ t₀) := by
  show (⟪emb t₀ M.ψ, toCLM (Z.map M.π) (emb t₀ M.ψ)⟫_ℂ).re = (⟪M.ψ, M.π (Z t₀ t₀) M.ψ⟫_ℂ).re
  rw [inner_emb_toCLM_emb, map_apply]

/-- **The squared state norm of the extension is that of the `t₀`-th column.** -/
theorem snorm_sq_expandA (Z : Matrix T T 𝒞) :
    (M.expandA t₀).snorm Z ^ 2 = ∑ t, M.snorm (Z t t₀) ^ 2 := by
  show ‖(toCLM (Z.map M.π) (emb t₀ M.ψ) : Ampl T M.H)‖ ^ 2 = ∑ t, ‖M.π (Z t t₀) M.ψ‖ ^ 2
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun t _ => by rw [toCLM_emb_apply, map_apply]

/-- **A Born probability on the extension is that of the `(t₀, t₀)` entry.** -/
theorem bornProb_expandA (X : Matrix T T 𝒜) (b : ℬ) :
    (M.expandA t₀).bornProb X b = M.bornProb (X t₀ t₀) b := by
  rw [bornProb, qform_expandA, bornProb]
  congr 1
  rw [expandA_πA, expandA_πB, mul_diagonal, map_apply]

/-- **The first player's squared state norm on the extension**: that of the `t₀`-th column. -/
theorem stateSqNorm_expandA (X : Matrix T T 𝒜) :
    (M.expandA t₀).stateSqNorm X = ∑ t, M.stateSqNorm (X t t₀) := by
  rw [stateSqNorm, stateNorm, snorm_sq_expandA]
  rfl

/-! ## Components -/

/-- The Hilbert space of a one-sided extension is the `ℓ²` sum. -/
def amplA : (M.expandA t₀).H ≃ₗᵢ[ℂ] Ampl T M.H := LinearIsometryEquiv.refl ℂ (Ampl T M.H)

/-- Two vectors of a one-sided extension are equal if their components are. -/
theorem expandA_ext {v w : (M.expandA t₀).H} (h : ∀ t, M.amplA t₀ v t = M.amplA t₀ w t) :
    v = w :=
  (M.amplA t₀).injective (PiLp.ext h)

theorem expandA_π_πA_apply (X : Matrix T T 𝒜) (v : (M.expandA t₀).H) (t : T) :
    M.amplA t₀ ((M.expandA t₀).π ((M.expandA t₀).πA X) v) t =
      ∑ s, M.π (M.πA (X t s)) (M.amplA t₀ v s) := by
  show toCLM ((X.map M.πA).map M.π) (M.amplA t₀ v) t = _
  rw [toCLM_apply]
  rfl

theorem expandA_π_πB_apply (b : ℬ) (v : (M.expandA t₀).H) (t : T) :
    M.amplA t₀ ((M.expandA t₀).π ((M.expandA t₀).πB b) v) t = M.π (M.πB b) (M.amplA t₀ v t) := by
  show toCLM ((diagonal fun _ : T => M.πB b).map M.π) (M.amplA t₀ v) t = _
  rw [diagonal_map (map_zero _), toCLM_diagonal_apply]

theorem expandA_ψ_apply (t : T) :
    M.amplA t₀ (M.expandA t₀).ψ t = if t = t₀ then M.ψ else 0 := by
  show emb t₀ M.ψ t = _
  by_cases h : t = t₀
  · subst h
    rw [emb_apply_self, if_pos rfl]
  · rw [emb_apply_of_ne h, if_neg h]

/-! ## The inert embedding -/

/-- **The inert embedding** of a model into its one-sided extension: the state goes to
`ψ ⊗ e_{t₀}`, the first player's operator `a` to `a ⊗ 1`, the second player's are unchanged. -/
def inertA : LocalIsometry M (M.expandA t₀) where
  W := { toLinearMap := (emb t₀ : M.H →L[ℂ] Ampl T M.H).toLinearMap
         norm_map' := norm_emb t₀ }
  ΦA := diagHom
  ΦB := NonUnitalStarAlgHom.id ℂ ℬ
  intertwineA a v := by
    show toCLM ((diagonal fun _ : T => a).map M.πA |>.map M.π) (emb t₀ v) = emb t₀ _
    rw [diagonal_map (map_zero _), diagonal_map (map_zero _)]
    exact toCLM_diagonal_emb _ t₀ v
  intertwineB b v := by
    show toCLM ((diagonal fun _ : T => M.πB b).map M.π) (emb t₀ v) = emb t₀ _
    rw [diagonal_map (map_zero _)]
    exact toCLM_diagonal_emb _ t₀ v

theorem inertA_W_ψ : (M.inertA t₀).W M.ψ = (M.expandA t₀).ψ := rfl

@[simp]
theorem inertA_ΦA (a : 𝒜) : (M.inertA t₀).ΦA a = diagonal fun _ => a := rfl

@[simp]
theorem inertA_ΦB (b : ℬ) : (M.inertA t₀).ΦB b = b := rfl

/-! ## Local isometries extend along registers -/

section ExtendAlong

variable {M}
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
  {M' : BipartiteModel 𝒞' 𝒜' ℬ'}
  {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The entrywise image of a matrix under a non-unital `⋆`-homomorphism, as one. -/
def mapMatrixHom {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S]
    [Algebra ℂ S] (f : R →⋆ₙₐ[ℂ] S) : Matrix α α R →⋆ₙₐ[ℂ] Matrix α α S where
  toFun X := X.map f
  map_smul' c X := by
    ext i j
    simp only [map_apply, Matrix.smul_apply, map_smul, MonoidHom.id_apply]
  map_zero' := by
    ext i j
    simp only [map_apply, Matrix.zero_apply, map_zero]
  map_add' X Y := by
    ext i j
    simp only [map_apply, Matrix.add_apply, map_add]
  map_mul' X Y := by
    ext i j
    simp only [map_apply, Matrix.mul_apply, map_sum, map_mul]
  map_star' X := by
    ext i j
    simp only [map_apply, Matrix.star_apply, map_star]

omit [DecidableEq α] in
@[simp]
theorem mapMatrixHom_apply {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S]
    [StarRing S] [Algebra ℂ S] (f : R →⋆ₙₐ[ℂ] S) (X : Matrix α α R) :
    mapMatrixHom f X = X.map f := rfl

/-- A linear isometry applied in each component of an `ℓ²` sum. -/
def amplMap {ι H H' : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] (W : H →ₗᵢ[ℂ] H') :
    Ampl ι H →ₗᵢ[ℂ] Ampl ι H' where
  toFun v := WithLp.toLp 2 fun i => W (v i)
  map_add' v w := by
    ext i
    simp only [PiLp.add_apply, map_add]
  map_smul' c v := by
    ext i
    simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]
  norm_map' v := by
    have h : ‖(WithLp.toLp 2 fun i => W (v i) : Ampl ι H')‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ => by rw [PiLp.toLp_apply, LinearIsometry.norm_map]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The isometry of the extensions by the same register, componentwise. -/
def LocalIsometry.expandW (Φ : LocalIsometry M M') (e : α × β → ℂ) :
    (M.expand e).H →ₗᵢ[ℂ] (M'.expand e).H :=
  (M'.ampl e).symm.toLinearIsometry.comp ((amplMap Φ.W).comp (M.ampl e).toLinearIsometry)

theorem LocalIsometry.ampl_expandW (Φ : LocalIsometry M M') (e : α × β → ℂ)
    (v : (M.expand e).H) (p : α × β) :
    M'.ampl e (Φ.expandW e v) p = Φ.W (M.ampl e v p) := rfl

/-- **A local isometry extends along a register**: the extensions of the two models by the same
registers in the same state, with the players' block matrices mapped entrywise. -/
def LocalIsometry.expand (Φ : LocalIsometry M M') (e : α × β → ℂ) :
    LocalIsometry (M.expand e) (M'.expand e) where
  W := Φ.expandW e
  ΦA := mapMatrixHom Φ.ΦA
  ΦB := mapMatrixHom Φ.ΦB
  intertwineA X v := by
    refine M'.expand_ext e fun p => ?_
    rw [expand_π_πA_apply, Φ.ampl_expandW, expand_π_πA_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mapMatrixHom_apply, map_apply, Φ.ampl_expandW, Φ.intertwineA]
  intertwineB Y v := by
    refine M'.expand_ext e fun p => ?_
    rw [expand_π_πB_apply, Φ.ampl_expandW, expand_π_πB_apply, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mapMatrixHom_apply, map_apply, Φ.ampl_expandW, Φ.intertwineB]

@[simp]
theorem LocalIsometry.expand_ΦA (Φ : LocalIsometry M M') (e : α × β → ℂ) (X : Matrix α α 𝒜) :
    (Φ.expand e).ΦA X = X.map Φ.ΦA := rfl

@[simp]
theorem LocalIsometry.expand_ΦB (Φ : LocalIsometry M M') (e : α × β → ℂ) (Y : Matrix β β ℬ) :
    (Φ.expand e).ΦB Y = Y.map Φ.ΦB := rfl

/-- The extension carries the state to the state when the local isometry does. -/
theorem LocalIsometry.expand_W_ψ {Φ : LocalIsometry M M'} (h : Φ.W M.ψ = M'.ψ)
    (e : α × β → ℂ) : (Φ.expand e).W (M.expand e).ψ = (M'.expand e).ψ := by
  refine M'.expand_ext e fun p => ?_
  show Φ.W (M.ampl e (M.expand e).ψ p) = M'.ampl e (M'.expand e).ψ p
  rw [expand_ψ_apply, expand_ψ_apply, map_smul, h]

/-! ### Local isometries extend along a one-sided ancilla -/

section ExtendAlongA

/-- The isometry of the one-sided extensions, componentwise. -/
def LocalIsometry.expandAW (Φ : LocalIsometry M M') (t₀ : T) :
    (M.expandA t₀).H →ₗᵢ[ℂ] (M'.expandA t₀).H :=
  (M'.amplA t₀).symm.toLinearIsometry.comp ((amplMap Φ.W).comp (M.amplA t₀).toLinearIsometry)

theorem LocalIsometry.amplA_expandAW (Φ : LocalIsometry M M') (t₀ : T)
    (v : (M.expandA t₀).H) (t : T) : M'.amplA t₀ (Φ.expandAW t₀ v) t = Φ.W (M.amplA t₀ v t) :=
  rfl

/-- **A local isometry extends along a one-sided ancilla**: the first player's block matrices are
mapped entrywise, the second player's operators as before. -/
def LocalIsometry.expandA (Φ : LocalIsometry M M') (t₀ : T) :
    LocalIsometry (M.expandA t₀) (M'.expandA t₀) where
  W := Φ.expandAW t₀
  ΦA := mapMatrixHom Φ.ΦA
  ΦB := Φ.ΦB
  intertwineA X v := by
    refine M'.expandA_ext t₀ fun t => ?_
    rw [expandA_π_πA_apply, Φ.amplA_expandAW, expandA_π_πA_apply, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mapMatrixHom_apply, map_apply, Φ.amplA_expandAW, Φ.intertwineA]
  intertwineB b v := by
    refine M'.expandA_ext t₀ fun t => ?_
    rw [expandA_π_πB_apply, Φ.amplA_expandAW, Φ.amplA_expandAW, expandA_π_πB_apply,
      Φ.intertwineB]

@[simp]
theorem LocalIsometry.expandA_ΦA (Φ : LocalIsometry M M') (t₀ : T) (X : Matrix T T 𝒜) :
    (Φ.expandA t₀).ΦA X = X.map Φ.ΦA := rfl

@[simp]
theorem LocalIsometry.expandA_ΦB (Φ : LocalIsometry M M') (t₀ : T) (b : ℬ) :
    (Φ.expandA t₀).ΦB b = Φ.ΦB b := rfl

/-- The extension carries the state to the state when the local isometry does. -/
theorem LocalIsometry.expandA_W_ψ {Φ : LocalIsometry M M'} (h : Φ.W M.ψ = M'.ψ) (t₀ : T) :
    (Φ.expandA t₀).W (M.expandA t₀).ψ = (M'.expandA t₀).ψ := by
  refine M'.expandA_ext t₀ fun t => ?_
  show Φ.W (M.amplA t₀ (M.expandA t₀).ψ t) = M'.amplA t₀ (M'.expandA t₀).ψ t
  rw [expandA_ψ_apply, expandA_ψ_apply]
  split_ifs
  · exact h
  · exact map_zero _

end ExtendAlongA

end ExtendAlong

/-! ## Exchanging an ancilla with a register -/

section Exchange

variable {M}
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The exchange of the two layers of a block matrix of block matrices, as a `⋆`-homomorphism:
`X t t' a a'` becomes the entry `(a, a') (t, t')`. -/
def layerSwap {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] :
    Matrix T T (Matrix α α R) →⋆ₙₐ[ℂ] Matrix α α (Matrix T T R) :=
  uncompHom.comp ((submatrixHom (Equiv.prodComm α T)).comp compHom)

omit [DecidableEq T] [DecidableEq α] in
@[simp]
theorem layerSwap_apply {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R]
    (X : Matrix T T (Matrix α α R)) (a a' : α) (t t' : T) :
    layerSwap X a a' t t' = X t t' a a' := rfl

theorem layerSwap_one {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] :
    layerSwap (T := T) (α := α) (1 : Matrix T T (Matrix α α R)) = 1 := by
  simp only [layerSwap, NonUnitalStarAlgHom.comp_apply, compHom_one, submatrixHom_one,
    uncompHom_one]

/-- The isometry exchanging the ancilla and the register coordinates. -/
def exchangeIsometry (e : α × β → ℂ) :
    ((M.expand e).expandA t₀).H →ₗᵢ[ℂ] ((M.expandA t₀).expand e).H :=
  ((M.expandA t₀).ampl e).symm.toLinearIsometry.comp
    ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : α × β => (M.amplA t₀).symm).toLinearIsometry.comp
      ((amplCurry (ι := α × β) (κ := T) (H := M.H)).comp
        ((amplReindex (H := M.H) (Equiv.prodComm (α × β) T)).comp
          ((amplUncurry (ι := T) (κ := α × β) (H := M.H)).comp
            ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : T => M.ampl e).toLinearIsometry.comp
              ((M.expand e).amplA t₀).toLinearIsometry)))))

theorem ampl_exchangeIsometry (e : α × β → ℂ) (v : ((M.expand e).expandA t₀).H) (p : α × β)
    (t : T) :
    M.amplA t₀ ((M.expandA t₀).ampl e (M.exchangeIsometry t₀ e v) p) t =
      M.ampl e ((M.expand e).amplA t₀ v t) p := rfl

/-- **The exchange of a one-sided ancilla with a register**: the one-sided extension of an
extension into the extension of the one-sided extension, the first player's block matrices of
block matrices exchanged layer for layer (`layerSwap`), the second player's unchanged. -/
def exchange (e : α × β → ℂ) :
    LocalIsometry ((M.expand e).expandA t₀) ((M.expandA t₀).expand e) where
  W := M.exchangeIsometry t₀ e
  ΦA := layerSwap
  ΦB := NonUnitalStarAlgHom.id ℂ _
  intertwineA X v := by
    refine (M.expandA t₀).expand_ext e fun p => ?_
    refine M.expandA_ext t₀ fun t => ?_
    rw [expand_π_πA_apply, ampl_exchangeIsometry, expandA_π_πA_apply (M.expand e), map_sum,
      map_sum, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply]
    simp only [expandA_π_πA_apply, expand_π_πA_apply, ampl_exchangeIsometry]
    rw [Finset.sum_comm]
    rfl
  intertwineB Y v := by
    refine (M.expandA t₀).expand_ext e fun p => ?_
    refine M.expandA_ext t₀ fun t => ?_
    rw [expand_π_πB_apply, ampl_exchangeIsometry, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [expandA_π_πB_apply, ampl_exchangeIsometry]
    rw [expand_π_πB_apply]
    rfl

theorem exchange_W_ψ (e : α × β → ℂ) :
    (M.exchange t₀ e).W ((M.expand e).expandA t₀).ψ = ((M.expandA t₀).expand e).ψ := by
  refine (M.expandA t₀).expand_ext e fun p => ?_
  refine M.expandA_ext t₀ fun t => ?_
  show M.amplA t₀ ((M.expandA t₀).ampl e (M.exchangeIsometry t₀ e _) p) t = _
  rw [ampl_exchangeIsometry, expandA_ψ_apply, expand_ψ_apply, map_smul, PiLp.smul_apply,
    expandA_ψ_apply]
  by_cases h : t = t₀
  · rw [if_pos h, if_pos h, expand_ψ_apply]
  · rw [if_neg h, if_neg h, smul_zero]
    rfl

@[simp]
theorem exchange_ΦA (e : α × β → ℂ) (X : Matrix T T (Matrix α α 𝒜)) :
    (M.exchange t₀ e).ΦA X = layerSwap X := rfl

@[simp]
theorem exchange_ΦB (e : α × β → ℂ) (Y : Matrix β β ℬ) : (M.exchange t₀ e).ΦB Y = Y := rfl

end Exchange

end BipartiteModel

end MIPRE

end
end

/- MIPRE.Foundations.ModelIso -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Isomorphisms of bipartite models

A local isometry (`BipartiteModel.LocalIsometry`) moves a strategy from one model into another,
and carries its value over on the transported state. When the isometry is onto, the two
homomorphisms are bijective and the state goes to the state, nothing is lost in either direction:
the two models are **isomorphic** (`BipartiteModel.Iso`), and a property of models stated through
Born probabilities --- the soundness of a test, the domination of the strategies by a value ---
passes from either to the other. The constructions of `MIPRE/Foundations/AncillaIsometry.lean`
and `MIPRE/Foundations/TensorExpand.lean` are isomorphisms in this sense, once their state
hypotheses hold:

* **an extension by one-point registers in the state `1`** is the model itself
  (`BipartiteModel.expandUnit`);
* **associativity** of extensions (`BipartiteModel.assocIso`), **relabelling** of the registers
  (`BipartiteModel.relabelIso`), and the **exchange of the players** in an extension
  (`BipartiteModel.swapExpandIso`);
* an isomorphism of models extends to their extensions by the same registers
  (`BipartiteModel.Iso.expandCongr`);
* the extension of a tensor-product model is the tensor-product model of the expanded vector
  (`BipartiteModel.tensorExpandIso`), and a tensor-product model is unchanged by relabelling the
  two factors (`BipartiteModel.tensorReindexIso`), so that a statement about the tensor-product
  models of states on `Fin a × Fin b` holds on any finite factors.

Each of these is a local isometry of those files with inverses (`Iso.ofLocalIsometry`), and every
isomorphism is a local isometry (`Iso.toLocalIsometry`), so the lemmas about local isometries
carrying the state to the state apply. What an isomorphism carries over, exactly: Born
probabilities (`Iso.bornProb_eq`), the players' state norms (`Iso.stateSqNorm_eq`), the value of a
family of measurements and of a projective strategy pushed forward (`Iso.povmValue_push`,
`Iso.value_pushStrat`, and so the domination of a model by a value, `Iso.dominates`), and the
inconsistency of two families (`Iso.inconsistency_eq`). The exchange of the players is an
operation on projective strategies too (`ProjStrat.swap`), which keeps the value of a game that is
symmetric in the players, and on inconsistencies (`BipartiteModel.inconsistency_swap`).
-/

noncomputable section

namespace MIPRE

open Finset Matrix OperatorMatrix
open scoped InnerProductSpace

universe u u' u''

/-! ## A one-point `ℓ²` sum, exchanged registers, and three `⋆`-algebra isomorphisms of matrices -/

namespace OperatorMatrix

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The `ℓ²` sum over a one-point index `{i₀}` is the space itself. -/
def amplSubsingleton [Subsingleton ι] (i₀ : ι) : Ampl ι H ≃ₗᵢ[ℂ] H where
  toFun v := v i₀
  invFun w := WithLp.toLp 2 fun _ => w
  left_inv v := by
    ext i
    rw [Subsingleton.elim i i₀]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    show ‖v i₀‖ = ‖v‖
    rw [PiLp.norm_eq_of_L2, Fintype.sum_subsingleton _ i₀, Real.sqrt_sq (norm_nonneg _)]

@[simp]
theorem amplSubsingleton_apply [Subsingleton ι] (i₀ : ι) (v : Ampl ι H) :
    amplSubsingleton i₀ v = v i₀ := rfl

end OperatorMatrix

/-- Exchanging the two registers of a vector keeps its norm. -/
theorem norm_evec_comp_swap {α β : Type*} [Fintype α] [Fintype β] (e : α × β → ℂ) :
    ‖evec (e ∘ Prod.swap)‖ = ‖evec e‖ := by
  rw [evec, evec, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm β α) _ _ fun _ => rfl

section StarAlgEquiv

variable {R S : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [Ring S] [StarRing S] [Algebra ℂ S]

variable (R) in
/-- **One-by-one matrices over a `⋆`-algebra are the algebra.** -/
def matrixUnitStarAlgEquiv : Matrix Unit Unit R ≃⋆ₐ[ℂ] R where
  toFun X := X () ()
  invFun r := Matrix.of fun _ _ => r
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' X Y := by
    show (X * Y) () () = X () () * Y () ()
    rw [Matrix.mul_apply, Fintype.sum_unique]
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem matrixUnitStarAlgEquiv_apply (X : Matrix Unit Unit R) :
    matrixUnitStarAlgEquiv R X = X () () := rfl

variable {α α' : Type*} [Fintype α] [Fintype α']

/-- **Relabelling the rows and columns of square matrices along a bijection**, as a `⋆`-algebra
isomorphism. -/
def submatrixStarAlgEquiv (f : α' ≃ α) : Matrix α α R ≃⋆ₐ[ℂ] Matrix α' α' R :=
  StarAlgEquiv.ofNonUnitalStarAlgHom (submatrixHom f) (submatrixHom f.symm)
    (NonUnitalStarAlgHom.ext fun X => by ext i j; simp)
    (NonUnitalStarAlgHom.ext fun X => by ext i j; simp)

@[simp]
theorem submatrixStarAlgEquiv_apply (f : α' ≃ α) (X : Matrix α α R) :
    submatrixStarAlgEquiv f X = X.submatrix f f := rfl

@[simp]
theorem submatrixStarAlgEquiv_symm_apply (f : α' ≃ α) (X : Matrix α' α' R) :
    (submatrixStarAlgEquiv f).symm X = X.submatrix f.symm f.symm := rfl

variable [DecidableEq α]

/-- **A `⋆`-algebra isomorphism, applied entrywise to square matrices.** -/
def mapMatrixStarAlgEquiv (f : R ≃⋆ₐ[ℂ] S) : Matrix α α R ≃⋆ₐ[ℂ] Matrix α α S :=
  StarAlgEquiv.ofAlgEquiv f.toAlgEquiv.mapMatrix fun X => by
    show (star X).map f = star (X.map f)
    simp only [star_eq_conjTranspose]
    exact conjTranspose_map _ fun a => map_star f a

@[simp]
theorem mapMatrixStarAlgEquiv_apply (f : R ≃⋆ₐ[ℂ] S) (X : Matrix α α R) :
    mapMatrixStarAlgEquiv f X = X.map f := rfl

@[simp]
theorem mapMatrixStarAlgEquiv_symm_apply (f : R ≃⋆ₐ[ℂ] S) (X : Matrix α α S) :
    (mapMatrixStarAlgEquiv f).symm X = X.map f.symm := rfl

end StarAlgEquiv

/-! ## Isomorphisms -/

namespace BipartiteModel

variable {𝒞 𝒜 ℬ 𝒞' 𝒜' ℬ' 𝒞'' 𝒜'' ℬ'' : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞]
  [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
  [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜'] [Algebra ℂ 𝒜']
  [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
  [Ring 𝒞''] [StarRing 𝒞''] [Algebra ℂ 𝒞''] [Ring 𝒜''] [StarRing 𝒜''] [Algebra ℂ 𝒜'']
  [Ring ℬ''] [StarRing ℬ''] [Algebra ℂ ℬ'']

/-- **An isomorphism of bipartite models**: a unitary of the Hilbert spaces carrying the state of
`M` to the state of `M'`, and a `⋆`-algebra isomorphism for each player, the two representations
intertwined by the unitary. Everything a model computes from its state and its players' operators
--- Born probabilities, state norms, values, inconsistencies --- is carried across unchanged. -/
structure Iso (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) (M' : BipartiteModel.{u'} 𝒞' 𝒜' ℬ') where
  /-- The unitary of the Hilbert spaces. -/
  W : M.H ≃ₗᵢ[ℂ] M'.H
  /-- The first player's algebras. -/
  ΦA : 𝒜 ≃⋆ₐ[ℂ] 𝒜'
  /-- The second player's algebras. -/
  ΦB : ℬ ≃⋆ₐ[ℂ] ℬ'
  /-- The unitary intertwines the first player's operators with their images. -/
  intertwineA : ∀ (a : 𝒜) (v : M.H), M'.π (M'.πA (ΦA a)) (W v) = W (M.π (M.πA a) v)
  /-- The unitary intertwines the second player's operators with their images. -/
  intertwineB : ∀ (b : ℬ) (v : M.H), M'.π (M'.πB (ΦB b)) (W v) = W (M.π (M.πB b) v)
  /-- The unitary carries the state to the state. -/
  W_ψ : W M.ψ = M'.ψ

namespace Iso

variable {M : BipartiteModel.{u} 𝒞 𝒜 ℬ} {M' : BipartiteModel.{u'} 𝒞' 𝒜' ℬ'}
  {M'' : BipartiteModel.{u''} 𝒞'' 𝒜'' ℬ''}

/-- **The identity isomorphism.** -/
def refl (M : BipartiteModel.{u} 𝒞 𝒜 ℬ) : Iso M M where
  W := LinearIsometryEquiv.refl ℂ M.H
  ΦA := StarAlgEquiv.refl ℂ 𝒜
  ΦB := StarAlgEquiv.refl ℂ ℬ
  intertwineA _ _ := rfl
  intertwineB _ _ := rfl
  W_ψ := rfl

/-- **The inverse isomorphism.** -/
def symm (Φ : Iso M M') : Iso M' M where
  W := Φ.W.symm
  ΦA := Φ.ΦA.symm
  ΦB := Φ.ΦB.symm
  intertwineA a v := Φ.W.injective (by
    rw [← Φ.intertwineA]
    simp only [StarAlgEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply])
  intertwineB b v := Φ.W.injective (by
    rw [← Φ.intertwineB]
    simp only [StarAlgEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply])
  W_ψ := by rw [← Φ.W_ψ, LinearIsometryEquiv.symm_apply_apply]

/-- **Isomorphisms compose**, the first applied first. -/
def trans (Φ : Iso M M') (Φ' : Iso M' M'') : Iso M M'' where
  W := Φ.W.trans Φ'.W
  ΦA := Φ.ΦA.trans Φ'.ΦA
  ΦB := Φ.ΦB.trans Φ'.ΦB
  intertwineA a v := by
    simp only [LinearIsometryEquiv.trans_apply, StarAlgEquiv.trans_apply]
    rw [Φ'.intertwineA, Φ.intertwineA]
  intertwineB b v := by
    simp only [LinearIsometryEquiv.trans_apply, StarAlgEquiv.trans_apply]
    rw [Φ'.intertwineB, Φ.intertwineB]
  W_ψ := by rw [LinearIsometryEquiv.trans_apply, Φ.W_ψ, Φ'.W_ψ]

/-- **The isomorphism with the players exchanged.** -/
def swap (Φ : Iso M M') : Iso M.swap M'.swap where
  W := Φ.W
  ΦA := Φ.ΦB
  ΦB := Φ.ΦA
  intertwineA := Φ.intertwineB
  intertwineB := Φ.intertwineA
  W_ψ := Φ.W_ψ

@[simp]
theorem refl_ΦA (a : 𝒜) : (refl M).ΦA a = a := rfl

@[simp]
theorem refl_ΦB (b : ℬ) : (refl M).ΦB b = b := rfl

@[simp]
theorem symm_W (Φ : Iso M M') : Φ.symm.W = Φ.W.symm := rfl

@[simp]
theorem symm_ΦA (Φ : Iso M M') : Φ.symm.ΦA = Φ.ΦA.symm := rfl

@[simp]
theorem symm_ΦB (Φ : Iso M M') : Φ.symm.ΦB = Φ.ΦB.symm := rfl

@[simp]
theorem trans_W (Φ : Iso M M') (Φ' : Iso M' M'') (v : M.H) :
    (Φ.trans Φ').W v = Φ'.W (Φ.W v) := rfl

@[simp]
theorem trans_ΦA (Φ : Iso M M') (Φ' : Iso M' M'') (a : 𝒜) :
    (Φ.trans Φ').ΦA a = Φ'.ΦA (Φ.ΦA a) := rfl

@[simp]
theorem trans_ΦB (Φ : Iso M M') (Φ' : Iso M' M'') (b : ℬ) :
    (Φ.trans Φ').ΦB b = Φ'.ΦB (Φ.ΦB b) := rfl

@[simp]
theorem swap_W (Φ : Iso M M') : Φ.swap.W = Φ.W := rfl

@[simp]
theorem swap_ΦA (Φ : Iso M M') : Φ.swap.ΦA = Φ.ΦB := rfl

@[simp]
theorem swap_ΦB (Φ : Iso M M') : Φ.swap.ΦB = Φ.ΦA := rfl

@[simp]
theorem symm_symm (Φ : Iso M M') : Φ.symm.symm = Φ := rfl

@[simp]
theorem swap_swap (Φ : Iso M M') : Φ.swap.swap = Φ := rfl

/-- **An isomorphism is a local isometry**, its homomorphisms unital and its isometry carrying the
state to the state (`toLocalIsometry_W_ψ`). -/
def toLocalIsometry (Φ : Iso M M') : LocalIsometry M M' where
  W := Φ.W.toLinearIsometry
  ΦA := Φ.ΦA.toNonUnitalStarAlgHom
  ΦB := Φ.ΦB.toNonUnitalStarAlgHom
  intertwineA := Φ.intertwineA
  intertwineB := Φ.intertwineB

@[simp]
theorem toLocalIsometry_W (Φ : Iso M M') (v : M.H) : Φ.toLocalIsometry.W v = Φ.W v := rfl

@[simp]
theorem toLocalIsometry_ΦA (Φ : Iso M M') (a : 𝒜) : Φ.toLocalIsometry.ΦA a = Φ.ΦA a := rfl

@[simp]
theorem toLocalIsometry_ΦB (Φ : Iso M M') (b : ℬ) : Φ.toLocalIsometry.ΦB b = Φ.ΦB b := rfl

theorem toLocalIsometry_W_ψ (Φ : Iso M M') : Φ.toLocalIsometry.W M.ψ = M'.ψ := Φ.W_ψ

theorem toLocalIsometry_ΦA_one (Φ : Iso M M') : Φ.toLocalIsometry.ΦA 1 = 1 := map_one Φ.ΦA

theorem toLocalIsometry_ΦB_one (Φ : Iso M M') : Φ.toLocalIsometry.ΦB 1 = 1 := map_one Φ.ΦB

@[simp]
theorem swap_toLocalIsometry (Φ : Iso M M') : Φ.swap.toLocalIsometry = Φ.toLocalIsometry.swap :=
  rfl

/-- **A local isometry with inverses is an isomorphism**: an isometry with a right inverse, and
homomorphisms with two-sided inverses, carrying the state to the state. -/
def ofLocalIsometry (Φ : LocalIsometry M M') (hψ : Φ.W M.ψ = M'.ψ) (W' : M'.H → M.H)
    (hW : ∀ v, Φ.W (W' v) = v) (ΨA : 𝒜' → 𝒜) (hA₁ : ∀ a, ΨA (Φ.ΦA a) = a)
    (hA₂ : ∀ a, Φ.ΦA (ΨA a) = a) (ΨB : ℬ' → ℬ) (hB₁ : ∀ b, ΨB (Φ.ΦB b) = b)
    (hB₂ : ∀ b, Φ.ΦB (ΨB b) = b) : Iso M M' where
  W :=
    { toFun := Φ.W
      invFun := W'
      left_inv v := Φ.W.injective (hW (Φ.W v))
      right_inv := hW
      map_add' := Φ.W.map_add
      map_smul' := Φ.W.map_smul
      norm_map' := Φ.W.norm_map }
  ΦA :=
    { toFun := Φ.ΦA
      invFun := ΨA
      left_inv := hA₁
      right_inv := hA₂
      map_mul' := map_mul Φ.ΦA
      map_add' := map_add Φ.ΦA
      map_star' := map_star Φ.ΦA
      map_smul' := map_smul Φ.ΦA }
  ΦB :=
    { toFun := Φ.ΦB
      invFun := ΨB
      left_inv := hB₁
      right_inv := hB₂
      map_mul' := map_mul Φ.ΦB
      map_add' := map_add Φ.ΦB
      map_star' := map_star Φ.ΦB
      map_smul' := map_smul Φ.ΦB }
  intertwineA := Φ.intertwineA
  intertwineB := Φ.intertwineB
  W_ψ := hψ

/-! ### What an isomorphism carries over -/

section Transfer

variable (Φ : Iso M M')

/-- **Born probabilities are carried over.** -/
theorem bornProb_eq (a : 𝒜) (b : ℬ) : M'.bornProb (Φ.ΦA a) (Φ.ΦB b) = M.bornProb a b :=
  LocalIsometry.bornProb_of_W_ψ (Φ := Φ.toLocalIsometry) Φ.W_ψ a b

/-- **The first player's state norms are carried over.** -/
theorem stateSqNorm_eq (a : 𝒜) : M'.stateSqNorm (Φ.ΦA a) = M.stateSqNorm a :=
  LocalIsometry.stateSqNorm_of_W_ψ (Φ := Φ.toLocalIsometry) Φ.W_ψ a

/-- **The second player's state norms are carried over.** -/
theorem swap_stateSqNorm_eq (b : ℬ) : M'.swap.stateSqNorm (Φ.ΦB b) = M.swap.stateSqNorm b :=
  Φ.swap.stateSqNorm_eq b

/-- **The cross norms are carried over.** -/
theorem xSqNorm_eq (a : 𝒜) (b : ℬ) : M'.xSqNorm (Φ.ΦA a) (Φ.ΦB b) = M.xSqNorm a b :=
  LocalIsometry.xSqNorm_of_W_ψ (Φ := Φ.toLocalIsometry) Φ.W_ψ a b

/-- **The state has the norm of the state.** -/
theorem norm_ψ_eq (Φ : Iso M M') : ‖M'.ψ‖ = ‖M.ψ‖ := by
  rw [← Φ.W_ψ, LinearIsometryEquiv.norm_map]

end Transfer

/-! ### Measurements and strategies moved along an isomorphism -/

section PushA

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  (Φ : Iso M M') {X : Type*} [Fintype X]

/-- **A POVM of the first player, moved along the isomorphism.** -/
def pushA (P : POVMIn X 𝒜) : POVMIn X 𝒜' :=
  P.pushforward Φ.toLocalIsometry.ΦA Φ.toLocalIsometry_ΦA_one

@[simp]
theorem pushA_op (P : POVMIn X 𝒜) (x : X) : (Φ.pushA P).op x = Φ.ΦA (P.op x) := rfl

theorem isPVMIn_pushA {P : POVMIn X 𝒜} (hP : IsPVMIn P.op) : IsPVMIn (Φ.pushA P).op :=
  POVMIn.isPVMIn_pushforward _ _ hP

theorem symm_pushA_pushA (P : POVMIn X 𝒜) : Φ.symm.pushA (Φ.pushA P) = P :=
  POVMIn.ext' fun x => Φ.ΦA.symm_apply_apply (P.op x)

theorem pushA_symm_pushA (P : POVMIn X 𝒜') : Φ.pushA (Φ.symm.pushA P) = P :=
  POVMIn.ext' fun x => Φ.ΦA.apply_symm_apply (P.op x)

end PushA

section PushB

variable [PartialOrder ℬ] [StarOrderedRing ℬ] [PartialOrder ℬ'] [StarOrderedRing ℬ']
  (Φ : Iso M M') {X : Type*} [Fintype X]

/-- **A POVM of the second player, moved along the isomorphism.** -/
def pushB (Q : POVMIn X ℬ) : POVMIn X ℬ' :=
  Q.pushforward Φ.toLocalIsometry.ΦB Φ.toLocalIsometry_ΦB_one

@[simp]
theorem pushB_op (Q : POVMIn X ℬ) (x : X) : (Φ.pushB Q).op x = Φ.ΦB (Q.op x) := rfl

theorem isPVMIn_pushB {Q : POVMIn X ℬ} (hQ : IsPVMIn Q.op) : IsPVMIn (Φ.pushB Q).op :=
  POVMIn.isPVMIn_pushforward _ _ hQ

theorem symm_pushB_pushB (Q : POVMIn X ℬ) : Φ.symm.pushB (Φ.pushB Q) = Q :=
  POVMIn.ext' fun x => Φ.ΦB.symm_apply_apply (Q.op x)

theorem pushB_symm_pushB (Q : POVMIn X ℬ') : Φ.pushB (Φ.symm.pushB Q) = Q :=
  POVMIn.ext' fun x => Φ.ΦB.apply_symm_apply (Q.op x)

end PushB

section Value

variable [PartialOrder 𝒜] [PartialOrder ℬ] [PartialOrder 𝒜'] [PartialOrder ℬ'] (Φ : Iso M M')

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- **Two families of measurements whose operators correspond have the same value.** -/
theorem povmValue_eq (G : Game X Y A B) {PA : X → POVMIn A 𝒜} {PB : Y → POVMIn B ℬ}
    {PA' : X → POVMIn A 𝒜'} {PB' : Y → POVMIn B ℬ'}
    (hA : ∀ x a, (PA' x).op a = Φ.ΦA ((PA x).op a))
    (hB : ∀ y b, (PB' y).op b = Φ.ΦB ((PB y).op b)) :
    M'.povmValue G PA' PB' = M.povmValue G PA PB := by
  unfold povmValue condWin
  simp only [hA, hB, Φ.bornProb_eq]

variable [StarOrderedRing 𝒜] [StarOrderedRing ℬ] [StarOrderedRing 𝒜'] [StarOrderedRing ℬ']

/-- **A family of measurements moved along the isomorphism has its value.** -/
theorem povmValue_push (G : Game X Y A B) (PA : X → POVMIn A 𝒜) (PB : Y → POVMIn B ℬ) :
    M'.povmValue G (fun x => Φ.pushA (PA x)) (fun y => Φ.pushB (PB y)) = M.povmValue G PA PB :=
  Φ.povmValue_eq G (fun _ _ => rfl) fun _ _ => rfl

/-- **A projective strategy moved along the isomorphism**: each measurement pushed forward. -/
def pushStrat {G : Game X Y A B} (S : M.ProjStrat G) : M'.ProjStrat G where
  PA x := Φ.pushA (S.PA x)
  PB y := Φ.pushB (S.PB y)
  projA x := Φ.isPVMIn_pushA (S.projA x)
  projB y := Φ.isPVMIn_pushB (S.projB y)
  ψ_unit := Φ.norm_ψ_eq.trans S.ψ_unit

@[simp]
theorem pushStrat_PA {G : Game X Y A B} (S : M.ProjStrat G) (x : X) :
    (Φ.pushStrat S).PA x = Φ.pushA (S.PA x) := rfl

@[simp]
theorem pushStrat_PB {G : Game X Y A B} (S : M.ProjStrat G) (y : Y) :
    (Φ.pushStrat S).PB y = Φ.pushB (S.PB y) := rfl

/-- **A projective strategy moved along the isomorphism has its value.** -/
theorem value_pushStrat {G : Game X Y A B} (S : M.ProjStrat G) :
    (Φ.pushStrat S).value = S.value :=
  Φ.povmValue_push G S.PA S.PB

/-- **A value model dominating a model dominates every model isomorphic to it**: a projective
strategy moves along the isomorphism with its value. -/
theorem dominates (Φ : Iso M M') {ω : ValueModel} (h : ω.Dominates M') : ω.Dominates M :=
  fun G S => (Φ.value_pushStrat S).symm.le.trans (h G (Φ.pushStrat S))

end Value

section Inconsistency

variable [PartialOrder 𝒜] [PartialOrder ℬ] [PartialOrder 𝒜'] [PartialOrder ℬ'] (Φ : Iso M M')
  {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype X]

/-- **Two pairs of families whose operators correspond have the same inconsistency.** -/
theorem inconsistency_eq (μ : X → ℝ) {P : X → POVMIn Λ 𝒜} {Q : X → POVMIn Λ ℬ}
    {P' : X → POVMIn Λ 𝒜'} {Q' : X → POVMIn Λ ℬ'} (hP : ∀ x a, (P' x).op a = Φ.ΦA ((P x).op a))
    (hQ : ∀ x b, (Q' x).op b = Φ.ΦB ((Q x).op b)) :
    M'.inconsistency μ P' Q' = M.inconsistency μ P Q := by
  unfold inconsistency
  simp only [hP, hQ, Φ.bornProb_eq]

variable [StarOrderedRing 𝒜] [StarOrderedRing ℬ] [StarOrderedRing 𝒜'] [StarOrderedRing ℬ']

/-- **Two families moved along the isomorphism have their inconsistency.** -/
theorem inconsistency_push (μ : X → ℝ) (P : X → POVMIn Λ 𝒜) (Q : X → POVMIn Λ ℬ) :
    M'.inconsistency μ (fun x => Φ.pushA (P x)) (fun x => Φ.pushB (Q x)) =
      M.inconsistency μ P Q :=
  Φ.inconsistency_eq μ (fun _ _ => rfl) fun _ _ => rfl

end Inconsistency

end Iso

/-! ## Exchanging the players in a strategy and in an inconsistency -/

section Swap

variable [PartialOrder 𝒜] [PartialOrder ℬ] {M : BipartiteModel.{u} 𝒞 𝒜 ℬ}

namespace ProjStrat

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {G : Game X Y A B}

/-- **A projective strategy with the players exchanged**, as a strategy of the swapped model for
any game `G'` of the exchanged shape: the first player's measurements are the second's. -/
def swap (S : M.ProjStrat G) (G' : Game Y X B A) : M.swap.ProjStrat G' where
  PA := S.PB
  PB := S.PA
  projA := S.projB
  projB := S.projA
  ψ_unit := S.ψ_unit

@[simp]
theorem swap_PA (S : M.ProjStrat G) (G' : Game Y X B A) : (S.swap G').PA = S.PB := rfl

@[simp]
theorem swap_PB (S : M.ProjStrat G) (G' : Game Y X B A) : (S.swap G').PB = S.PA := rfl

/-- **The exchanged strategy has the value of the strategy**, for a game `G'` that is `G` with the
players exchanged: the question pair `(y, x)` weighed as `(x, y)`, and the answers `(b, a)`
accepted as `(a, b)`. For a game symmetric in the players, `G'` is `G` itself. -/
theorem value_swap (S : M.ProjStrat G) {G' : Game Y X B A} (hμ : ∀ x y, G'.μ y x = G.μ x y)
    (hD : ∀ x y a b, G'.D y x b a = G.D x y a b) : (S.swap G').value = S.value := by
  unfold value povmValue condWin
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [hμ]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [hD, swap_PA, swap_PB, bornProb_swap]

end ProjStrat

/-- **The inconsistency is symmetric in the players**: with the players exchanged, the second
player's family is measured first. -/
theorem inconsistency_swap {Λ X : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype X] (μ : X → ℝ)
    (P : X → POVMIn Λ 𝒜) (Q : X → POVMIn Λ ℬ) :
    M.swap.inconsistency μ Q P = M.inconsistency μ P Q := by
  unfold inconsistency
  refine sum_congr rfl fun x _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · rw [if_pos hab.symm, if_pos hab]
  · rw [if_neg (Ne.symm hab), if_neg hab, bornProb_swap]

end Swap

/-! ## Isomorphisms between ancilla extensions -/

section Ancilla

variable (M : BipartiteModel.{u} 𝒞 𝒜 ℬ)
variable {α β α' β' : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

/-- **An extension by one-point registers in the state `1` is the model itself**: the one-by-one
matrices over each player's algebra are that algebra. -/
def expandUnit : Iso (M.expand fun _ : Unit × Unit => (1 : ℂ)) M where
  W := (M.ampl _).trans (amplSubsingleton ((), ()))
  ΦA := matrixUnitStarAlgEquiv 𝒜
  ΦB := matrixUnitStarAlgEquiv ℬ
  intertwineA X v := by
    simp only [LinearIsometryEquiv.trans_apply, amplSubsingleton_apply,
      matrixUnitStarAlgEquiv_apply]
    rw [expand_π_πA_apply, Fintype.sum_unique]
  intertwineB Y v := by
    simp only [LinearIsometryEquiv.trans_apply, amplSubsingleton_apply,
      matrixUnitStarAlgEquiv_apply]
    rw [expand_π_πB_apply, Fintype.sum_unique]
  W_ψ := by
    rw [LinearIsometryEquiv.trans_apply, amplSubsingleton_apply, expand_ψ_apply, one_smul]

@[simp]
theorem expandUnit_ΦA (X : Matrix Unit Unit 𝒜) : (M.expandUnit).ΦA X = X () () := rfl

@[simp]
theorem expandUnit_ΦB (Y : Matrix Unit Unit ℬ) : (M.expandUnit).ΦB Y = Y () () := rfl

/-- **Associativity, as an isomorphism**: the extension in `e'` of the extension in `e` is the
extension by the product registers, in the product vector `e''` (`BipartiteModel.assoc`). -/
def assocIso (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (he : ∀ q, e'' q = e' (q.1.1, q.2.1) * e (q.1.2, q.2.2)) :
    Iso ((M.expand e).expand e') (M.expand e'') :=
  Iso.ofLocalIsometry (M.assoc e e' e'') (M.assoc_W_ψ e e' e'' he)
    (fun w => ((M.expand e).ampl e').symm (WithLp.toLp 2 fun p' => (M.ampl e).symm
      (WithLp.toLp 2 fun p => M.ampl e'' w ((p'.1, p.1), (p'.2, p.2)))))
    (fun _ => M.expand_ext e'' fun _ => rfl)
    uncompHom uncompHom_compHom compHom_uncompHom uncompHom uncompHom_compHom compHom_uncompHom

@[simp]
theorem assocIso_ΦA (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (he : ∀ q, e'' q = e' (q.1.1, q.2.1) * e (q.1.2, q.2.2)) (a : Matrix α' α' (Matrix α α 𝒜)) :
    (M.assocIso e e' e'' he).ΦA a = compHom a := rfl

@[simp]
theorem assocIso_ΦB (e : α × β → ℂ) (e' : α' × β' → ℂ) (e'' : (α' × α) × (β' × β) → ℂ)
    (he : ∀ q, e'' q = e' (q.1.1, q.2.1) * e (q.1.2, q.2.2)) (b : Matrix β' β' (Matrix β β ℬ)) :
    (M.assocIso e e' e'' he).ΦB b = compHom b := rfl

/-- **The exchange of the players, as an isomorphism**: the exchanged extension in `e` is the
extension of the exchanged model in the exchanged vector (`BipartiteModel.swapExpand`). -/
def swapExpandIso (e : α × β → ℂ) : Iso (M.expand e).swap (M.swap.expand (e ∘ Prod.swap)) :=
  Iso.ofLocalIsometry (M.swapExpand e (e ∘ Prod.swap)) (M.swapExpand_W_ψ e _ fun _ => rfl)
    (fun w => (M.ampl e).symm (WithLp.toLp 2 fun p => M.swap.ampl (e ∘ Prod.swap) w p.swap))
    (fun _ => M.swap.expand_ext _ fun _ => rfl)
    id (fun _ => rfl) (fun _ => rfl) id (fun _ => rfl) (fun _ => rfl)

@[simp]
theorem swapExpandIso_ΦA (e : α × β → ℂ) (b : Matrix β β ℬ) : (M.swapExpandIso e).ΦA b = b :=
  rfl

@[simp]
theorem swapExpandIso_ΦB (e : α × β → ℂ) (a : Matrix α α 𝒜) : (M.swapExpandIso e).ΦB a = a :=
  rfl

/-- **A relabelling of the registers, as an isomorphism**, along bijections `f` and `g`, from the
extension in `e` to the extension in the relabelled vector `e'` (`BipartiteModel.relabel`). -/
def relabelIso (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (he : ∀ p, e' p = e (f p.1, g p.2)) : Iso (M.expand e) (M.expand e') :=
  Iso.ofLocalIsometry (M.relabel e e' f g) (M.relabel_W_ψ e e' f g he)
    (M.relabelIsometry e' e f.symm g.symm)
    (fun w => M.expand_ext e' fun p => by
      show M.ampl e' (M.relabelIsometry e e' f g (M.relabelIsometry e' e f.symm g.symm w)) p = _
      rw [ampl_relabelIsometry, ampl_relabelIsometry, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply])
    (submatrixHom f.symm) (fun X => by ext i j; simp) (fun X => by ext i j; simp)
    (submatrixHom g.symm) (fun Y => by ext i j; simp) (fun Y => by ext i j; simp)

@[simp]
theorem relabelIso_ΦA (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (he : ∀ p, e' p = e (f p.1, g p.2)) (a : Matrix α α 𝒜) :
    (M.relabelIso e e' f g he).ΦA a = a.submatrix f f := rfl

@[simp]
theorem relabelIso_ΦB (e : α × β → ℂ) (e' : α' × β' → ℂ) (f : α' ≃ α) (g : β' ≃ β)
    (he : ∀ p, e' p = e (f p.1, g p.2)) (b : Matrix β β ℬ) :
    (M.relabelIso e e' f g he).ΦB b = b.submatrix g g := rfl

end Ancilla

namespace Iso

variable {M : BipartiteModel.{u} 𝒞 𝒜 ℬ} {M' : BipartiteModel.{u'} 𝒞' 𝒜' ℬ'}
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The unitary of an isomorphism, acting on each component of an `ℓ²` sum. -/
def expandCongrW (Φ : Iso M M') (e : α × β → ℂ) : (M.expand e).H ≃ₗᵢ[ℂ] (M'.expand e).H :=
  (M.ampl e).trans ((LinearIsometryEquiv.piLpCongrRight 2 fun _ : α × β => Φ.W).trans
    (M'.ampl e).symm)

theorem ampl_expandCongrW (Φ : Iso M M') (e : α × β → ℂ) (v : (M.expand e).H) (p : α × β) :
    M'.ampl e (Φ.expandCongrW e v) p = Φ.W (M.ampl e v p) := rfl

/-- **An isomorphism extends to the extensions by the same registers in the same state**: the
unitary acts on each component, and each player's isomorphism entrywise. -/
def expandCongr (Φ : Iso M M') (e : α × β → ℂ) : Iso (M.expand e) (M'.expand e) where
  W := Φ.expandCongrW e
  ΦA := mapMatrixStarAlgEquiv Φ.ΦA
  ΦB := mapMatrixStarAlgEquiv Φ.ΦB
  intertwineA X v := M'.expand_ext e fun p => by
    simp only [expand_π_πA_apply, ampl_expandCongrW, map_sum, mapMatrixStarAlgEquiv_apply,
      Matrix.map_apply, Φ.intertwineA]
  intertwineB Y v := M'.expand_ext e fun p => by
    simp only [expand_π_πB_apply, ampl_expandCongrW, map_sum, mapMatrixStarAlgEquiv_apply,
      Matrix.map_apply, Φ.intertwineB]
  W_ψ := M'.expand_ext e fun p => by
    simp only [ampl_expandCongrW, expand_ψ_apply, map_smul, Φ.W_ψ]

@[simp]
theorem expandCongr_ΦA (Φ : Iso M M') (e : α × β → ℂ) (X : Matrix α α 𝒜) :
    (Φ.expandCongr e).ΦA X = X.map Φ.ΦA := rfl

@[simp]
theorem expandCongr_ΦB (Φ : Iso M M') (e : α × β → ℂ) (Y : Matrix β β ℬ) :
    (Φ.expandCongr e).ΦB Y = Y.map Φ.ΦB := rfl

end Iso

/-! ## Isomorphisms of tensor-product models -/

section Tensor

variable {dA dB dA' dB' α β : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype dA'] [DecidableEq dA'] [Fintype dB'] [DecidableEq dB'] [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β]

/-- **The extension of a tensor-product model is the tensor-product model of the expanded vector**,
as an isomorphism (`BipartiteModel.tensorExpand`, inverted by `tensorUnexpand`). -/
def tensorExpandIso (ξ : dA × dB → ℂ) (e : α × β → ℂ) :
    Iso ((tensor ξ).expand e) (tensor (expVec e ξ)) :=
  Iso.ofLocalIsometry (tensorExpand ξ e) (tensorExpand_W_ψ ξ e) (unflattenIsometry ξ e)
    (flattenIsometry_unflattenIsometry ξ e) compSymmHom (fun _ => by ext; rfl)
    compHom_compSymmHom compSymmHom (fun _ => by ext; rfl) compHom_compSymmHom

@[simp]
theorem tensorExpandIso_ΦA (ξ : dA × dB → ℂ) (e : α × β → ℂ) (X : Matrix α α (Matrix dA dA ℂ)) :
    (tensorExpandIso ξ e).ΦA X = compHom X := rfl

@[simp]
theorem tensorExpandIso_ΦB (ξ : dA × dB → ℂ) (e : α × β → ℂ) (Y : Matrix β β (Matrix dB dB ℂ)) :
    (tensorExpandIso ξ e).ΦB Y = compHom Y := rfl

/-- The unitary of `ℂ^{dA × dB}` onto `ℂ^{dA' × dB'}` relabelling the two factors. -/
def tensorReindexW (f : dA ≃ dA') (g : dB ≃ dB') (ψ : dA × dB → ℂ) :
    (tensor ψ).H ≃ₗᵢ[ℂ] (tensor (ψ ∘ Prod.map f.symm g.symm)).H :=
  (euclid ψ).trans ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (f.prodCongr g)).trans
    (euclid (ψ ∘ Prod.map f.symm g.symm)).symm)

theorem tensorReindexW_apply (f : dA ≃ dA') (g : dB ≃ dB') (ψ : dA × dB → ℂ)
    (v : (tensor ψ).H) (q : dA' × dB') :
    WithLp.ofLp (tensorReindexW f g ψ v) q = WithLp.ofLp v (f.symm q.1, g.symm q.2) :=
  rfl

/-- **A tensor-product model is unchanged by relabelling its two factors**: along bijections
`f : dA ≃ dA'` and `g : dB ≃ dB'`, the model of `ψ` is the model of `ψ` relabelled, each player's
matrices relabelled along their factor. -/
def tensorReindexIso (f : dA ≃ dA') (g : dB ≃ dB') (ψ : dA × dB → ℂ) :
    Iso (tensor ψ) (tensor (ψ ∘ Prod.map f.symm g.symm)) where
  W := tensorReindexW f g ψ
  ΦA := submatrixStarAlgEquiv f.symm
  ΦB := submatrixStarAlgEquiv g.symm
  intertwineA X v := by
    refine PiLp.ext fun q => ?_
    show WithLp.ofLp ((tensor (ψ ∘ Prod.map f.symm g.symm)).π (aOp (X.submatrix f.symm f.symm))
      (tensorReindexW f g ψ v)) q = WithLp.ofLp (tensorReindexW f g ψ ((tensor ψ).π (aOp X) v)) q
    rw [tensor_π_apply, tensorReindexW_apply, tensor_π_apply]
    refine Fintype.sum_equiv ((f.prodCongr g).symm) _ _ fun ⟨j₁, j₂⟩ => ?_
    rw [tensorReindexW_apply]
    simp [aOp, Matrix.one_apply, g.symm.injective.eq_iff]
  intertwineB Y v := by
    refine PiLp.ext fun q => ?_
    show WithLp.ofLp ((tensor (ψ ∘ Prod.map f.symm g.symm)).π (bOp (Y.submatrix g.symm g.symm))
      (tensorReindexW f g ψ v)) q = WithLp.ofLp (tensorReindexW f g ψ ((tensor ψ).π (bOp Y) v)) q
    rw [tensor_π_apply, tensorReindexW_apply, tensor_π_apply]
    refine Fintype.sum_equiv ((f.prodCongr g).symm) _ _ fun ⟨j₁, j₂⟩ => ?_
    rw [tensorReindexW_apply]
    simp [bOp, Matrix.one_apply, f.symm.injective.eq_iff]
  W_ψ := by
    refine PiLp.ext fun q => ?_
    rw [tensorReindexW_apply]
    rfl

@[simp]
theorem tensorReindexIso_ΦA (f : dA ≃ dA') (g : dB ≃ dB') (ψ : dA × dB → ℂ)
    (X : Matrix dA dA ℂ) : (tensorReindexIso f g ψ).ΦA X = X.submatrix f.symm f.symm := rfl

@[simp]
theorem tensorReindexIso_ΦB (f : dA ≃ dA') (g : dB ≃ dB') (ψ : dA × dB → ℂ)
    (Y : Matrix dB dB ℂ) : (tensorReindexIso f g ψ).ΦB Y = Y.submatrix g.symm g.symm := rfl

end Tensor

end BipartiteModel

end MIPRE

end

end

/- MIPRE.Foundations.ModelReading -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Readings of an extended model along a regrouping of its registers

An extension `M.expand e` of a bipartite model by a register `α` for the first player and a
register `β` for the second (`MIPRE/Foundations/AncillaModel.lean`) fixes which registers each
player holds. The soundness analysis of the Pauli basis test reads one state along several such
assignments, its *cuts*: a register handed across the cut is read by the other player, and nothing
happens to the state. New in Phase 5 of `planning/mipco-track.md`, where the analysis is stated in
a bipartite model; this file is the model form of the matrix regroupings of the registers
(`Matrix.reindex` along `Equiv.prodAssoc` and its relatives) of that analysis.

* **A reading** (`BipartiteModel.recut`): along a bijection `σ : α × β ≃ α' × β'`, the state model
  of `M.expand e`, its space, state and representation unchanged, with the first player's
  `α' × α'` matrices and the second's `β' × β'` matrices acting through `σ`. What is computed in
  the state model (state norms, quadratic forms) is shared by all the readings of one extension.
  The entries of a reading are those of the extension read through `σ` (`recut_πA_apply`,
  `recut_πB_apply`; for the extension itself `expand_πA_apply`, `expand_πB_apply`,
  `expand_πA_mul_πB_apply`).
* **Handing the first player's outer register to the second player** (`moveEquiv`): the operators
  of that reading are operators of the extension (`recut_move_πA`, `recut_move_πB`), so an
  operator of one cut that is a product on the moved register is a product of the two players'
  operators of the other. With `smulKron_eq_diagonal_mul` and `compHom_smulKron_one`, these two
  lemmas are every change of cut the analysis makes.
* **A reading is isomorphic to the extension along the regrouped registers**
  (`BipartiteModel.recutIso`, from the local isometry `BipartiteModel.recutIsom`): the reindexing of
  the `ℓ²` sum, the players' algebras unchanged.
* **The two-sided compression** (`BipartiteModel.bornProb_expand_basisVec`): on the extension at a
  product basis vector (`basisVec`), a Born probability is the Born probability of the two
  reference entries.
-/

noncomputable section

namespace MIPRE

open Matrix OperatorMatrix
open scoped InnerProductSpace Kronecker

/-! ## Reindexing square matrices over a `⋆`-algebra -/

section Reindex

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- `Matrix.reindex` over a `⋆`-algebra, as a unital `⋆`-algebra homomorphism: the homomorphism
underlying `submatrixStarAlgEquiv σ.symm` (`MIPRE/Foundations/ModelIso.lean`), as `πA` and `πB`
of a model are unital. -/
def reindexStarAlgHomR (σ : n ≃ n') : Matrix n n R →⋆ₐ[ℂ] Matrix n' n' R where
  toAlgHom := (Matrix.reindexAlgEquiv ℂ R σ).toAlgHom
  map_star' X := by
    show Matrix.reindex σ σ (star X) = star (Matrix.reindex σ σ X)
    rw [star_eq_conjTranspose, star_eq_conjTranspose, conjTranspose_reindex]

@[simp]
theorem reindexStarAlgHomR_apply (σ : n ≃ n') (X : Matrix n n R) (i j : n') :
    reindexStarAlgHomR σ X i j = X (σ.symm i) (σ.symm j) := rfl

end Reindex

/-! ## Register operators as block matrices -/

section SmulKron

variable {R : Type*} [Ring R] [Algebra ℂ R] {α α' : Type*} [Fintype α] [DecidableEq α]
  [Fintype α']

/-- `X ⊗ P` is `(X ⊗ 1)(1 ⊗ P)`: the element on the diagonal, times the register operator. -/
theorem smulKron_eq_diagonal_mul (X : R) (P : Matrix α α ℂ) :
    smulKron X P = diagonal (fun _ => X) * smulKron 1 P := by
  ext a b
  rw [diagonal_mul, smulKron_apply, smulKron_apply, mul_smul_comm, mul_one]

variable [StarRing R]

/-- A register operator of the outer register, tensored with an element and a register operator of
the inner one, is one register operator of the pair of registers (`Matrix.comp`). -/
theorem compHom_smulKron_smulKron (X : R) (P : Matrix α α ℂ) (Q : Matrix α' α' ℂ) :
    compHom (smulKron (smulKron X P) Q) = smulKron X (Q ⊗ₖ P) := by
  ext p q
  rw [compHom_apply, smulKron_apply, Matrix.smul_apply, smulKron_apply, smul_smul,
    smulKron_apply, kronecker_apply]

/-- **A register operator of the outer register is a register operator of the pair**, acting as
the identity on the inner register. -/
theorem compHom_smulKron_one (Q : Matrix α' α' ℂ) :
    compHom (smulKron (1 : Matrix α α R) Q) = smulKron (1 : R) (Q ⊗ₖ (1 : Matrix α α ℂ)) := by
  rw [← compHom_smulKron_smulKron]
  congr 2
  exact (smulKron_one_one (R := R) (α := α)).symm

end SmulKron

/-! ## Moving a register across the cut, and product basis vectors -/

/-- The regrouping of registers handing the first player's outer register `γ` to the second
player: `((c, a), b) ↦ (a, (c, b))`. -/
def moveEquiv (γ α₀ β : Type*) : (γ × α₀) × β ≃ α₀ × (γ × β) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun q := ((q.2.1, q.1), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem moveEquiv_apply (γ α₀ β : Type*) (p : (γ × α₀) × β) :
    moveEquiv γ α₀ β p = (p.1.2, (p.1.1, p.2)) := rfl

@[simp]
theorem moveEquiv_symm_apply (γ α₀ β : Type*) (q : α₀ × (γ × β)) :
    (moveEquiv γ α₀ β).symm q = ((q.2.1, q.1), q.2.2) := rfl

section BasisVec

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The basis vector `|a₀⟩ ⊗ |b₀⟩` of a pair of registers. -/
def basisVec (a₀ : α) (b₀ : β) : α × β → ℂ := fun p => if p = (a₀, b₀) then 1 else 0

theorem basisVec_apply (a₀ : α) (b₀ : β) (p : α × β) :
    basisVec a₀ b₀ p = if p = (a₀, b₀) then 1 else 0 := rfl

/-- Exchanging the two registers exchanges the two reference points. -/
theorem basisVec_swap (a₀ : α) (b₀ : β) (p : β × α) : basisVec a₀ b₀ p.swap = basisVec b₀ a₀ p := by
  simp only [basisVec_apply, Prod.swap_eq_iff_eq_swap, Prod.swap_prod_mk]

/-- A product basis vector is a unit vector. -/
theorem norm_basisVec [Fintype α] [Fintype β] {a₀ : α} {b₀ : β} : ‖evec (basisVec a₀ b₀)‖ = 1 := by
  rw [evec, EuclideanSpace.norm_eq, Finset.sum_eq_single (a₀, b₀)]
  · simp [basisVec_apply]
  · intro p _ hp
    simp [basisVec_apply, hp]
  · intro h
    exact absurd (Finset.mem_univ _) h

end BasisVec

namespace BipartiteModel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]
variable {α β α' β' : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

/-! ## Readings of an extension -/

/-- **The reading of an extension along a regrouping of its registers**: the state model of
`M.expand e` (its space, state and representation), with the first player's `α' × α'` matrices and
the second player's `β' × β'` matrices acting through the bijection `σ : α × β ≃ α' × β'`. Two
readings of one extension differ only in their players' representations. -/
def recut (M : BipartiteModel 𝒞 𝒜 ℬ) (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    BipartiteModel (Matrix (α × β) (α × β) 𝒞) (Matrix α' α' 𝒜) (Matrix β' β' ℬ) where
  toStateModel := (M.expand e).toStateModel
  πA := (reindexStarAlgHomR σ.symm).comp (liftLeft.comp (mapMatrixStarAlgHom M.πA))
  πB := (reindexStarAlgHomR σ.symm).comp (liftRight.comp (mapMatrixStarAlgHom M.πB))
  commute X Y := by
    have h := (M.expand (e ∘ σ.symm)).commute X Y
    show _ * _ = _ * _
    simp only [StarAlgHom.comp_apply]
    rw [← map_mul, ← map_mul]
    exact congrArg _ h.eq

variable (M : BipartiteModel 𝒞 𝒜 ℬ)

/-- Every reading of an extension has the extension's state model. -/
@[simp]
theorem recut_toStateModel (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    (M.recut e σ).toStateModel = (M.expand e).toStateModel := rfl

/-- The first player's operators of a reading, entry by entry. -/
theorem recut_πA_apply (e : α × β → ℂ) (σ : α × β ≃ α' × β') (X : Matrix α' α' 𝒜)
    (p q : α × β) : (M.recut e σ).πA X p q
      = if (σ p).2 = (σ q).2 then M.πA (X (σ p).1 (σ q).1) else 0 := by
  show liftLeft (X.map M.πA) (σ p) (σ q) = _
  rw [liftLeft_apply, Matrix.map_apply]

/-- The second player's operators of a reading, entry by entry. -/
theorem recut_πB_apply (e : α × β → ℂ) (σ : α × β ≃ α' × β') (Y : Matrix β' β' ℬ)
    (p q : α × β) : (M.recut e σ).πB Y p q
      = if (σ p).1 = (σ q).1 then M.πB (Y (σ p).2 (σ q).2) else 0 := by
  show liftRight (Y.map M.πB) (σ p) (σ q) = _
  rw [liftRight_apply, Matrix.map_apply]

/-- The first player's operators of an extension, entry by entry. -/
theorem expand_πA_apply (e : α × β → ℂ) (X : Matrix α α 𝒜) (p q : α × β) :
    (M.expand e).πA X p q = if p.2 = q.2 then M.πA (X p.1 q.1) else 0 := by
  show liftLeft (X.map M.πA) p q = _
  rw [liftLeft_apply, Matrix.map_apply]

/-- The second player's operators of an extension, entry by entry. -/
theorem expand_πB_apply (e : α × β → ℂ) (Y : Matrix β β ℬ) (p q : α × β) :
    (M.expand e).πB Y p q = if p.1 = q.1 then M.πB (Y p.2 q.2) else 0 := by
  show liftRight (Y.map M.πB) p q = _
  rw [liftRight_apply, Matrix.map_apply]

/-- A product of the two players' operators of an extension, entry by entry. -/
theorem expand_πA_mul_πB_apply (e : α × β → ℂ) (X : Matrix α α 𝒜) (Y : Matrix β β ℬ)
    (p q : α × β) :
    ((M.expand e).πA X * (M.expand e).πB Y) p q = M.πA (X p.1 q.1) * M.πB (Y p.2 q.2) := by
  show (((liftLeft (β := β) (X.map M.πA) * liftRight (α := α) (Y.map M.πB) :
    Matrix (α × β) (α × β) 𝒞)) p q) = _
  rw [liftLeft_mul_liftRight, Matrix.map_apply, Matrix.map_apply]

/-! ## Moving the first player's outer register to the second player -/

variable {γ α₀ : Type*} [Fintype γ] [DecidableEq γ] [Fintype α₀] [DecidableEq α₀]

/-- **Reading lemma for the first player**: once the first player's outer register `γ` is handed
to the second player, an operator `X` of the first player's remaining register `α₀` is the
extension's operator `1_γ ⊗ X`. -/
theorem recut_move_πA (e : (γ × α₀) × β → ℂ) (X : Matrix α₀ α₀ 𝒜) :
    (M.recut e (moveEquiv γ α₀ β)).πA X
      = (M.expand e).πA (compHom (diagonal fun _ : γ => X)) := by
  ext ⟨⟨c, a⟩, b⟩ ⟨⟨c', a'⟩, b'⟩
  rw [recut_πA_apply, expand_πA_apply]
  simp only [moveEquiv, Equiv.coe_fn_mk, compHom_apply, Prod.mk.injEq]
  by_cases hc : c = c' <;> by_cases hb : b = b' <;> simp [hc, hb]

/-- **Reading lemma for the second player**: once the first player's outer register `γ` is handed
to the second player, an operator of the second player that is a product `Q ⊗ Y` of a register
operator `Q` of `γ` and an operator `Y` of the second player's own registers is the product of the
extension's first-player operator `Q ⊗ 1` and second-player operator `Y`. -/
theorem recut_move_πB (e : (γ × α₀) × β → ℂ) (Y : Matrix β β ℬ) (Q : Matrix γ γ ℂ) :
    (M.recut e (moveEquiv γ α₀ β)).πB (compHom (smulKron Y Q))
      = (M.expand e).πA (compHom (smulKron (1 : Matrix α₀ α₀ 𝒜) Q)) * (M.expand e).πB Y := by
  ext ⟨⟨c, a⟩, b⟩ ⟨⟨c', a'⟩, b'⟩
  rw [recut_πB_apply, expand_πA_mul_πB_apply]
  simp only [moveEquiv, Equiv.coe_fn_mk, compHom_apply, smulKron_apply]
  by_cases hc : c = c'
  · subst hc
    by_cases ha : a = a'
    · subst ha
      simp [map_smul]
    · simp [ha]
  · by_cases ha : a = a'
    · subst ha
      simp [map_smul]
    · simp [ha]

/-! ## A reading is isomorphic to the extension along the regrouped registers -/

section RecutIso

/-- The Hilbert space of a reading is the `ℓ²` sum (as for the extension, `BipartiteModel.ampl`). -/
def recutAmpl (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    (M.recut e σ).H ≃ₗᵢ[ℂ] OperatorMatrix.Ampl (α × β) M.H :=
  LinearIsometryEquiv.refl ℂ _

theorem recutAmpl_apply (e : α × β → ℂ) (σ : α × β ≃ α' × β') (v : (M.recut e σ).H)
    (p : α × β) : M.recutAmpl e σ v p = M.ampl e v p := rfl

/-- **The change of cut as a local isometry**: the extension along the regrouped registers onto
the reading of the original extension, by the reindexing of the `ℓ²` sum, the players' algebras
unchanged. -/
def recutIsom (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    LocalIsometry (M.expand (e ∘ σ.symm)) (M.recut e σ) where
  W := (M.recutAmpl e σ).symm.toLinearIsometry.comp
    ((OperatorMatrix.amplReindex (H := M.H) σ).comp (M.ampl (e ∘ σ.symm)).toLinearIsometry)
  ΦA := NonUnitalStarAlgHom.id ℂ _
  ΦB := NonUnitalStarAlgHom.id ℂ _
  intertwineA X v := by
    refine (M.recutAmpl e σ).injective (PiLp.ext fun p => ?_)
    show (OperatorMatrix.toCLM (((M.recut e σ).πA X).map M.π)
        (OperatorMatrix.amplReindex σ (M.ampl (e ∘ σ.symm) v))) p =
      OperatorMatrix.amplReindex σ (M.ampl (e ∘ σ.symm)
        ((M.expand (e ∘ σ.symm)).π ((M.expand (e ∘ σ.symm)).πA X) v)) p
    rw [OperatorMatrix.toCLM_apply, OperatorMatrix.amplReindex_apply, expand_π_πA_apply]
    rw [← Equiv.sum_comp σ.symm]
    simp only [Matrix.map_apply, recut_πA_apply, OperatorMatrix.amplReindex_apply,
      Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single (σ p).2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  intertwineB Y v := by
    refine (M.recutAmpl e σ).injective (PiLp.ext fun p => ?_)
    show (OperatorMatrix.toCLM (((M.recut e σ).πB Y).map M.π)
        (OperatorMatrix.amplReindex σ (M.ampl (e ∘ σ.symm) v))) p =
      OperatorMatrix.amplReindex σ (M.ampl (e ∘ σ.symm)
        ((M.expand (e ∘ σ.symm)).π ((M.expand (e ∘ σ.symm)).πB Y) v)) p
    rw [OperatorMatrix.toCLM_apply, OperatorMatrix.amplReindex_apply, expand_π_πB_apply]
    rw [← Equiv.sum_comp σ.symm]
    simp only [Matrix.map_apply, recut_πB_apply, OperatorMatrix.amplReindex_apply,
      Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (σ p).1]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm ha]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem recutAmpl_recutIsom_W (e : α × β → ℂ) (σ : α × β ≃ α' × β')
    (v : (M.expand (e ∘ σ.symm)).H) (p : α × β) :
    M.recutAmpl e σ ((M.recutIsom e σ).W v) p = M.ampl (e ∘ σ.symm) v (σ p) :=
  OperatorMatrix.amplReindex_apply σ _ p

@[simp]
theorem recutIsom_ΦA (e : α × β → ℂ) (σ : α × β ≃ α' × β') (X : Matrix α' α' 𝒜) :
    (M.recutIsom e σ).ΦA X = X := rfl

@[simp]
theorem recutIsom_ΦB (e : α × β → ℂ) (σ : α × β ≃ α' × β') (Y : Matrix β' β' ℬ) :
    (M.recutIsom e σ).ΦB Y = Y := rfl

/-- The change of cut carries the state to the state. -/
theorem recutIsom_W_ψ (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    (M.recutIsom e σ).W (M.expand (e ∘ σ.symm)).ψ = (M.recut e σ).ψ := by
  refine (M.recutAmpl e σ).injective (PiLp.ext fun p => ?_)
  show OperatorMatrix.amplReindex σ (M.ampl (e ∘ σ.symm) (M.expand (e ∘ σ.symm)).ψ) p = e p • M.ψ
  rw [OperatorMatrix.amplReindex_apply, expand_ψ_apply, Function.comp_apply,
    Equiv.symm_apply_apply]

/-- **A reading of an extension is isomorphic to the extension along the regrouped registers**:
the reindexing of the `ℓ²` sum, with the players' algebras unchanged (`recutIsom`). -/
def recutIso (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    Iso (M.expand (e ∘ σ.symm)) (M.recut e σ) :=
  Iso.ofLocalIsometry (M.recutIsom e σ) (M.recutIsom_W_ψ e σ)
    (fun w => (M.ampl (e ∘ σ.symm)).symm
      (OperatorMatrix.amplReindex (H := M.H) σ.symm (M.recutAmpl e σ w)))
    (fun w => (M.recutAmpl e σ).injective (PiLp.ext fun p => by
      rw [recutAmpl_recutIsom_W]
      show OperatorMatrix.amplReindex (H := M.H) σ.symm (M.recutAmpl e σ w) (σ p) = _
      rw [OperatorMatrix.amplReindex_apply, Equiv.symm_apply_apply]))
    id (fun _ => rfl) (fun _ => rfl) id (fun _ => rfl) (fun _ => rfl)

@[simp]
theorem recutIso_ΦA (e : α × β → ℂ) (σ : α × β ≃ α' × β') (X : Matrix α' α' 𝒜) :
    (M.recutIso e σ).ΦA X = X := rfl

@[simp]
theorem recutIso_ΦB (e : α × β → ℂ) (σ : α × β ≃ α' × β') (Y : Matrix β' β' ℬ) :
    (M.recutIso e σ).ΦB Y = Y := rfl

@[simp]
theorem recutIso_toLocalIsometry (e : α × β → ℂ) (σ : α × β ≃ α' × β') :
    (M.recutIso e σ).toLocalIsometry = M.recutIsom e σ := rfl

end RecutIso

/-! ## The two-sided compression at a product basis vector -/

/-- **The two-sided compression**: on the extension at a product basis vector `|a₀⟩ ⊗ |b₀⟩`, a
Born probability is the Born probability of the two reference entries. -/
theorem bornProb_expand_basisVec (a₀ : α) (b₀ : β) (X : Matrix α α 𝒜) (Y : Matrix β β ℬ) :
    (M.expand (basisVec a₀ b₀)).bornProb X Y = M.bornProb (X a₀ a₀) (Y b₀ b₀) := by
  have hψ : ∀ p : α × β, M.ampl (basisVec a₀ b₀) (M.expand (basisVec a₀ b₀)).ψ p
      = if p = (a₀, b₀) then M.ψ else 0 := fun p => by
    rw [expand_ψ_apply, basisVec]
    split_ifs <;> simp
  have hv : ∀ p : α × β,
      M.ampl (basisVec a₀ b₀) ((M.expand (basisVec a₀ b₀)).π
        ((M.expand (basisVec a₀ b₀)).πA X * (M.expand (basisVec a₀ b₀)).πB Y)
          (M.expand (basisVec a₀ b₀)).ψ) p
        = M.π (M.πA (X p.1 a₀) * M.πB (Y p.2 b₀)) M.ψ := by
    intro p
    rw [map_mul, mul_apply_eq_comp, expand_π_πA_apply]
    rw [Finset.sum_eq_single a₀]
    · rw [expand_π_πB_apply, Finset.sum_eq_single b₀]
      · rw [hψ, if_pos rfl, map_mul, mul_apply_eq_comp]
      · intro b _ hb
        rw [hψ, if_neg (by simp [hb]), map_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      rw [expand_π_πB_apply, Finset.sum_eq_zero, map_zero]
      intro b _
      rw [hψ, if_neg (by simp [ha]), map_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  show (⟪(M.expand (basisVec a₀ b₀)).ψ, (M.expand (basisVec a₀ b₀)).π
      ((M.expand (basisVec a₀ b₀)).πA X * (M.expand (basisVec a₀ b₀)).πB Y)
        (M.expand (basisVec a₀ b₀)).ψ⟫_ℂ).re =
    (⟪M.ψ, M.π (M.πA (X a₀ a₀) * M.πB (Y b₀ b₀)) M.ψ⟫_ℂ).re
  rw [← LinearIsometryEquiv.inner_map_map (M.ampl (basisVec a₀ b₀)), PiLp.inner_apply,
    Finset.sum_eq_single (a₀, b₀)]
  · rw [hv, hψ, if_pos rfl]
  · intro p _ hp
    rw [hψ, if_neg hp, inner_zero_left]
  · intro h
    exact absurd (Finset.mem_univ _) h

section Order

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ]
  [StarOrderedRing ℬ] [StarProper ℬ]

/-- **The value of a strategy of an extension at a product basis vector** is the value of the
families of its reference entries. -/
theorem povmValue_expand_basisVec (a₀ : α) (b₀ : β) {X Y A B : Type*} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : Game X Y A B) (PA : X → POVMIn A (Matrix α α 𝒜))
    (PB : Y → POVMIn B (Matrix β β ℬ)) (PA' : X → POVMIn A 𝒜) (PB' : Y → POVMIn B ℬ)
    (hA : ∀ x a, (PA x).op a a₀ a₀ = (PA' x).op a) (hB : ∀ y b, (PB y).op b b₀ b₀ = (PB' y).op b) :
    (M.expand (basisVec a₀ b₀)).povmValue G PA PB = M.povmValue G PA' PB' := by
  unfold povmValue condWin
  simp only [bornProb_expand_basisVec, hA, hB]

/-- **On an extension at a product basis vector, two families with the same reference entries have
the same inconsistency**: a Born probability sees only the reference entries. -/
theorem inconsistency_expand_basisVec_congr (a₀ : α) (b₀ : β) {Λ X : Type*} [Fintype Λ]
    [DecidableEq Λ] [Fintype X] (μ : X → ℝ) {P P' : X → POVMIn Λ (Matrix α α 𝒜)}
    {Q Q' : X → POVMIn Λ (Matrix β β ℬ)} (hP : ∀ x a, (P x).op a a₀ a₀ = (P' x).op a a₀ a₀)
    (hQ : ∀ x b, (Q x).op b b₀ b₀ = (Q' x).op b b₀ b₀) :
    (M.expand (basisVec a₀ b₀)).inconsistency μ P Q
      = (M.expand (basisVec a₀ b₀)).inconsistency μ P' Q' := by
  unfold inconsistency
  simp only [bornProb_expand_basisVec, hP, hQ]

end Order

end BipartiteModel

end MIPRE

end

end


