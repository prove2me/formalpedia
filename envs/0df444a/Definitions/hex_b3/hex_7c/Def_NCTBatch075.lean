-- Prove2me | Definitions.hex_b3.hex_7c.Def_NCTBatch075
-- name    : NCTBatch075
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:23:20.662503+00:00
-- url     : https://prove2.me/theorems/b37cc907-61cc-5748-b585-9802dbd316a5
-- title:
--   Weyl operators and qubit Pauli coordinates
-- statement:
--   A self-dual basis identifies the field-valued Weyl operators with tensor products of qubit Pauli operators. In these coordinates the maximally entangled state gives the correlations used by the honest strategy.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/BlockTwirl.lean
--   Companion modules in the same revision include MIPRE.Foundations.WeylEPR, MIPRE.Foundations.Introspection.TwirlDistance, MIPRE.Foundations.WeylBinary, MIPRE.Foundations.Introspection.HonestMagicSquare.

import Mathlib.LinearAlgebra.Matrix.Kronecker
import Definitions.hex_69.hex_6a.Def_NCTBatch034
import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_5e.hex_39.Def_NCTBatch039
import Definitions.hex_5b.hex_de.Def_NCTBatch074
import Definitions.hex_eb.hex_62.Def_NCTBatch027
import Definitions.hex_c3.hex_75.Def_NCTBatch051
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_c8.hex_33.Def_NCTBatch072

/- MIPRE.Foundations.WeylEPR -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The maximally entangled state of the Weyl system

`|EPR_q⟩^{⊗ n}` on two copies of `(C^q)^{⊗ n}`, normalized, and the one property the Pauli basis
test uses it for: **the two parties' Weyl operators act identically on it.**

That property is the reason the expansion stage of the appendix works at all. Its expanded state
adjoins `|EPR_q⟩^{⊗ M}` to each player, and the sign `(-1)^γ` that the strategy's own observables
carry is cancelled against one the *ancilla* observables carry; for that the ancilla halves must
be tied together, and `stateVec_epr_wX`/`stateVec_epr_wZ` is the tie.

## The general fact, and why the Weyl case is clean

For any operator, `(M ⊗ Id)|EPR⟩ = (Id ⊗ Mᵗ)|EPR⟩` (`stateVec_epr`) --- the maximally entangled
state transports an operator to the other factor at the cost of a transpose. Generalized Paulis
over a field of characteristic two are *real symmetric* matrices, so the transpose is the
identity map on them and the cost vanishes. Over `F_p` for odd `p` it would not: `τ^Z(b)` has
entries `ω^{tr(bj)}`, whose transpose is `τ^Z(b)` but whose conjugate is `τ^Z(-b)`, and the
bookkeeping reappears. This is the second dividend of the characteristic-two restriction, after
the operators being involutions.
-/

noncomputable section

namespace MIPRE.Weyl

open Finset Matrix MIPRE
open scoped Kronecker

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]

set_option linter.unusedSectionVars false

/-! ## The state -/

/-- The normalizing scalar `1/√N` of the maximally entangled state, `N = q^n`. -/
def eprScale : ℝ := (Real.sqrt (Fintype.card (n → F)))⁻¹

/-- **The normalized maximally entangled state** on two copies of `(C^q)^{⊗ n}`. -/
def epr : (n → F) × (n → F) → ℂ :=
  fun p => if p.1 = p.2 then ((eprScale (F := F) (n := n) : ℝ) : ℂ) else 0

@[simp] theorem epr_same (a : n → F) :
    epr (a, a) = ((eprScale (F := F) (n := n) : ℝ) : ℂ) := if_pos rfl

theorem epr_ne {a b : n → F} (h : a ≠ b) : epr (F := F) (n := n) (a, b) = 0 := if_neg h

/-- **The maximally entangled state is symmetric under exchanging the two halves.** -/
@[simp] theorem swapVec_epr : swapVec (epr (F := F) (n := n)) = epr := by
  funext p
  obtain ⟨a, b⟩ := p
  show epr (F := F) (n := n) (b, a) = epr (a, b)
  by_cases h : a = b
  · rw [h]
  · rw [epr_ne (Ne.symm h), epr_ne h]

theorem eprScale_sq : (eprScale (F := F) (n := n)) ^ 2 = (Fintype.card (n → F) : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < Fintype.card (n → F) := by
    exact_mod_cast Fintype.card_pos (α := n → F)
  rw [eprScale, inv_pow, Real.sq_sqrt hpos.le]

/-- The state is a unit vector. -/
theorem epr_unit : star (epr (F := F) (n := n)) ⬝ᵥ epr = 1 := by
  classical
  have hcard : (Fintype.card (n → F) : ℂ) ≠ 0 := card_ne_zero
  rw [dotProduct]
  have hterm : ∀ p : (n → F) × (n → F),
      star (epr (F := F) (n := n)) p * epr p
        = if p.1 = p.2 then ((eprScale (F := F) (n := n) ^ 2 : ℝ) : ℂ) else 0 := by
    intro p
    rw [Pi.star_apply, epr]
    by_cases h : p.1 = p.2
    · rw [if_pos h, if_pos h, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, sq]
    · rw [if_neg h, if_neg h, star_zero, mul_zero]
  rw [Finset.sum_congr rfl fun p (_ : p ∈ univ) => hterm p, eprScale_sq, ← Finset.sum_filter]
  have hdiag : {p ∈ (univ : Finset ((n → F) × (n → F))) | p.1 = p.2}
      = (univ : Finset (n → F)).diag := by
    ext p
    simp [Finset.mem_diag]
  rw [hdiag, Finset.sum_const, Finset.diag_card, Finset.card_univ, nsmul_eq_mul]
  push_cast
  rw [mul_inv_cancel₀ hcard]

/-! ## Transport to the other factor -/

theorem stateVec_entry (ψ : (n → F) × (n → F) → ℂ) (M : Matrix (n → F) (n → F) ℂ)
    (a b : n → F) :
    ((M ⊗ₖ (1 : Matrix (n → F) (n → F) ℂ)) *ᵥ ψ) (a, b) = ∑ k, M a k * ψ (k, b) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_ite_eq, mul_comm]

/-- **The maximally entangled state transports an operator to the other factor**, at the cost of
a transpose: `(M ⊗ Id)|EPR⟩ = (Id ⊗ Mᵗ)|EPR⟩`. -/
theorem stateVec_epr (M : Matrix (n → F) (n → F) ℂ) :
    stateVec (epr (F := F) (n := n)) M = stateVecB epr Mᵀ := by
  classical
  show WithLp.toLp 2 _ = WithLp.toLp 2 _
  congr 1
  funext p
  obtain ⟨a, b⟩ := p
  rw [stateVec_entry, stateVecB_entry,
    Finset.sum_eq_single b (fun k _ hk => by rw [epr_ne hk, mul_zero])
      fun hmem => absurd (Finset.mem_univ b) hmem,
    Finset.sum_eq_single a (fun l _ hl => by rw [epr_ne (Ne.symm hl), mul_zero])
      fun hmem => absurd (Finset.mem_univ a) hmem,
    Matrix.transpose_apply, epr_same, epr_same]

/-! ## The Weyl operators are symmetric

So the transpose in `stateVec_epr` costs nothing: the two parties' operators act identically on
the state. -/

@[simp] theorem wX_transpose (a : n → F) : (wX a)ᵀ = wX a := by
  ext j i
  rw [Matrix.transpose_apply, wX_apply, wX_apply]
  by_cases h : j = i + a
  · rw [if_pos h, if_pos (by rw [h, add_add_cancel_vec])]
  · rw [if_neg h, if_neg fun hh : i = j + a => h (by rw [hh, add_add_cancel_vec])]

@[simp] theorem wZ_transpose (b : n → F) : (wZ b)ᵀ = wZ b := by
  ext j i
  rw [Matrix.transpose_apply, wZ_apply, wZ_apply]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- **The two parties' `X`-type operators act identically on the maximally entangled state.** -/
theorem stateVec_epr_wX (a : n → F) :
    stateVec (epr (F := F) (n := n)) (wX a) = stateVecB epr (wX a) := by
  rw [stateVec_epr, wX_transpose]

/-- **The two parties' `Z`-type operators act identically on the maximally entangled state.** -/
theorem stateVec_epr_wZ (b : n → F) :
    stateVec (epr (F := F) (n := n)) (wZ b) = stateVecB epr (wZ b) := by
  rw [stateVec_epr, wZ_transpose]

/-- The same for the spectral projectors of either family, which are built from the operators by
a real Fourier average and are therefore symmetric too. -/
theorem stateVec_epr_proj {w : (n → F) → Matrix (n → F) (n → F) ℂ}
    (hw : ∀ a, (w a)ᵀ = w a) (e : n → F) :
    stateVec (epr (F := F) (n := n)) (proj w e) = stateVecB epr (proj w e) := by
  rw [stateVec_epr]
  congr 1
  rw [proj_def, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_smul, hw a]

/-! ## The syndrome projectors

`syn w v a` collects the spectral projectors along a level set of the pairing. Two facts the
expansion stage needs: it is a projective measurement, and it transports across the maximally
entangled state like each projector does. -/

variable {w : (n → F) → Matrix (n → F) (n → F) ℂ}

/-- **A coarse-grained eigenbasis measurement is a projective measurement**, indexed by the values
of the label. Orthogonality of the spectral projectors makes each element idempotent, and the level
sets partition the index group. -/
theorem isPVM_synOf {C : Type*} [Fintype C] [DecidableEq C] (hw : IsWeylFamily w)
    (φ : (n → F) → C) : IsPVM (synOf w φ) where
  isSelfAdjoint a := by
    rw [synOf, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun e _ => proj_conjTranspose hw e
  idem a := by
    rw [synOf, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single e (fun e' _ he' => ?_) fun hmem => absurd he hmem]
    · rw [proj_mul_proj hw, if_pos rfl]
    · rw [proj_mul_proj hw, if_neg fun hh => he' hh.symm]
  sum_eq_one := by
    rw [show (∑ a : C, synOf w φ a)
        = ∑ a : C, ∑ e ∈ univ.filter fun e => φ e = a, proj w e from rfl,
      Finset.sum_fiberwise (univ : Finset (n → F)) φ (proj w)]
    exact sum_proj hw

/-- **The syndrome projectors form a projective measurement**, indexed by the value of the
pairing. -/
theorem isPVM_syn (hw : IsWeylFamily w) (v : n → F) : IsPVM (syn w v) := by
  rw [syn_eq_synOf]; exact isPVM_synOf hw _

/-- **Coarse-grained eigenbasis projectors transport across the maximally entangled state**,
exactly: each spectral projector does (`stateVec_epr_proj`) and the level-set projector is a sum of
them. -/
theorem stateVec_epr_synOf {C : Type*} [DecidableEq C] (hw : ∀ a, (w a)ᵀ = w a)
    (φ : (n → F) → C) (o : C) :
    stateVec (epr (F := F) (n := n)) (synOf w φ o) = stateVecB epr (synOf w φ o) := by
  rw [synOf, stateVec_sum, stateVecB_sum]
  exact Finset.sum_congr rfl fun e _ => stateVec_epr_proj hw e

/-- **The syndrome projectors transport across the maximally entangled state**, exactly. -/
theorem stateVec_epr_syn (hw : ∀ a, (w a)ᵀ = w a) (v : n → F) (a : F) :
    stateVec (epr (F := F) (n := n)) (syn w v a) = stateVecB epr (syn w v a) := by
  rw [syn_eq_synOf]; exact stateVec_epr_synOf hw _ a

end MIPRE.Weyl

end

end

/- MIPRE.Foundations.Introspection.TwirlDistance -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Approximate commutation controls twirling in the state-dependent norm

This is the paper's `lem:mixing-U`, with constant one and all outcome sums explicit.
The state need not be invariant under any of the unitaries.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`), for unitaries and operators
of the first player's algebra. The unitaries are unitary on both sides: in infinite dimension an
isometry `U* U = 1` need not have `U U* = 1`, which the matrix proof took from finite
dimension.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
  {I : Type*} [Fintype I]

/-- Left multiplication by an isometry preserves the state-dependent squared norm. -/
theorem stateSqNorm_mul_of_isometry (U M : 𝒜) (hU : star U * U = 1) :
    Ψ.stateSqNorm (U * M) = Ψ.stateSqNorm M := by
  have h : star (Ψ.πA U) * Ψ.πA U = 1 := by rw [← map_star, ← map_mul, hU, map_one]
  simp only [BipartiteModel.stateSqNorm, BipartiteModel.stateNorm, map_mul,
    Ψ.snorm_mul_of_isometry h]

/-- Twirling against a finitely supported probability distribution. -/
def unitaryTwirl (μ : I → ℝ) (U : I → 𝒜) (M : 𝒜) : 𝒜 :=
  ∑ u, (μ u : ℂ) • (U u * M * star (U u))

/-- Jensen and left-unitary invariance bound the twirl error by the commutator error. -/
theorem unitaryTwirl_dist_le (μ : I → ℝ) (hμ0 : ∀ u, 0 ≤ μ u) (hμ1 : ∑ u, μ u = 1)
    (U : I → 𝒜) (hU : ∀ u, star (U u) * U u = 1) (hU' : ∀ u, U u * star (U u) = 1) (M : 𝒜) :
    Ψ.stateSqNorm (unitaryTwirl μ U M - M) ≤
      ∑ u, μ u * Ψ.stateSqNorm (M * star (U u) - star (U u) * M) := by
  classical
  have hconst : (∑ u, (μ u : ℂ) • M) = M := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hμ1, Complex.ofReal_one, one_smul]
  have hJ := Ψ.stateSqNorm_avg_le hμ0 hμ1
    (fun u => U u * M * star (U u)) (fun _ => M) (fun _ => 1) (by simp)
  simp only [mul_one, hconst] at hJ
  refine hJ.trans (le_of_eq ?_)
  unfold BipartiteModel.stateDist
  apply Finset.sum_congr rfl
  intro u _
  have hUU : U u * star (U u) = 1 := hU' u
  have hdiff : U u * M * star (U u) - M = U u * (M * star (U u) - star (U u) * M) := by
    rw [mul_sub, ← mul_assoc (U u) (star (U u)) M, hUU, one_mul, mul_assoc]
  rw [hdiff, stateSqNorm_mul_of_isometry Ψ _ _ (hU u)]

/-- The outcome-summed, question-averaged form, with no alphabet or dimension loss. -/
theorem unitaryTwirl_outcome_dist_le {X A : Type*} [Fintype X] [Fintype A]
    (D : X → ℝ) (hD : ∀ x, 0 ≤ D x)
    (μ : X → I → ℝ) (hμ0 : ∀ x u, 0 ≤ μ x u) (hμ1 : ∀ x, ∑ u, μ x u = 1)
    (U : X → I → 𝒜) (hU : ∀ x u, star (U x u) * U x u = 1)
    (hU' : ∀ x u, U x u * star (U x u) = 1) (M : X → A → 𝒜) :
    (∑ x, D x * ∑ a, Ψ.stateSqNorm (unitaryTwirl (μ x) (U x) (M x a) - M x a)) ≤
      ∑ x, D x * ∑ u, μ x u * ∑ a,
        Ψ.stateSqNorm (M x a * star (U x u) - star (U x u) * M x a) := by
  classical
  calc
    _ ≤ ∑ x, D x * ∑ a, ∑ u, μ x u *
        Ψ.stateSqNorm (M x a * star (U x u) - star (U x u) * M x a) := by
      apply Finset.sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hD x)
      exact Finset.sum_le_sum fun a _ => unitaryTwirl_dist_le Ψ (μ x) (hμ0 x) (hμ1 x)
        (U x) (hU x) (hU' x) (M x a)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.WeylBinary -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# From qudits to qubits: the generalized Pauli system is a qubit Pauli system

Blueprint `lem:pauli-binary`. A self-dual basis of `F_q` over `F_2` identifies `F_q^n` with
`F_2^{n x k}`, and under that identification **every piece of the Weyl data over `F_q` becomes the
corresponding piece over `F_2`**: the form `trDot`, the two operator families, their spectral
projectors, and the maximally entangled state.
-/

noncomputable section

namespace MIPRE.Weyl

open Finset Matrix MIPRE MIPRE.LowDegree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-! ## The relabelling -/

/-- **The coordinate relabelling** `F_q^n ≃ F_2^{n x k}` attached to a basis `b` of `F_q` over
`F_2`: send `a` to its matrix of coordinates. -/
def binEquiv (b : Module.Basis ι (ZMod 2) F) : (n → F) ≃ (n × ι → ZMod 2) :=
  (Equiv.piCongrRight fun _ => b.equivFun.toEquiv).trans (Equiv.curry n ι (ZMod 2)).symm

variable {b : Module.Basis ι (ZMod 2) F}

@[simp] theorem binEquiv_apply (a : n → F) (p : n × ι) :
    binEquiv (n := n) b a p = b.repr (a p.1) p.2 := rfl

theorem binEquiv_add (a a' : n → F) :
    binEquiv (n := n) b (a + a') = binEquiv b a + binEquiv b a' := by
  funext p
  simp [Pi.add_apply]

theorem binEquiv_injective : Function.Injective (binEquiv (n := n) b) :=
  (binEquiv b).injective

theorem binEquiv_eq_iff (a a' : n → F) :
    binEquiv (n := n) b a = binEquiv b a' ↔ a = a' :=
  (binEquiv b).apply_eq_iff_eq

/-! ## The form -/

/-- **Self-duality is exactly what makes the form transport.** -/
theorem trDot_binEquiv (hb : IsSelfDualBasis b) (a a' : n → F) :
    trDot (binEquiv (n := n) b a) (binEquiv b a') = trDot a a' := by
  rw [trDot, trDot, Algebra.trace_self_apply, Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [trace_mul_eq_dot hb]
  rfl

/-! ## The operator families

Both are carried over by `Matrix.submatrix` along the relabelling --- which is conjugation by the
permutation unitary the paper calls the isometry `phi`, written as a reindexing of rows and
columns so that no unitary has to be constructed. -/

/-- **The `X`-type family transports**, and needs no self-duality: the relabelling is additive,
which is all a shift knows about. -/
theorem wX_binEquiv (a : n → F) :
    (wX (binEquiv (n := n) b a)).submatrix (binEquiv b) (binEquiv b) = wX a := by
  ext j i
  rw [Matrix.submatrix_apply, wX_apply, wX_apply]
  by_cases h : j = i + a
  · rw [if_pos h, if_pos (by rw [h, binEquiv_add])]
  · rw [if_neg h, if_neg ?_]
    intro hh
    exact h (binEquiv_eq_iff (b := b) j (i + a) |>.mp (by rw [hh, binEquiv_add]))

/-- **The `Z`-type family transports**, by self-duality of the basis. -/
theorem wZ_binEquiv (hb : IsSelfDualBasis b) (c : n → F) :
    (wZ (binEquiv (n := n) b c)).submatrix (binEquiv b) (binEquiv b) = wZ c := by
  ext j i
  rw [Matrix.submatrix_apply, wZ_apply, wZ_apply, trDot_binEquiv hb]
  by_cases h : j = i
  · rw [if_pos h, if_pos (by rw [h])]
  · rw [if_neg h, if_neg fun hh => h (binEquiv_eq_iff (b := b) j i |>.mp hh)]

/-! ## The spectral projectors

The Fourier average commutes with the relabelling: the index group is reindexed by it, the
character is the transported form, and the normalization is the same cardinality counted on
either side. -/

theorem card_binEquiv (b : Module.Basis ι (ZMod 2) F) :
    Fintype.card (n × ι → ZMod 2) = Fintype.card (n → F) :=
  (Fintype.card_congr (binEquiv (n := n) b)).symm

/-- **The Fourier average commutes with the relabelling**, for an arbitrary family: no group law
and no self-duality beyond the form's. -/
theorem proj_binEquiv (hb : IsSelfDualBasis b)
    (w : (n × ι → ZMod 2) → Matrix (n × ι → ZMod 2) (n × ι → ZMod 2) ℂ) (e : n → F) :
    (proj w (binEquiv b e)).submatrix (binEquiv b) (binEquiv b)
      = proj (fun a => (w (binEquiv (n := n) b a)).submatrix (binEquiv b) (binEquiv b)) e := by
  ext j i
  rw [Matrix.submatrix_apply, proj_def, proj_def, card_binEquiv (n := n) b]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, smul_eq_mul]
  congr 1
  refine Fintype.sum_equiv (binEquiv (n := n) b).symm _ _ fun x => ?_
  rw [← trDot_binEquiv hb ((binEquiv (n := n) b).symm x) e, Equiv.apply_symm_apply]

/-- **The `Z`-side projectors transport.** -/
theorem proj_wZ_binEquiv (hb : IsSelfDualBasis b) (e : n → F) :
    (proj wZ (binEquiv (n := n) b e)).submatrix (binEquiv b) (binEquiv b)
      = proj (wZ (F := F) (n := n)) e := by
  rw [proj_binEquiv hb]
  congr 1
  exact funext fun a => wZ_binEquiv hb a

/-- **The `X`-side projectors transport.** -/
theorem proj_wX_binEquiv (hb : IsSelfDualBasis b) (e : n → F) :
    (proj wX (binEquiv (n := n) b e)).submatrix (binEquiv b) (binEquiv b)
      = proj (wX (F := F) (n := n)) e := by
  rw [proj_binEquiv hb]
  congr 1
  exact funext fun a => wX_binEquiv a

/-! ## The maximally entangled state -/

theorem eprScale_binEquiv (b : Module.Basis ι (ZMod 2) F) :
    eprScale (F := ZMod 2) (n := n × ι) = eprScale (F := F) (n := n) := by
  rw [eprScale, eprScale, card_binEquiv (n := n) b]

/-- **The maximally entangled state transports**: `phi ⊗ phi |EPR_q⟩^{⊗ n} = |EPR_2⟩^{⊗ nk}`,
in the relabelled form. Both sides are the normalized diagonal, and a relabelling of the index set
preserves the diagonal; the two normalizations agree because the two index sets have the same
cardinality. -/
theorem epr_binEquiv (p : (n → F) × (n → F)) :
    epr (F := ZMod 2) (n := n × ι) (binEquiv b p.1, binEquiv b p.2) = epr p := by
  obtain ⟨a, a'⟩ := p
  by_cases h : a = a'
  · subst h
    rw [epr_same, epr_same, eprScale_binEquiv (n := n) b]
  · rw [epr_ne fun hh => h ((binEquiv_eq_iff a a').mp hh), epr_ne h]

/-! ## The five items together -/

/-- **`lem:pauli-binary`.** Given a self-dual basis of `F_q` over `F_2`, the coordinate
relabelling carries the whole Weyl system over `F_q` on `n` registers to the Weyl system over
`F_2` on `n x k` registers --- the maximally entangled state, both operator families, and both
families of spectral projectors.

The paper's `phi` is a genuine isometry `(C^q)^{⊗ L} → (C^2)^{⊗ Lk}` and the transported operator
is `phi^† (...) phi`; here the isometry is a bijection of basis index sets, so conjugating by it is
`Matrix.submatrix`, and no unitary has to be built. -/
theorem pauli_binary (hb : IsSelfDualBasis b) :
    (∀ p : (n → F) × (n → F),
        epr (F := ZMod 2) (n := n × ι) (binEquiv b p.1, binEquiv b p.2) = epr p) ∧
      (∀ a : n → F, (wX (binEquiv (n := n) b a)).submatrix (binEquiv b) (binEquiv b) = wX a) ∧
      (∀ c : n → F, (wZ (binEquiv (n := n) b c)).submatrix (binEquiv b) (binEquiv b) = wZ c) ∧
      (∀ e : n → F,
        (proj wX (binEquiv (n := n) b e)).submatrix (binEquiv b) (binEquiv b) = proj wX e) ∧
      (∀ e : n → F,
        (proj wZ (binEquiv (n := n) b e)).submatrix (binEquiv b) (binEquiv b) = proj wZ e) :=
  ⟨epr_binEquiv, wX_binEquiv, wZ_binEquiv hb, proj_wX_binEquiv hb, proj_wZ_binEquiv hb⟩

/-- **The relabelling exists** for every field of characteristic two and odd degree over `F_2`:
`lem:pauli-binary` composed with the existence half of `lem:self-dual-basis`. The oddness is the
hypothesis of `exists_isSelfDualBasis_isNormalBasis`, not of anything here; the paper's admissible
field sizes satisfy it. -/
theorem exists_binEquiv_pauli_binary (hodd : Odd (Module.finrank (ZMod 2) F)) (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ (k : ℕ) (b : Module.Basis (Fin k) (ZMod 2) F), IsSelfDualBasis b ∧ IsNormalBasis b ∧
      (∀ p : (n → F) × (n → F),
          epr (F := ZMod 2) (n := n × Fin k) (binEquiv b p.1, binEquiv b p.2) = epr p) ∧
        (∀ a : n → F, (wX (binEquiv (n := n) b a)).submatrix (binEquiv b) (binEquiv b) = wX a) ∧
        (∀ c : n → F, (wZ (binEquiv (n := n) b c)).submatrix (binEquiv b) (binEquiv b) = wZ c) ∧
        (∀ e : n → F,
          (proj wX (binEquiv (n := n) b e)).submatrix (binEquiv b) (binEquiv b) = proj wX e) ∧
        (∀ e : n → F,
          (proj wZ (binEquiv (n := n) b e)).submatrix (binEquiv b) (binEquiv b) = proj wZ e) := by
  classical
  obtain ⟨b, hsd, hnb⟩ := exists_isSelfDualBasis_isNormalBasis (ZMod 2) F (ZMod.charP 2) hodd
  obtain ⟨h1, h2, h3, h4, h5⟩ := pauli_binary (n := n) hsd
  exact ⟨_, b, hsd, hnb, h1, h2, h3, h4, h5⟩

/-! ## The target system is qubits, register by register

The binary Weyl system is `Weyl` at `F = F_2` and index set `n x k`, whose matrices are indexed by
the functions `n x k → F_2` --- that is, by the computational basis of `(C^2)^{⊗ nk}`. These three
identities say that the operators are the *tensor products* of the single-qubit ones, in the only
sense the one-matrix presentation can state it: entry by entry, as a product over the qubits. They
are what makes "these are qubit Paulis" a checked statement rather than a reading of the encoding.
-/

section Qubits

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Over `F_2` the form is the plain dot product: the field trace of a one-dimensional extension
is the identity. -/
theorem trDot_two (a c : m → ZMod 2) : trDot a c = ∑ p, a p * c p := by
  rw [trDot, Algebra.trace_self_apply]

/-- The character of the binary form factorizes over the qubits. -/
theorem sgn_trDot_two (a c : m → ZMod 2) : sgn (trDot a c) = ∏ p, sgn (a p * c p) := by
  rw [trDot_two, sgn_sum]

/-- **The binary `Z`-type operator is the tensor product of single-qubit `Z`s**: it is diagonal
(`wZ_apply`) and its diagonal entries are products over the qubits. -/
theorem wZ_two_diag (c i : m → ZMod 2) : wZ c i i = ∏ p, sgn (c p * i p) := by
  rw [wZ_apply, if_pos rfl, sgn_trDot_two]

/-- **The binary `X`-type operator is the tensor product of single-qubit `X`s**: every entry is
the product of the single-qubit entries. -/
theorem wX_two_apply (a j i : m → ZMod 2) :
    wX a j i = ∏ p, (if j p = i p + a p then (1 : ℂ) else 0) := by
  rw [wX_apply]
  by_cases h : j = i + a
  · rw [if_pos h, Finset.prod_eq_one]
    intro p _
    rw [if_pos (by rw [h]; rfl)]
  · rw [if_neg h]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)).symm

end Qubits

end MIPRE.Weyl

end

end

/- MIPRE.Foundations.Introspection.HonestMagicSquare -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The Magic Square extension of an arbitrary anticommuting pair

This is the concrete operator construction needed by the honest Pauli test.
It adds one qubit and retains the original observables at cells zero and four.
The row and column identities use the actual Magic Square layout and parity.
No game completeness statement is assumed.
-/

noncomputable section

namespace MIPRE.Introspection.HonestMagicSquare

open Matrix Finset LCS LCS.MagicSquare
open scoped Kronecker

/-- The actual Magic Square cell, with its fixed nine-cell carrier exposed. -/
def cellIndex (c : Fin layout.r) (j : Fin 3) : Fin 9 := cell c j

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem observable_kronecker {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (hA : IsObservable A) (hB : IsObservable B) : IsObservable (A ⊗ₖ B) where
  involutive := by rw [← mul_kronecker_mul, hA.involutive, hB.involutive, one_kronecker_one]
  self_adjoint := by
    change (A ⊗ₖ B)ᴴ = A ⊗ₖ B
    rw [conjTranspose_kronecker]
    exact congrArg₂ (fun A B => A ⊗ₖ B) hA.self_adjoint hB.self_adjoint

theorem observable_one : IsObservable (1 : Matrix I I ℂ) :=
  ⟨one_mul _, star_one _⟩

theorem observable_mul {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hc : Commute A B) :
    IsObservable (A * B) where
  involutive := by
    calc A * B * (A * B) = A * (B * A) * B := by simp only [mul_assoc]
      _ = A * (A * B) * B := by rw [hc.eq]
      _ = (A * A) * (B * B) := by simp only [mul_assoc]
      _ = 1 := by rw [hA.involutive, hB.involutive, one_mul]
  self_adjoint := by rw [star_mul, hA.self_adjoint, hB.self_adjoint, hc.eq]

omit [DecidableEq I] in
theorem tensor_commute {A B : Matrix I I ℂ}
    {C D : Matrix (Fin 2) (Fin 2) ℂ} (hAB : Commute A B) (hCD : Commute C D) :
    Commute (A ⊗ₖ C) (B ⊗ₖ D) := by
  change (A ⊗ₖ C) * (B ⊗ₖ D) = (B ⊗ₖ D) * (A ⊗ₖ C)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAB.eq, hCD.eq]

omit [DecidableEq I] in
theorem tensor_anticommute {A B : Matrix I I ℂ}
    {C D : Matrix (Fin 2) (Fin 2) ℂ}
    (hAB : A * B = -(B * A)) (hCD : C * D = -(D * C)) :
    Commute (A ⊗ₖ C) (B ⊗ₖ D) := by
  change (A ⊗ₖ C) * (B ⊗ₖ D) = (B ⊗ₖ D) * (A ⊗ₖ C)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, hAB, hCD]
  ext i j
  exact neg_mul_neg _ _

/-- The nine observables, on the original space tensor one additional qubit. -/
def grid (A B : Matrix I I ℂ) : Fin 9 → Matrix (I × Fin 2) (I × Fin 2) ℂ
  | 0 => A ⊗ₖ 1
  | 1 => 1 ⊗ₖ Pauli.X
  | 2 => A ⊗ₖ Pauli.X
  | 3 => 1 ⊗ₖ Pauli.Z
  | 4 => B ⊗ₖ 1
  | 5 => B ⊗ₖ Pauli.Z
  | 6 => A ⊗ₖ Pauli.Z
  | 7 => B ⊗ₖ Pauli.X
  | 8 => (A * B) ⊗ₖ (Pauli.Z * Pauli.X)

@[simp] theorem grid_zero (A B : Matrix I I ℂ) : grid A B 0 = A ⊗ₖ 1 := rfl
@[simp] theorem grid_four (A B : Matrix I I ℂ) : grid A B 4 = B ⊗ₖ 1 := rfl

theorem ZX_anticomm : Pauli.Z * Pauli.X = -(Pauli.X * Pauli.Z) := by
  rw [Pauli.X_anticomm_Z]
  simp

theorem grid_isObservable {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (j : Fin 9) : IsObservable (grid A B j) := by
  fin_cases j <;> simp only [grid]
  · exact observable_kronecker hA observable_one
  · exact observable_kronecker observable_one Pauli.isObservable_X
  · exact observable_kronecker hA Pauli.isObservable_X
  · exact observable_kronecker observable_one Pauli.isObservable_Z
  · exact observable_kronecker hB observable_one
  · exact observable_kronecker hB Pauli.isObservable_Z
  · exact observable_kronecker hA Pauli.isObservable_Z
  · exact observable_kronecker hB Pauli.isObservable_X
  · rw [mul_kronecker_mul]
    exact observable_mul (observable_kronecker hA Pauli.isObservable_Z)
      (observable_kronecker hB Pauli.isObservable_X) (tensor_anticommute hAB ZX_anticomm)

/-- The first two observables in each actual row or column commute. -/
theorem first_second_commute {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (c : Fin layout.r) :
    Commute (grid A B (cellIndex c 0)) (grid A B (cellIndex c 1)) := by
  fin_cases c <;> simp only [cellIndex, cell, cellNat, grid]
  · exact tensor_commute (Commute.one_right _) (Commute.one_left _)
  · exact tensor_commute (Commute.one_left _) (Commute.one_right _)
  · exact tensor_anticommute hAB ZX_anticomm
  · exact tensor_commute (Commute.one_right _) (Commute.one_left _)
  · exact tensor_commute (Commute.one_left _) (Commute.one_right _)
  · exact tensor_anticommute hAB Pauli.X_anticomm_Z

/-- The last cell is the signed product of the first two cells. -/
theorem third_eq (A B : Matrix I I ℂ) (c : Fin layout.r) :
    grid A B (cellIndex c 2) = ((-1 : ℂ) ^ (game.b c).val) •
      (grid A B (cellIndex c 0) * grid A B (cellIndex c 1)) := by
  fin_cases c <;> simp only [cellIndex, cell, cellNat, grid, game]
  all_goals norm_num
  all_goals rw [← mul_kronecker_mul]
  all_goals try simp only [mul_one, one_mul]
  rw [ZX_anticomm]
  ext i j
  exact mul_neg _ _

theorem cells_commute {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (c : Fin layout.r) (s t : Fin 3) :
    Commute (grid A B (cellIndex c s)) (grid A B (cellIndex c t)) := by
  have h := first_second_commute hAB c
  have h02 : Commute (grid A B (cellIndex c 0)) (grid A B (cellIndex c 2)) := by
    rw [third_eq]
    exact ((Commute.refl _).mul_right h).smul_right _
  have h12 : Commute (grid A B (cellIndex c 1)) (grid A B (cellIndex c 2)) := by
    rw [third_eq]
    exact (h.symm.mul_right (Commute.refl _)).smul_right _
  fin_cases s <;> fin_cases t
  · exact Commute.refl _
  · exact h
  · exact h02
  · exact h.symm
  · exact Commute.refl _
  · exact h12
  · exact h02.symm
  · exact h12.symm
  · exact Commute.refl _

/-- Every row has even parity and the last column has odd parity. -/
theorem row_product {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) :
    grid A B (cellIndex c 0) * grid A B (cellIndex c 1) * grid A B (cellIndex c 2) =
      ((-1 : ℂ) ^ (game.b c).val) • (1 : Matrix (I × Fin 2) (I × Fin 2) ℂ) := by
  rw [third_eq, mul_smul_comm]
  congr 1
  exact (observable_mul (grid_isObservable hA hB hAB _) (grid_isObservable hA hB hAB _)
    (first_second_commute hAB c)).involutive

/-- The binary measurement of an arbitrary cell. -/
def variableOp (A B : Matrix I I ℂ) (j : Fin 9) (b : ZMod 2) :
    Matrix (I × Fin 2) (I × Fin 2) ℂ := observableToProjector (grid A B j) b

theorem variableOp_isPVM {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A)) (j : Fin 9) :
    IsPVM (variableOp A B j) := by
  have h := isMeasurementSystem_observableToProjector _ (grid_isObservable hA hB hAB j)
  exact ⟨h.self_adjoint, h.idempotent, h.sum_one⟩

/-- The joint measurement of the three cells of a row or column. -/
def constraintOp (A B : Matrix I I ℂ) (c : Fin layout.r) (a : Fin 3 → ZMod 2) :
    Matrix (I × Fin 2) (I × Fin 2) ℂ :=
  variableOp A B (cellIndex c 0) (a 0) * variableOp A B (cellIndex c 1) (a 1) *
    variableOp A B (cellIndex c 2) (a 2)

def tripleEquiv : (Fin 3 → ZMod 2) ≃ (ZMod 2 × ZMod 2) × ZMod 2 where
  toFun a := ((a 0, a 1), a 2)
  invFun a := ![a.1.1, a.1.2, a.2]
  left_inv a := by funext j; fin_cases j <;> rfl
  right_inv a := by rcases a with ⟨⟨a, b⟩, c⟩; rfl

theorem constraintOp_isPVM {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) : IsPVM (constraintOp A B c) := by
  have hc (s t : Fin 3) (a b : ZMod 2) :
      Commute (variableOp A B (cellIndex c s) a) (variableOp A B (cellIndex c t) b) :=
    commute_observableToProjector (cells_commute hAB c s t) a b
  have h01 := joint_measurement_isPVM _ _ (variableOp_isPVM hA hB hAB (cellIndex c 0))
    (variableOp_isPVM hA hB hAB (cellIndex c 1)) (hc 0 1)
  have h012 := joint_measurement_isPVM _ _ h01 (variableOp_isPVM hA hB hAB (cellIndex c 2))
    (fun a b => (hc 0 2 a.1 b).mul_left (hc 1 2 a.2 b))
  refine ⟨fun a => h012.isSelfAdjoint (tripleEquiv a),
    fun a => h012.idem (tripleEquiv a), ?_⟩
  calc
    _ = ∑ a : (ZMod 2 × ZMod 2) × ZMod 2,
        (variableOp A B (cellIndex c 0) a.1.1 * variableOp A B (cellIndex c 1) a.1.2) *
          variableOp A B (cellIndex c 2) a.2 :=
      Fintype.sum_equiv tripleEquiv _ _ (fun _ => rfl)
    _ = 1 := h012.sum_eq_one

theorem observable_commute_projector {A B : Matrix I I ℂ} (h : Commute A B)
    (b : ZMod 2) : Commute A (observableToProjector B b) := by
  unfold observableToProjector
  exact ((Commute.one_right _).add_right (h.smul_right _)).smul_right _

theorem variable_constraint_commute {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (c : Fin layout.r) (j : Fin 3)
    (a : Fin 3 → ZMod 2) (b : ZMod 2) :
    Commute (variableOp A B (cellIndex c j) b) (constraintOp A B c a) := by
  unfold constraintOp
  apply Commute.mul_right
  · exact (commute_observableToProjector (cells_commute hAB c j 0) b (a 0)).mul_right
      (commute_observableToProjector (cells_commute hAB c j 1) b (a 1))
  · exact commute_observableToProjector (cells_commute hAB c j 2) b (a 2)

set_option backward.isDefEq.respectTransparency false in
theorem constraint_eigen {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) (a : Fin 3 → ZMod 2) (j : Fin 3) :
    grid A B (cellIndex c j) * constraintOp A B c a =
      ((-1 : ℂ) ^ (a j).val) • constraintOp A B c a := by
  have he (j : Fin 3) : grid A B (cellIndex c j) * variableOp A B (cellIndex c j) (a j) =
      ((-1 : ℂ) ^ (a j).val) • variableOp A B (cellIndex c j) (a j) :=
    observable_mul_observableToProjector
      (grid A B (cellIndex c j)) (grid_isObservable hA hB hAB _) (a j)
  have hc (j k : Fin 3) : Commute (grid A B (cellIndex c j))
      (variableOp A B (cellIndex c k) (a k)) :=
    observable_commute_projector (cells_commute hAB c j k) (a k)
  change _ * (_ * _ * _) = _ • (_ * _ * _)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · rw [← mul_assoc, ← mul_assoc, he 0, smul_mul_assoc, smul_mul_assoc]
  · calc
      _ = variableOp A B (cellIndex c 0) (a 0) *
          (grid A B (cellIndex c 1) * variableOp A B (cellIndex c 1) (a 1)) *
          variableOp A B (cellIndex c 2) (a 2) := by
        rw [← mul_assoc, ← mul_assoc, (hc 1 0).eq]
        simp only [mul_assoc]
      _ = _ := by rw [he 1, mul_smul_comm, smul_mul_assoc]
  · rw [← mul_assoc, (hc 2 0 |>.mul_right (hc 2 1)).eq, mul_assoc, he 2, mul_smul_comm]

theorem sign_injective : Function.Injective (fun b : ZMod 2 => (-1 : ℂ) ^ b.val) := by
  intro x y h
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
      simp_all [ZMod.val_zero, zmod_two_val_one]
  all_goals norm_num at h

/-- A parity-violating constraint answer has zero effect. -/
theorem constraint_wrong_parity {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) (a : Fin 3 → ZMod 2)
    (ha : a 0 + a 1 + a 2 ≠ game.b c) : constraintOp A B c a = 0 := by
  have h : ((-1 : ℂ) ^ (game.b c).val) • constraintOp A B c a =
      ((-1 : ℂ) ^ (a 0 + a 1 + a 2).val) • constraintOp A B c a := by
    calc
      _ = (grid A B (cellIndex c 0) * grid A B (cellIndex c 1) * grid A B (cellIndex c 2)) *
          constraintOp A B c a := by rw [row_product hA hB hAB, smul_mul_assoc, one_mul]
      _ = _ := by
        simp only [mul_assoc, constraint_eigen hA hB hAB, mul_smul_comm, smul_smul]
        congr 1
        rw [← sign_mul, ← sign_mul]
        ring
  have hs : ((-1 : ℂ) ^ (game.b c).val) - ((-1 : ℂ) ^ (a 0 + a 1 + a 2).val) ≠ 0 := by
    exact sub_ne_zero.mpr (fun hs => ha (sign_injective hs.symm))
  have hz : (((-1 : ℂ) ^ (game.b c).val) - ((-1 : ℂ) ^ (a 0 + a 1 + a 2).val)) •
      constraintOp A B c a = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left hs

set_option backward.isDefEq.respectTransparency false in
/-- A disagreement on an incident cell has zero joint effect. -/
theorem constraint_disagreement {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) (a : Fin 3 → ZMod 2) (j : Fin 3) (b : ZMod 2)
    (hab : a j ≠ b) : constraintOp A B c a * variableOp A B (cellIndex c j) b = 0 := by
  have horth := (variableOp_isPVM hA hB hAB (cellIndex c j)).orthogonal hab
  have hc (s t : Fin 3) (u v : ZMod 2) :
      Commute (variableOp A B (cellIndex c s) u) (variableOp A B (cellIndex c t) v) :=
    commute_observableToProjector (cells_commute hAB c s t) u v
  unfold constraintOp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · calc
      _ = variableOp A B (cellIndex c 0) (a 0) *
          (variableOp A B (cellIndex c 1) (a 1) *
            (variableOp A B (cellIndex c 2) (a 2) * variableOp A B (cellIndex c 0) b)) := by
        simp only [mul_assoc]
      _ = variableOp A B (cellIndex c 0) (a 0) *
          ((variableOp A B (cellIndex c 1) (a 1) * variableOp A B (cellIndex c 0) b) *
            variableOp A B (cellIndex c 2) (a 2)) := by
        rw [(hc 2 0 (a 2) b).eq, mul_assoc]
      _ = (variableOp A B (cellIndex c 0) (a 0) * variableOp A B (cellIndex c 0) b) *
          variableOp A B (cellIndex c 1) (a 1) * variableOp A B (cellIndex c 2) (a 2) := by
        rw [(hc 1 0 (a 1) b).eq]
        simp only [mul_assoc]
      _ = 0 := by rw [horth, zero_mul, zero_mul]
  · calc
      _ = variableOp A B (cellIndex c 0) (a 0) *
          (variableOp A B (cellIndex c 1) (a 1) *
            (variableOp A B (cellIndex c 2) (a 2) * variableOp A B (cellIndex c 1) b)) := by
        simp only [mul_assoc]
      _ = variableOp A B (cellIndex c 0) (a 0) *
          ((variableOp A B (cellIndex c 1) (a 1) * variableOp A B (cellIndex c 1) b) *
            variableOp A B (cellIndex c 2) (a 2)) := by
        rw [(hc 2 1 (a 2) b).eq, mul_assoc]
      _ = 0 := by rw [horth, zero_mul, mul_zero]
  · rw [mul_assoc, horth, mul_zero]

/-- Both parts of the actual Magic Square incidence check are enforced. -/
theorem constraint_reject_zero {A B : Matrix I I ℂ}
    (hA : IsObservable A) (hB : IsObservable B) (hAB : A * B = -(B * A))
    (c : Fin layout.r) (a : Fin 3 → ZMod 2) (j : Fin 3) (b : ZMod 2)
    (hr : ¬ (a 0 + a 1 + a 2 = game.b c ∧ a j = b)) :
    constraintOp A B c a * variableOp A B (cellIndex c j) b = 0 := by
  by_cases hp : a 0 + a 1 + a 2 = game.b c
  · exact constraint_disagreement hA hB hAB c a j b (fun h => hr ⟨hp, h⟩)
  · rw [constraint_wrong_parity hA hB hAB c a hp, zero_mul]

/-- The first distinguished cell retains the original binary measurement. -/
theorem variableOp_zero (A B : Matrix I I ℂ) (b : ZMod 2) :
    variableOp A B 0 b = observableToProjector A b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [variableOp, grid, observableToProjector, smul_kronecker, add_kronecker]

/-- The second distinguished cell retains the original binary measurement. -/
theorem variableOp_four (A B : Matrix I I ℂ) (b : ZMod 2) :
    variableOp A B 4 b = observableToProjector B b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [variableOp, grid, observableToProjector, smul_kronecker, add_kronecker]

theorem projector_measurement (P : ZMod 2 → Matrix I I ℂ)
    (hP : IsMeasurementSystem P) (b : ZMod 2) :
    observableToProjector (observableOfMeasurementSystem P) b = P b := by
  rw [binary_measurement_eq_projector P hP b]
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
    simp [observableToProjector, observableSign]

theorem variableOp_embeds_first (P Q : ZMod 2 → Matrix I I ℂ)
    (hP : IsMeasurementSystem P) (b : ZMod 2) :
    variableOp (observableOfMeasurementSystem P) (observableOfMeasurementSystem Q) 0 b =
      P b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [variableOp_zero, projector_measurement P hP]

theorem variableOp_embeds_second (P Q : ZMod 2 → Matrix I I ℂ)
    (hQ : IsMeasurementSystem Q) (b : ZMod 2) :
    variableOp (observableOfMeasurementSystem P) (observableOfMeasurementSystem Q) 4 b =
      Q b ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [variableOp_four, projector_measurement Q hQ]

theorem transpose_X : Pauli.Xᵀ = Pauli.X := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem transpose_Z : Pauli.Zᵀ = Pauli.Z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetric input observables give symmetric operators throughout the extension. -/
theorem grid_transpose {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (hA : Aᵀ = A) (hB : Bᵀ = B) (j : Fin 9) :
    (grid A B j)ᵀ = grid A B j := by
  fin_cases j <;> simp only [grid, ← kroneckerMap_transpose, transpose_one,
    transpose_mul, hA, hB, transpose_X, transpose_Z]
  rw [hAB, ZX_anticomm]
  ext i j
  exact (neg_mul_neg _ _).symm

theorem variableOp_transpose {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (j : Fin 9) (b : ZMod 2) : (variableOp A B j b)ᵀ = variableOp A B j b := by
  simp [variableOp, observableToProjector, transpose_smul, grid_transpose hAB hA hB]

theorem constraintOp_transpose {A B : Matrix I I ℂ}
    (hAB : A * B = -(B * A)) (hA : Aᵀ = A) (hB : Bᵀ = B)
    (c : Fin layout.r) (a : Fin 3 → ZMod 2) :
    (constraintOp A B c a)ᵀ = constraintOp A B c a := by
  have hc (s t : Fin 3) : Commute (variableOp A B (cellIndex c s) (a s))
      (variableOp A B (cellIndex c t) (a t)) :=
    commute_observableToProjector (cells_commute hAB c s t) (a s) (a t)
  simp only [constraintOp, transpose_mul, variableOp_transpose hAB hA hB]
  rw [(hc 1 0).eq, ((hc 2 0).mul_right (hc 2 1)).eq]

end MIPRE.Introspection.HonestMagicSquare

end
end

/- MIPRE.Foundations.Introspection.BlockTwirl -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Entry formulas for Pauli twirls with an ancillary space

Stated for block matrices over an arbitrary algebra `𝒜` (Phase 4 of `planning/mipco-track.md`):
the register is `Fin n → F`, the ancilla is abstract, an operator of register and ancilla is a
matrix `Matrix (Fin n → F) (Fin n → F) 𝒜`, and a register operator `A` is `smulKron 1 A`. The
matrix statements, on `(Fin n → F) × H`, are the case `𝒜 = Matrix H H ℂ`.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Weyl Classical Matrix Kronecker

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
variable {n : ℕ} {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

theorem smulKron_wZ_mul_entry (v x y : Fin n → F) (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (smulKron (1 : 𝒜) (wZ v) * M) x y = sgn (trDot v x) • M x y := by
  simp [Matrix.mul_apply, smulKron_apply, wZ_apply, ite_smul, ite_mul]

theorem mul_smulKron_wZ_entry (v x y : Fin n → F) (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (M * smulKron (1 : 𝒜) (wZ v)) x y = sgn (trDot v y) • M x y := by
  simp [Matrix.mul_apply, smulKron_apply, wZ_apply, ite_smul, mul_ite]

theorem smulKron_wZ_conjugate_entry (v x y : Fin n → F)
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (smulKron (1 : 𝒜) (wZ v) * M * smulKron (1 : 𝒜) (wZ v)) x y =
      sgn (trDot v (x + y)) • M x y := by
  rw [mul_smulKron_wZ_entry, smulKron_wZ_mul_entry, trDot_add_right, sgn_add, smul_smul,
    mul_comm]

/-- Average over the full `Z` Pauli family on the register. -/
def dephaseZ (M : Matrix (Fin n → F) (Fin n → F) 𝒜) : Matrix (Fin n → F) (Fin n → F) 𝒜 :=
  (Fintype.card (Fin n → F) : ℂ)⁻¹ •
    ∑ v : Fin n → F, smulKron (1 : 𝒜) (wZ v) * M * smulKron (1 : 𝒜) (wZ v)

/-- The full `Z` twirl removes precisely the off-diagonal blocks in the sampled register. -/
theorem dephaseZ_entry (x y : Fin n → F) (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    dephaseZ M x y = if x = y then M x y else 0 := by
  rw [dephaseZ, Matrix.smul_apply, Matrix.sum_apply]
  simp only [smulKron_wZ_conjugate_entry]
  rw [← Finset.sum_smul, smul_smul]
  by_cases hxy : x = y
  · subst y
    rw [Weyl.add_self_vec, sum_sgn_trDot_zero, if_pos rfl,
      inv_mul_cancel₀ (Weyl.card_ne_zero (F := F) (n := Fin n)), one_smul]
  · have hne : x + y ≠ 0 := fun h => hxy ((Weyl.add_eq_zero_iff_vec x y).mp h)
    rw [sum_sgn_trDot hne, mul_zero, zero_smul, if_neg hxy]

theorem smulKron_wX_mul_entry (v x y : Fin n → F) (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (smulKron (1 : 𝒜) (wX v) * M) x y = M (x + v) y := by
  have hx (z : Fin n → F) : x = z + v ↔ z = x + v := by
    constructor
    · intro h
      rw [h, Weyl.add_add_cancel_vec]
    · intro h
      rw [h, Weyl.add_add_cancel_vec]
  simp [Matrix.mul_apply, smulKron_apply, wX_apply, ite_smul, ite_mul, hx]

theorem mul_smulKron_wX_entry (v x y : Fin n → F) (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (M * smulKron (1 : 𝒜) (wX v)) x y = M x (y + v) := by
  simp [Matrix.mul_apply, smulKron_apply, wX_apply, ite_smul, mul_ite]

theorem smulKron_wX_conjugate_entry (v x y : Fin n → F)
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (smulKron (1 : 𝒜) (wX v) * M * smulKron (1 : 𝒜) (wX v)) x y = M (x + v) (y + v) := by
  rw [mul_smulKron_wX_entry, smulKron_wX_mul_entry]

/-- Average the `X` Pauli conjugations belonging to a subspace. -/
def averageX (K : Submodule F (Fin n → F)) (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    Matrix (Fin n → F) (Fin n → F) 𝒜 :=
  (Fintype.card K : ℂ)⁻¹ •
    ∑ v : K, smulKron (1 : 𝒜) (wX v.1) * M * smulKron (1 : 𝒜) (wX v.1)

/-- The diagonal ancillary block obtained by averaging the fiber through `x`. -/
def averagedBlock (K : Submodule F (Fin n → F)) (M : Matrix (Fin n → F) (Fin n → F) 𝒜)
    (x : Fin n → F) : 𝒜 :=
  (Fintype.card K : ℂ)⁻¹ • ∑ v : K, M (x + v.1) (x + v.1)

/-- First dephasing, then averaging `X(K)`, leaves only the averaged diagonal blocks. -/
theorem averageX_dephaseZ_entry (K : Submodule F (Fin n → F))
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) (x y : Fin n → F) :
    averageX K (dephaseZ M) x y = if x = y then averagedBlock K M x else 0 := by
  rw [averageX, Matrix.smul_apply, Matrix.sum_apply]
  simp only [smulKron_wX_conjugate_entry, dephaseZ_entry, add_left_inj]
  by_cases hxy : x = y
  · subst y
    simp only [↓reduceIte]
    rfl
  · simp [hxy]

/-- The averaged ancillary block is constant on each coset of the twirled subspace. -/
theorem averagedBlock_eq_of_sub_mem (K : Submodule F (Fin n → F))
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜)
    (x y : Fin n → F) (hxy : x - y ∈ K) : averagedBlock K M x = averagedBlock K M y := by
  let t : K := ⟨x - y, hxy⟩
  have hv (v : K) : y + (v + t).1 = x + v.1 := by
    change y + (v.1 + (x - y)) = x + v.1
    abel
  unfold averagedBlock
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight t)
  intro v
  simp only [Equiv.coe_addRight, hv]

theorem synOf_wZ_entry (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (a x y : Fin n → F) :
    synOf wZ L a x y = if x = y then (if L x = a then 1 else 0) else 0 := by
  rw [synOf, Matrix.sum_apply]
  simp only [proj_wZ, zProj_apply]
  by_cases hxy : x = y
  · subst y
    simp only [ite_true]
    by_cases ha : L x = a
    · rw [if_pos ha]
      rw [Finset.sum_eq_single_of_mem x (by simp [ha])]
      · simp
      · intro z hz hzx
        exact if_neg (Ne.symm hzx)
    · rw [if_neg ha]
      apply Finset.sum_eq_zero
      intro z hz
      apply if_neg
      intro hxz
      subst z
      exact ha (Finset.mem_filter.mp hz).2
  · simp [hxy]

/-- The exact block decomposition used by the hiding argument, including an arbitrary ancilla. -/
theorem linear_twirl_blocks (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    averageX L.ker (dephaseZ M) =
      ∑ a : Fin n → F, smulKron (averagedBlock L.ker M (linearPreimage L a)) (synOf wZ L a) := by
  ext x y
  rw [averageX_dephaseZ_entry, Matrix.sum_apply]
  simp only [smulKron_apply, synOf_wZ_entry]
  by_cases hxy : x = y
  · subst y
    simp only [↓reduceIte, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    have hker : x - linearPreimage L (L x) ∈ L.ker := by
      rw [LinearMap.mem_ker, map_sub, linearPreimage_image, sub_self]
    rw [averagedBlock_eq_of_sub_mem L.ker M _ _ hker]
  · simp [hxy]

end MIPRE.Introspection

end

end


