-- Prove2me | Definitions.hex_8a.hex_c0.Def_NCTBatch227
-- name    : NCTBatch227
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:53:04.323485+00:00
-- url     : https://prove2.me/theorems/8ac03374-d890-5aa8-9f5a-23dc784ee20e
-- title:
--   Self-consistency of exact Pauli observables
-- statement:
--   The exact Pauli observables on the enlarged registers agree across the two players up to the stated error. Completing the measurement on paired outcomes preserves the required estimates.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/PaddedLIDT.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.SelfCons, MIPRE.Background.QLD.Complete.

import Definitions.hex_79.hex_9a.Def_NCTBatch219
import Definitions.hex_32.hex_3c.Def_NCTBatch220
import Definitions.hex_97.hex_c7.Def_NCTBatch166
import Definitions.hex_ed.hex_fa.Def_NCTBatch049
import Definitions.hex_d5.hex_0a.Def_NCTBatch205
import Definitions.hex_78.hex_5d.Def_NCTBatch201
import Definitions.hex_ed.hex_65.Def_NCTBatch211
import Definitions.hex_62.hex_41.Def_NCTBatch031

/- MIPRE.Background.QLD.SelfCons -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The self-consistency of the exact Pauli observables (`lem:qld-pauli-selfcons`)

`MIPRE/Background/QLD/ChainAssembly.lean` takes Alice's exact Pauli measurement at an arbitrary
probe to the endpoint of the pulling chain, on the physical state. This file closes the lemma:
Bob's exact Pauli measurement reaches the same endpoint (the same chain at the mirror, carried back
by the exchange of the blocks of registers), so the two measurements agree across the physical cut
(`sum_selfConsGap_le`); and the observables, the signed sums of the measurements' elements, agree
at a factor two (`snorm_sq_wTilde_le`), the family being coarse-grained along the character first.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The two exact Pauli
observables are operators of the two players of the physical model `phys (Anc F m) F m d M Mi.K`,
the first cut's and the second cut's `wTildeAt` flattened onto the players' physical registers by
`compHom`. The matrix route moved Bob's half of the chain to the physical state through the
exchange of the parties on the vector (`swapVec`, `snorm_swapVec_aOp_sub_kron_sum`); here the
mirror's physical model is the physical model of the exchanged players, and Bob's half is carried
over by the exchange of the blocks of registers (`MirrorSimul.snorm_sub_endOpMirror`, through
`blockSwapIso`). The passage from the measurements to the observables is the state-model form of
`lem:qld-povm-to-obs` (`StateModel.snorm_sq_obs_sub_le`). The constants are the matrix ones.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]

section Generic

/-- **Regrouping a weighted sum by the fibres of a relabelling.** -/
theorem sum_fibre_smul {V : Type*} [AddCommMonoid V] [Module ℂ V] {Λ Λ' : Type*} [Fintype Λ]
    [DecidableEq Λ] [Fintype Λ'] [DecidableEq Λ'] (f : Λ → Λ') (α : Λ' → ℂ) (X : Λ → V) :
    (∑ c : Λ', α c • ∑ a ∈ univ.filter fun a => f a = c, X a)
      = ∑ a : Λ, α (f a) • X a := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset Λ) f fun a => α (f a) • X a]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

end Generic

section Physical

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {δ : ℝ}

set_option synthInstance.maxSize 1000

namespace MirrorSimul

variable (Mi : MirrorSimul M S δ)

/-- **Alice's exact Pauli observable**, the signed sum of her measurement's elements, on her
physical registers `(A'', (Ea, A'))`. -/
def aliceWTilde (W : Bas) (e : F) (v : Anc F m) :
    Matrix (PhysReg (Anc F m) F m d Mi.K) (PhysReg (Anc F m) F m d Mi.K) 𝒜 :=
  compHom (Mi.first.wTildeAt W e v)

/-- **Bob's**, on his, `(B'', (Eb, B'))`: the second cut's. -/
def bobWTilde (W : Bas) (e : F) (v : Anc F m) :
    Matrix (PhysReg (Anc F m) F m d Mi.K) (PhysReg (Anc F m) F m d Mi.K) ℬ :=
  compHom (Mi.second.wTildeAt W e v)

/-- At the mirror, Alice's exact Pauli observable is Bob's. -/
@[simp] theorem mirror_aliceWTilde : Mi.mirror.aliceWTilde = Mi.bobWTilde := rfl

/-- **Each observable is the signed sum of its measurement's elements**, flattened onto the
physical registers. -/
theorem aliceWTilde_eq_sum (W : Bas) (e : F) (v : Anc F m) :
    Mi.aliceWTilde W e v
      = ∑ a : F, sgn (Algebra.trace (ZMod 2) F (e * a)) • Mi.aliceMTilde W v a := by
  rw [aliceWTilde, SimulPair.wTildeAt, wTilde, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem bobWTilde_eq_sum (W : Bas) (e : F) (v : Anc F m) :
    Mi.bobWTilde W e v
      = ∑ a : F, sgn (Algebra.trace (ZMod 2) F (e * a)) • Mi.bobMTilde W v a :=
  Mi.mirror.aliceWTilde_eq_sum W e v

set_option maxHeartbeats 4000000 in
/-- **Display `eq:qld-pulling-cons` for Alice**, with the average over the sampled point dropped:
neither side depends on it. -/
theorem sum_snorm_sq_aliceMTilde_endOp_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d)
    (W : Bas) (v : Anc F m) :
    (∑ a : F, (phys (Anc F m) F m d M Mi.K).snorm
        ((phys (Anc F m) F m d M Mi.K).πA (Mi.aliceMTilde W v a) - Mi.endOp W v a) ^ 2)
      ≤ 9 * (10 * δ + 860 * ε + 2 * Real.sqrt (172 * ε)
        + (m : ℝ) * d / Fintype.card F) := by
  have h := Mi.sum_uniform_snorm_sq_mTildeAnc_endOp_le hfail hd W v
  rwa [← Finset.sum_mul, sum_uniform_eq_one, one_mul] at h

/-- **The same at the mirror, read on the physical state.** The mirror of a `MirrorSimul` is a
`MirrorSimul`, its physical model is the physical model of the exchanged players, and its endpoint
is this one read from the other side: the exchange of the blocks of registers carries the one to
the other (`snorm_sub_endOpMirror`). -/
theorem snorm_endOp_bobMTilde_eq (W : Bas) (v : Anc F m) (a : F) :
    (phys (Anc F m) F m d M.swap Mi.K).snorm
        ((phys (Anc F m) F m d M.swap Mi.K).πA (Mi.bobMTilde W v a) - Mi.endOpMirror W v a)
      = (phys (Anc F m) F m d M Mi.K).snorm
        (Mi.endOp W v a - (phys (Anc F m) F m d M Mi.K).πB (Mi.bobMTilde W v a)) :=
  (Mi.snorm_sub_endOpMirror W v a (Mi.bobMTilde W v a)).trans
    ((phys (Anc F m) F m d M Mi.K).snorm_sub_comm _ _)

set_option maxHeartbeats 4000000 in
/-- **Display `eq:qld-pulling-cons` for Bob.** -/
theorem sum_snorm_sq_endOp_bobMTilde_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d)
    (W : Bas) (v : Anc F m) :
    (∑ a : F, (phys (Anc F m) F m d M Mi.K).snorm
        (Mi.endOp W v a - (phys (Anc F m) F m d M Mi.K).πB (Mi.bobMTilde W v a)) ^ 2)
      ≤ 9 * (10 * δ + 860 * ε + 2 * Real.sqrt (172 * ε)
        + (m : ℝ) * d / Fintype.card F) := by
  have h := Mi.mirror.sum_snorm_sq_aliceMTilde_endOp_le (povmValue_swapped_le hfail) hd W v
  refine le_trans (le_of_eq ?_) h
  exact (Finset.sum_congr rfl fun a _ =>
    congrArg (· ^ 2) (Mi.snorm_endOp_bobMTilde_eq W v a)).symm

set_option maxHeartbeats 4000000 in
/-- **Lemma `lem:qld-pauli-selfcons` at the level of the two exact Pauli measurements**: they
agree on the physical state, at four times what each costs to reach the chain's endpoint. -/
theorem sum_selfConsGap_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d)
    (W : Bas) (v : Anc F m) :
    (∑ a : F, Mi.selfConsGap W v a)
      ≤ 4 * (9 * (10 * δ + 860 * ε + 2 * Real.sqrt (172 * ε)
        + (m : ℝ) * d / Fintype.card F)) := by
  have h := sum_xSqNorm_le_of_endOp Mi W v
    (Mi.sum_snorm_sq_aliceMTilde_endOp_le hfail hd W v)
    (Mi.sum_snorm_sq_endOp_bobMTilde_le hfail hd W v)
  have hgap : (∑ a : F, Mi.selfConsGap W v a)
      = ∑ a : F, (phys (Anc F m) F m d M Mi.K).xSqNorm (Mi.aliceMTilde W v a)
          (Mi.bobMTilde W v a) := rfl
  rw [hgap]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Lemma `lem:qld-pauli-selfcons`**: the two parties' exact Pauli *observables* agree.

The passage from the measurements to the observable is the paper's, and it is not
Lemma `lem:qld-povm-to-obs` applied to the whole outcome set --- that would cost a factor the
size of the field. The family is coarse-grained first, along the character the observable reads
(`sum_xSqNorm_fibre_le`, which is free for projective families), and only the resulting
*two*-outcome family is turned into an observable. The factor is therefore two. -/
theorem snorm_sq_wTilde_le {ε : ℝ} (hfail : 1 - S.value ≤ ε) (hd : 1 ≤ d)
    (W : Bas) (e : F) (v : Anc F m) :
    (phys (Anc F m) F m d M Mi.K).snorm
        ((phys (Anc F m) F m d M Mi.K).πA (Mi.aliceWTilde W e v)
          - (phys (Anc F m) F m d M Mi.K).πB (Mi.bobWTilde W e v)) ^ 2
      ≤ 2 * (4 * (9 * (10 * δ + 860 * ε + 2 * Real.sqrt (172 * ε)
        + (m : ℝ) * d / Fintype.card F))) := by
  classical
  have hA : (phys (Anc F m) F m d M Mi.K).πA (Mi.aliceWTilde W e v)
      = ∑ c : ZMod 2, sgn c • (phys (Anc F m) F m d M Mi.K).πA (∑ a ∈ univ.filter
          fun a : F => Algebra.trace (ZMod 2) F (e * a) = c, Mi.aliceMTilde W v a) := by
    rw [Mi.aliceWTilde_eq_sum W e v,
      ← sum_fibre_smul (fun a : F => Algebra.trace (ZMod 2) F (e * a)) sgn (Mi.aliceMTilde W v),
      map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  have hB : (phys (Anc F m) F m d M Mi.K).πB (Mi.bobWTilde W e v)
      = ∑ c : ZMod 2, sgn c • (phys (Anc F m) F m d M Mi.K).πB (∑ a ∈ univ.filter
          fun a : F => Algebra.trace (ZMod 2) F (e * a) = c, Mi.bobMTilde W v a) := by
    rw [Mi.bobWTilde_eq_sum W e v,
      ← sum_fibre_smul (fun a : F => Algebra.trace (ZMod 2) F (e * a)) sgn (Mi.bobMTilde W v),
      map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  have hcoarse := sum_xSqNorm_fibre_le (M := phys (Anc F m) F m d M Mi.K) Mi.physVec_unit
    (Mi.isPVM_aliceMTilde W v) (Mi.isPVM_bobMTilde W v)
    fun a : F => Algebra.trace (ZMod 2) F (e * a)
  simp only [BipartiteModel.xSqNorm_eq_sq, BipartiteModel.xNorm] at hcoarse
  have hgap := Mi.sum_selfConsGap_le hfail hd W v
  simp only [selfConsGap, BipartiteModel.xSqNorm_eq_sq, BipartiteModel.xNorm] at hgap
  have hfib : (∑ c : ZMod 2, (phys (Anc F m) F m d M Mi.K).snorm
        ((phys (Anc F m) F m d M Mi.K).πA (∑ a ∈ univ.filter
            fun a : F => Algebra.trace (ZMod 2) F (e * a) = c, Mi.aliceMTilde W v a)
          - (phys (Anc F m) F m d M Mi.K).πB (∑ a ∈ univ.filter
            fun a : F => Algebra.trace (ZMod 2) F (e * a) = c, Mi.bobMTilde W v a)) ^ 2)
      ≤ 4 * (9 * (10 * δ + 860 * ε + 2 * Real.sqrt (172 * ε)
        + (m : ℝ) * d / Fintype.card F)) :=
    le_trans hcoarse hgap
  rw [hA, hB]
  refine le_trans ((phys (Anc F m) F m d M Mi.K).snorm_sq_obs_sub_le sgn
    (fun c => le_of_eq (norm_sgn c)) _ _) ?_
  rw [show (Fintype.card (ZMod 2) : ℝ) = 2 from by norm_num]
  exact mul_le_mul_of_nonneg_left hfib (by norm_num)

end MirrorSimul

end Physical

end MIPRE.QLD

end
end

/- MIPRE.Background.QLD.Complete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Completing the pair measurement and its evaluated marginals (`lem:qld-global-complete`,
`lem:qld-global-sandwich`)

Stage 4 ends with the interface `SimulPair` (`lem:qld-simultaneous`): a projective measurement
with outcomes pairs `(g_X, g_Z)` of polynomials in `m` variables, whose evaluated marginals are
consistent with the opposite party's expanded point measurements. This file builds it from a
global measurement `G` with outcomes in `LowIndDegPoly F (4m) d` (the polynomials on the padded
point) and the estimates of stage 4b, abstractly: for a projective `G` of the first player and
two projective families `X x`, `Z z` of the second.

## The completion

A good outcome `g = α g_X(x) + β g_Z(z)` (`IsGood`) is relabelled by the pair `(g_X, g_Z)`, read
off its two coefficient polynomials through `LowIndDegPoly.blockPoly` (a polynomial reading only
the `x` block, as a polynomial in `m` variables); every other outcome is sent to the fixed pair
`(0, 0)`. This is a coarse-graining of `G`, so it is a complete projective measurement
(`pairMeas`, `isPVM_pairMeas`): the paper's completion by the orthogonal complement `R`, whose
weight is the weight of the non-good outcomes, bounded by `lem:qld-global-separate`.

## The marginals

From the products estimate `∑_g E_u ‖(G_g ⊗ (1 - B_u(g(u)))) Φ‖² ≤ Δ`, the triangle inequality
and Cauchy--Schwarz give `∑_g E_u ‖(G_g ⊗ B_u(g(u))) Φ‖² ≥ 1 - 2√Δ`
(`one_sub_two_sqrt_le_sum_snorm_sq`). For a good `g` and the order `X_a Z_b`, the fibre analysis
of `lem:qld-global-separate` bounds `E_u ‖(G_g ⊗ B_u(g(u))) Φ‖²` by `2/q · ⟨G_g⟩` plus the
diagonal weight `E_z ⟨G_g ⊗ Z_{g_Z(z)}(z)⟩`, and the non-good outcomes carry weight at most
`δ_G`; hence the `Z` marginal `E_z ∑_g ⟨G_g ⊗ Z_{g_Z(z)}(z)⟩ ≥ 1 - 2√Δ - 2/q - δ_G`
(`marg_Z_ge`), and the order `Z_b X_a` gives the `X` marginal. The consistency form
(`inconsistency_evalMarg_Z_le`, `_X_le`) is the same statement read through `inconsistency`.
The instance of `SimulPair` is in `PaddedLIDT.lean`.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The state is that of a
bipartite model `K` (the model in which the global measurements live), the global measurement is
a POVM `G` in the first player's algebra with `IsPVMIn G.op`, the families `X x`, `Z z` are
projective families of the second player's algebra, a Born probability is `K.bornProb`, and a
squared norm `K.snorm (K.πA (G.op g) * K.πB B) ^ 2`. The completed pair measurement is the
coarse-graining `G.map (pairOf hd)` in the same algebra, so it needs no transport to the shape of
`SimulPair`: the matrix associativity reindexing of the doubly extended registers
(`isPVM_reindex`, `isPVM_reindex_povm`, `reindex_aOp_aOp`, `POVM.aOp_aOp_reindex`) and the
matrix projective-measurement packaging (`ProjectiveMeasurement.isPVM_M`) are gone.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## The pair of a good outcome -/

section Pairs

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]

omit [Fintype F] [DecidableEq F] in
theorem isLinAB_of_isGood {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : IsGood g) :
    IsLinAB g := by
  intro e hpat
  by_contra hne
  rcases hg e hne with ⟨h1, h0, _⟩ | ⟨h0, h1, _⟩
  · exact hpat (Or.inl ⟨h1, h0⟩)
  · exact hpat (Or.inr ⟨h0, h1⟩)

omit [Fintype F] [DecidableEq F] in
theorem notMem_xSet_iff {k : Fin (4 * m)} : k ∉ xSet ↔ ∀ j, xIdx m j ≠ k := by
  rw [xSet, Finset.mem_image]
  push Not
  exact ⟨fun h j => h j (mem_univ j), fun h j _ => h j⟩

omit [Fintype F] [DecidableEq F] in
theorem notMem_zSet_iff {k : Fin (4 * m)} : k ∉ zSet ↔ ∀ j, zIdx m j ≠ k := by
  rw [zSet, Finset.mem_image]
  push Not
  exact ⟨fun h j => h j (mem_univ j), fun h j _ => h j⟩

omit [Fintype F] [DecidableEq F] in
/-- The `α` coefficient of a good outcome reads only the `x` block. -/
theorem not_depOutside_gA_of_isGood (hd : 1 ≤ d)
    {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : IsGood g) :
    ¬ (gA hd g).DepOutside xSet := by
  rintro ⟨e, he, k, hk, hek⟩
  rw [gA, LowIndDegPoly.coef] at he
  split_ifs at he with hcond
  · rcases hg _ he with ⟨_, _, hrest⟩ | ⟨h0, _, _⟩
    · by_cases hka : k = aIdx m
      · exact hek (by rw [hka]; exact hcond.1 _ (mem_abSet.mpr (Or.inl rfl)))
      · by_cases hkb : k = bIdx m
        · exact hek (by rw [hkb]; exact hcond.1 _ (mem_abSet.mpr (Or.inr rfl)))
        · have := hrest k hk hka
          rw [patch, if_neg (fun h => (mem_abSet.mp h).elim hka hkb)] at this
          exact hek this
    · rw [patch_abSet_aIdx, patAB_aIdx] at h0
      exact absurd h0 (by simp [oneD])
  · exact he rfl

omit [Fintype F] [DecidableEq F] in
/-- The `β` coefficient of a good outcome reads only the `z` block. -/
theorem not_depOutside_gB_of_isGood (hd : 1 ≤ d)
    {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : IsGood g) :
    ¬ (gB hd g).DepOutside zSet := by
  rintro ⟨e, he, k, hk, hek⟩
  rw [gB, LowIndDegPoly.coef] at he
  split_ifs at he with hcond
  · rcases hg _ he with ⟨_, h1, _⟩ | ⟨_, _, hrest⟩
    · rw [patch_abSet_bIdx, patAB_bIdx] at h1
      exact absurd h1 (by simp [oneD])
    · by_cases hka : k = aIdx m
      · exact hek (by rw [hka]; exact hcond.1 _ (mem_abSet.mpr (Or.inl rfl)))
      · by_cases hkb : k = bIdx m
        · exact hek (by rw [hkb]; exact hcond.1 _ (mem_abSet.mpr (Or.inr rfl)))
        · have := hrest k hk hkb
          rw [patch, if_neg (fun h => (mem_abSet.mp h).elim hka hkb)] at this
          exact hek this
  · exact he rfl

/-- The `X` polynomial of an outcome: its `α` coefficient read on the `x` block. -/
def gX (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) :
    LowIndDegPoly (F := F) (m := m) (d := d) :=
  (gA hd g).blockPoly (xIdx m)

/-- The `Z` polynomial of an outcome: its `β` coefficient read on the `z` block. -/
def gZ (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) :
    LowIndDegPoly (F := F) (m := m) (d := d) :=
  (gB hd g).blockPoly (zIdx m)

omit [Fintype F] [DecidableEq F] in
theorem eval_gX (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : IsGood g)
    (u : Point F (4 * m)) : (gX hd g).eval (xBlk u) = (gA hd g).eval u := by
  refine LowIndDegPoly.eval_blockPoly xIdx_injective (fun e he k hk => ?_) u
  by_contra hne
  exact not_depOutside_gA_of_isGood hd hg ⟨e, he, k, notMem_xSet_iff.mpr hk, hne⟩

omit [Fintype F] [DecidableEq F] in
theorem eval_gZ (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)} (hg : IsGood g)
    (u : Point F (4 * m)) : (gZ hd g).eval (zBlk u) = (gB hd g).eval u := by
  refine LowIndDegPoly.eval_blockPoly zIdx_injective (fun e he k hk => ?_) u
  by_contra hne
  exact not_depOutside_gB_of_isGood hd hg ⟨e, he, k, notMem_zSet_iff.mpr hk, hne⟩

/-- **The relabelling**: a good outcome becomes its pair `(g_X, g_Z)`, every other outcome the
fixed pair `(0, 0)`. -/
def pairOf (hd : 1 ≤ d) (g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)) : PolyPair F m d :=
  if IsGood g then (gX hd g, gZ hd g) else (0, 0)

omit [Fintype F] in
theorem pairOf_of_isGood (hd : 1 ≤ d) {g : LowIndDegPoly (F := F) (m := 4 * m) (d := d)}
    (hg : IsGood g) : pairOf hd g = (gX hd g, gZ hd g) := if_pos hg

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- **The completed pair measurement**: the global measurement coarse-grained by the relabelling.
The non-good outcomes are absorbed into the pair `(0, 0)`: the paper's complement `R`, added to a
fixed legal outcome. -/
def pairMeas (hd : 1 ≤ d) (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) R) :
    POVMIn (PolyPair F m d) R :=
  G.map (pairOf hd)

theorem pairMeas_mats (hd : 1 ≤ d) (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) R)
    (p : PolyPair F m d) :
    (pairMeas hd G).op p = ∑ g ∈ univ.filter fun g => pairOf hd g = p, G.op g :=
  POVMIn.map_op _ _ _

/-- **The completed pair measurement is projective.** -/
theorem isPVM_pairMeas (hd : 1 ≤ d)
    {G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) R} (hG : IsPVMIn G.op) :
    IsPVMIn (pairMeas hd G).op :=
  POVMIn.isPVMIn_map hG _

/-- The evaluated marginal of the completed measurement is the global measurement coarse-grained
by the evaluated component of the pair. -/
theorem evalMarg_pairMeas (hd : 1 ≤ d)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) R) (W : Bas) (u : Point F m) :
    evalMarg (pairMeas hd G) W u = G.map fun g => (PolyPair.proj W (pairOf hd g)).eval u := by
  rw [evalMarg, pairMeas, POVMIn.map_map]

end Pairs

/-! ## The inconsistency of a coarse-grained global measurement -/

section Coarse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
  {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ]

omit [Field F] in
/-- **The inconsistency of a coarse-graining of a global measurement**, against a family of
POVMs indexed by the same questions: one minus the average agreement, outcome by outcome of the
original measurement. `inconsistency_evalPOVM_eq` is the case of evaluation at the point. -/
theorem inconsistency_map_eq {Q : Type*} [Fintype Q] (μ : Q → ℝ) (hμ : ∑ q, μ q = 1)
    {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := n) (d := d)) 𝒜)
    (f : Q → LowIndDegPoly (F := F) (m := n) (d := d) → F) (P : Q → POVMIn F ℬ) :
    K.inconsistency μ (fun q => G.map (f q)) P
      = 1 - ∑ q, μ q * ∑ g, K.bornProb (G.op g) ((P q).op (f q g)) := by
  have hfib : ∀ q, (∑ a : F, ∑ b : F, if a = b then 0 else
      K.bornProb ((G.map (f q)).op a) ((P q).op b))
      = ∑ g, ∑ b : F, if f q g = b then 0 else K.bornProb (G.op g) ((P q).op b) := by
    intro q
    have h1 : ∀ a b : F, (if a = b then (0 : ℝ) else
        K.bornProb ((G.map (f q)).op a) ((P q).op b))
        = ∑ g ∈ univ.filter fun g : LowIndDegPoly (F := F) (m := n) (d := d) => f q g = a,
            if a = b then 0 else K.bornProb (G.op g) ((P q).op b) := by
      intro a b
      rw [POVMIn.map_op, K.bornProb_sum_left]
      split_ifs
      · simp
      · rfl
    simp_rw [h1]
    rw [← Finset.sum_fiberwise univ fun g : LowIndDegPoly (F := F) (m := n) (d := d) => f q g]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [(mem_filter.mp hg).2]
  have hsum : ∀ q, (∑ g, ∑ b : F, if f q g = b then 0 else
      K.bornProb (G.op g) ((P q).op b))
      = 1 - ∑ g, K.bornProb (G.op g) ((P q).op (f q g)) := by
    intro q
    simp_rw [sum_ite_eq_zero_sub, ← K.bornProb_sum_right, (P q).sum_op]
    rw [Finset.sum_sub_distrib, ← K.bornProb_sum_left, G.sum_op, K.bornProb_one_one hK]
  unfold BipartiteModel.inconsistency
  simp only [hfib, hsum, mul_sub, mul_one, Finset.sum_sub_distrib, hμ]

end Coarse

/-! ## The block marginals of the uniform padded point -/

section BlockMarg

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ} [NeZero m]

/-- The `z` block of a uniform padded point is uniform. -/
theorem sum_uniform_zBlk (f : Point F m → ℝ) :
    ∑ u, uniform (Point F (4 * m)) u * f (zBlk u) = ∑ z, uniform (Point F m) z * f z := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniform, ← Finset.mul_sum]
  rw [sum_point_pad_z, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [show 4 * m = 2 * m + m + m by ring, pow_add, pow_add]
  field_simp

/-- The `x` block of a uniform padded point is uniform. -/
theorem sum_uniform_xBlk (f : Point F m → ℝ) :
    ∑ u, uniform (Point F (4 * m)) u * f (xBlk u) = ∑ x, uniform (Point F m) x * f x := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [uniform, ← Finset.mul_sum]
  rw [sum_point_pad_x, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [show 4 * m = 2 * m + m + m by ring, pow_add, pow_add]
  field_simp

end BlockMarg

/-! ## The evaluated marginals -/

section Marginals

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ} [NeZero m]
  {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

omit [Field F] [Fintype F] [DecidableEq F] [NeZero m] in
/-- `a ≤ c + b` for nonnegative reals gives `a² - 2ab ≤ c²`. -/
theorem sq_sub_two_mul_le_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ≤ c + b) :
    a ^ 2 - 2 * (a * b) ≤ c ^ 2 := by
  by_cases hab : a ≤ b
  · nlinarith [mul_nonneg ha hb, sq_nonneg c, mul_le_mul_of_nonneg_left hab ha]
  · push Not at hab
    have h1 : a - b ≤ c := by linarith
    have h2 : 0 ≤ a - b := by linarith
    nlinarith [mul_le_mul h1 h1 h2 hc, sq_nonneg b]

omit [DecidableEq F] [NeZero m] [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] in
/-- **The products estimate bounds the weight through `B` from below**: from
`∑_g E_u ‖(G_g ⊗ (1 - B_u(g(u)))) Φ‖² ≤ Δ`, the triangle inequality and Cauchy--Schwarz give
`∑_g E_u ‖(G_g ⊗ B_u(g(u))) Φ‖² ≥ 1 - 2√Δ`. -/
theorem one_sub_two_sqrt_le_sum_snorm_sq {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (B : Point F (4 * m) → F → ℬ) {Δ : ℝ}
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) ^ 2 ≤ Δ) :
    1 - 2 * Real.sqrt Δ ≤ ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2 := by
  have hterm : ∀ (u : Point F (4 * m)) g,
      K.snorm (K.πA (G.op g) * K.πB 1) ^ 2
        - 2 * (K.snorm (K.πA (G.op g) * K.πB 1)
          * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))))
      ≤ K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2 := by
    intro u g
    refine sq_sub_two_mul_le_sq (K.snorm_nonneg _) (K.snorm_nonneg _) (K.snorm_nonneg _) ?_
    have h := K.snorm_add_le (K.πA (G.op g) * K.πB (B u (g.eval u)))
      (K.πA (G.op g) * K.πB (1 - B u (g.eval u)))
    rwa [← mul_add, ← map_add,
      show B u (g.eval u) + (1 - B u (g.eval u)) = (1 : ℬ) by abel] at h
  have hone : ∀ g, K.snorm (K.πA (G.op g) * K.πB 1) ^ 2 = K.bornProb (G.op g) 1 := fun g => by
    rw [K.snorm_sq_πA_mul_πB (hG.isStarProjection g), star_one, one_mul]
  have hsum1 : ∑ u, uniform (Point F (4 * m)) u
      * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1) ^ 2 = 1 := by
    simp_rw [hone, sum_bornProb_M_one hK G, mul_one]
    exact sum_uniform_eq_one _
  have hCS : ∑ u, uniform (Point F (4 * m)) u
      * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1)
        * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u)))
      ≤ Real.sqrt Δ := by
    have h := sum_weighted_mul_le_sqrt
      (fun p : Point F (4 * m) × LowIndDegPoly (F := F) (m := 4 * m) (d := d) =>
        uniform (Point F (4 * m)) p.1)
      (fun p => K.snorm (K.πA (G.op p.2) * K.πB 1))
      (fun p => K.snorm (K.πA (G.op p.2) * K.πB (1 - B p.1 (p.2.eval p.1))))
      (fun p => uniform_nonneg _ _)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
    simp only [← Finset.mul_sum] at h
    rw [hsum1, Real.sqrt_one, one_mul] at h
    exact h.trans (Real.sqrt_le_sqrt hprod)
  have hu : ∀ u : Point F (4 * m),
      (∑ g, K.snorm (K.πA (G.op g) * K.πB 1) ^ 2)
        - 2 * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1)
          * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u)))
      ≤ ∑ g, K.snorm (K.πA (G.op g) * K.πB (B u (g.eval u))) ^ 2 := by
    intro u
    have := Finset.sum_le_sum fun g (_ : g ∈ univ) => hterm u g
    rwa [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
  have hfinal := Finset.sum_le_sum fun u (_ : u ∈ univ) =>
    mul_le_mul_of_nonneg_left (hu u) (uniform_nonneg (Point F (4 * m)) u)
  have hsplit : ∑ u, uniform (Point F (4 * m)) u
      * ((∑ g, K.snorm (K.πA (G.op g) * K.πB 1) ^ 2)
        - 2 * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1)
          * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))))
      = (∑ u, uniform (Point F (4 * m)) u
          * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1) ^ 2)
        - 2 * ∑ u, uniform (Point F (4 * m)) u
          * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1)
            * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u))) := by
    rw [Finset.mul_sum univ (fun u => uniform (Point F (4 * m)) u
      * ∑ g, K.snorm (K.πA (G.op g) * K.πB 1)
        * K.snorm (K.πA (G.op g) * K.πB (1 - B u (g.eval u)))) 2,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  rw [hsplit, hsum1] at hfinal
  linarith

variable {X Z : Point F m → F → ℬ}

/-- **The `Z` marginal of the completed measurement tracks the second player's `Z` point
measurement**: from the products estimate for the order `X_a Z_b` and the weight `δ_G` of the
non-good outcomes, `E_z ∑_g ⟨G_g ⊗ Z_{g_Z(z)}(z)⟩ ≥ 1 - 2√Δ - 2/q - δ_G`, where `g_Z` is the
second component of the relabelled outcome. -/
theorem marg_Z_ge (hd : 1 ≤ d) {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) {Δ δG : ℝ}
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 ≤ Δ)
    (hbad : ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 ≤ δG) :
    1 - 2 * Real.sqrt Δ - 2 / Fintype.card F - δG
      ≤ ∑ z, uniform (Point F m) z
          * ∑ g, K.bornProb (G.op g) (Z z ((PolyPair.proj .Z (pairOf hd g)).eval z)) := by
  have hW0 : ∀ g, 0 ≤ K.bornProb (G.op g) 1 := fun g =>
    K.bornProb_nonneg (hG.nonneg g) zero_le_one
  have hq0 : (0 : ℝ) ≤ 2 / Fintype.card F := by positivity
  have h1 := one_sub_two_sqrt_le_sum_snorm_sq hK G hG (ordComb ordXZ X Z) hprod
  have hswap : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
      = ∑ g, ∑ u, uniform (Point F (4 * m)) u * K.snorm
        (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hg : ∀ g, ∑ u, uniform (Point F (4 * m)) u * K.snorm
      (K.πA (G.op g) * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb (G.op g) 1
        + ∑ z, uniform (Point F m) z
          * K.bornProb (G.op g) (Z z ((PolyPair.proj .Z (pairOf hd g)).eval z))
        + (if IsGood g then (0 : ℝ) else K.bornProb (G.op g) 1) := by
    intro g
    have hM0 : 0 ≤ ∑ z, uniform (Point F m) z
        * K.bornProb (G.op g) (Z z ((PolyPair.proj .Z (pairOf hd g)).eval z)) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (uniform_nonneg _ _)
        (K.bornProb_nonneg (hG.nonneg g) ((hZ z).nonneg _))
    by_cases hgood : IsGood g
    · rw [if_pos hgood, add_zero]
      have h := sum_uniform_snorm_sq_ordComb_XZ_le_of_isLinAB hd K (hG.isStarProjection g) hX hZ
        (isLinAB_of_isGood hgood)
      have hre : ∀ u₀ : Point F (4 * m), K.bornProb (G.op g) (Z (zBlk u₀) ((gB hd g).eval u₀))
          = K.bornProb (G.op g)
            (Z (zBlk u₀) ((PolyPair.proj .Z (pairOf hd g)).eval (zBlk u₀))) := fun u₀ => by
        rw [pairOf_of_isGood hd hgood, PolyPair.proj_Z, eval_gZ hd hgood]
      simp_rw [hre] at h
      rw [sum_uniform_zBlk (fun z => K.bornProb (G.op g)
        (Z z ((PolyPair.proj .Z (pairOf hd g)).eval z)))] at h
      exact h
    · rw [if_neg hgood]
      have hle : ∀ u : Point F (4 * m), K.snorm (K.πA (G.op g)
          * K.πB (ordComb ordXZ X Z u (g.eval u))) ^ 2 ≤ K.bornProb (G.op g) 1 := fun u =>
        snorm_sq_ordComb_ordXZ_le K (hG.isStarProjection g) (hX _) (hZ _) _ _ _
      calc _ ≤ ∑ u, uniform (Point F (4 * m)) u * K.bornProb (G.op g) 1 :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hle u) (uniform_nonneg _ _)
        _ = K.bornProb (G.op g) 1 := by rw [← Finset.sum_mul, sum_uniform_eq_one, one_mul]
        _ ≤ _ := by nlinarith [mul_nonneg hq0 (hW0 g)]
  have hsumg := Finset.sum_le_sum fun g (_ : g ∈ univ) => hg g
  have hA : ∑ g, 2 / Fintype.card F * K.bornProb (G.op g) 1 = 2 / Fintype.card F := by
    rw [← Finset.mul_sum, sum_bornProb_M_one hK G, mul_one]
  have hB : ∑ g, ∑ z, uniform (Point F m) z
      * K.bornProb (G.op g) (Z z ((PolyPair.proj .Z (pairOf hd g)).eval z))
      = ∑ z, uniform (Point F m) z
        * ∑ g, K.bornProb (G.op g) (Z z ((PolyPair.proj .Z (pairOf hd g)).eval z)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
  have hC : ∑ g, (if IsGood g then (0 : ℝ) else K.bornProb (G.op g) 1)
      = ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 := by
    rw [Finset.sum_filter]
    simp only [ite_not]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC] at hsumg
  linarith

/-- **The `X` marginal**, from the order `Z_b X_a`: the mirror image. -/
theorem marg_X_ge (hd : 1 ≤ d) {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) {Δ δG : ℝ}
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordZX X Z u (g.eval u))) ^ 2 ≤ Δ)
    (hbad : ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 ≤ δG) :
    1 - 2 * Real.sqrt Δ - 2 / Fintype.card F - δG
      ≤ ∑ x, uniform (Point F m) x
          * ∑ g, K.bornProb (G.op g) (X x ((PolyPair.proj .X (pairOf hd g)).eval x)) := by
  have hW0 : ∀ g, 0 ≤ K.bornProb (G.op g) 1 := fun g =>
    K.bornProb_nonneg (hG.nonneg g) zero_le_one
  have hq0 : (0 : ℝ) ≤ 2 / Fintype.card F := by positivity
  have h1 := one_sub_two_sqrt_le_sum_snorm_sq hK G hG (ordComb ordZX X Z) hprod
  have hswap : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (ordComb ordZX X Z u (g.eval u))) ^ 2
      = ∑ g, ∑ u, uniform (Point F (4 * m)) u * K.snorm
        (K.πA (G.op g) * K.πB (ordComb ordZX X Z u (g.eval u))) ^ 2 := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hg : ∀ g, ∑ u, uniform (Point F (4 * m)) u * K.snorm
      (K.πA (G.op g) * K.πB (ordComb ordZX X Z u (g.eval u))) ^ 2
      ≤ 2 / Fintype.card F * K.bornProb (G.op g) 1
        + ∑ x, uniform (Point F m) x
          * K.bornProb (G.op g) (X x ((PolyPair.proj .X (pairOf hd g)).eval x))
        + (if IsGood g then (0 : ℝ) else K.bornProb (G.op g) 1) := by
    intro g
    have hM0 : 0 ≤ ∑ x, uniform (Point F m) x
        * K.bornProb (G.op g) (X x ((PolyPair.proj .X (pairOf hd g)).eval x)) :=
      Finset.sum_nonneg fun x _ => mul_nonneg (uniform_nonneg _ _)
        (K.bornProb_nonneg (hG.nonneg g) ((hX x).nonneg _))
    by_cases hgood : IsGood g
    · rw [if_pos hgood, add_zero]
      have h := sum_uniform_snorm_sq_ordComb_ZX_le_of_isLinAB hd K (hG.isStarProjection g) hX hZ
        (isLinAB_of_isGood hgood)
      have hre : ∀ u₀ : Point F (4 * m), K.bornProb (G.op g) (X (xBlk u₀) ((gA hd g).eval u₀))
          = K.bornProb (G.op g)
            (X (xBlk u₀) ((PolyPair.proj .X (pairOf hd g)).eval (xBlk u₀))) := fun u₀ => by
        rw [pairOf_of_isGood hd hgood, PolyPair.proj_X, eval_gX hd hgood]
      simp_rw [hre] at h
      rw [sum_uniform_xBlk (fun x => K.bornProb (G.op g)
        (X x ((PolyPair.proj .X (pairOf hd g)).eval x)))] at h
      exact h
    · rw [if_neg hgood]
      have hle : ∀ u : Point F (4 * m), K.snorm (K.πA (G.op g)
          * K.πB (ordComb ordZX X Z u (g.eval u))) ^ 2 ≤ K.bornProb (G.op g) 1 := fun u => by
        rw [ordComb, ptComb_ordZX_eq]
        exact snorm_sq_ordComb_ordXZ_le K (hG.isStarProjection g) (hZ _) (hX _) _ _ _
      calc _ ≤ ∑ u, uniform (Point F (4 * m)) u * K.bornProb (G.op g) 1 :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hle u) (uniform_nonneg _ _)
        _ = K.bornProb (G.op g) 1 := by rw [← Finset.sum_mul, sum_uniform_eq_one, one_mul]
        _ ≤ _ := by nlinarith [mul_nonneg hq0 (hW0 g)]
  have hsumg := Finset.sum_le_sum fun g (_ : g ∈ univ) => hg g
  have hA : ∑ g, 2 / Fintype.card F * K.bornProb (G.op g) 1 = 2 / Fintype.card F := by
    rw [← Finset.mul_sum, sum_bornProb_M_one hK G, mul_one]
  have hB : ∑ g, ∑ x, uniform (Point F m) x
      * K.bornProb (G.op g) (X x ((PolyPair.proj .X (pairOf hd g)).eval x))
      = ∑ x, uniform (Point F m) x
        * ∑ g, K.bornProb (G.op g) (X x ((PolyPair.proj .X (pairOf hd g)).eval x)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  have hC : ∑ g, (if IsGood g then (0 : ℝ) else K.bornProb (G.op g) 1)
      = ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 := by
    rw [Finset.sum_filter]
    simp only [ite_not]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC] at hsumg
  linarith

/-- **`lem:qld-global-sandwich`, the `Z` marginal in consistency form**: the evaluated `Z`
marginal of the completed measurement against a family `N` whose elements are the `Z z a`. -/
theorem inconsistency_evalMarg_Z_le (hd : 1 ≤ d) {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) (N : Point F m → POVMIn F ℬ)
    (hN : ∀ z a, (N z).op a = Z z a) {Δ δG : ℝ}
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordXZ X Z u (g.eval u))) ^ 2 ≤ Δ)
    (hbad : ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 ≤ δG) :
    K.inconsistency (uniform (Point F m)) (fun z => evalMarg (pairMeas hd G) .Z z) N
      ≤ 2 * Real.sqrt Δ + 2 / Fintype.card F + δG := by
  have h := marg_Z_ge hd hK G hG hX hZ hprod hbad
  simp_rw [evalMarg_pairMeas]
  rw [inconsistency_map_eq _ (sum_uniform_eq_one _) hK G
    (fun z g => (PolyPair.proj .Z (pairOf hd g)).eval z) N]
  simp_rw [hN]
  linarith

/-- **`lem:qld-global-sandwich`, the `X` marginal in consistency form.** -/
theorem inconsistency_evalMarg_X_le (hd : 1 ≤ d) {K : BipartiteModel 𝒞 𝒜 ℬ} (hK : ‖K.ψ‖ = 1)
    (G : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜) (hG : IsPVMIn G.op)
    (hX : ∀ x, IsPVMIn (X x)) (hZ : ∀ z, IsPVMIn (Z z)) (N : Point F m → POVMIn F ℬ)
    (hN : ∀ x a, (N x).op a = X x a) {Δ δG : ℝ}
    (hprod : ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm
      (K.πA (G.op g) * K.πB (1 - ordComb ordZX X Z u (g.eval u))) ^ 2 ≤ Δ)
    (hbad : ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (G.op g) 1 ≤ δG) :
    K.inconsistency (uniform (Point F m)) (fun x => evalMarg (pairMeas hd G) .X x) N
      ≤ 2 * Real.sqrt Δ + 2 / Fintype.card F + δG := by
  have h := marg_X_ge hd hK G hG hX hZ hprod hbad
  simp_rw [evalMarg_pairMeas]
  rw [inconsistency_map_eq _ (sum_uniform_eq_one _) hK G
    (fun x g => (PolyPair.proj .X (pairOf hd g)).eval x) N]
  simp_rw [hN]
  linarith

end Marginals

end MIPRE.QLD

end

end

/- MIPRE.Background.QLD.PaddedLIDT -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# The global polynomial measurements: applying the seeded soundness theorem

`lem:qld-global-pvm`. By `lem:qld-global-success` (`padStrat_value`), the padded strategy
`(padStrat hm hm4 S.projA, padStrat hm hm4 S.projB)` wins the seeded low individual degree test at
`(q, 4m, d, 1)` in the expanded model `M.reg (Anc F m)` with probability at least `1 - δ_GS`, where
`δ_GS = 5 m² δ_P(ε, md/q + 1/q) + 4 δ_Q(ε) + (md + 1)/q`. This file feeds it to the seeded
soundness theorem and reads the conclusion back in the form stages 4b and 4c consume.

## The dilation, and where the soundness theorem is applied

The padded strategy is a pair of families of POVMs (its point answers are sandwich combinations,
its line answers averages of pasted measurements), and the soundness theorem is about projective
strategies. So each player's family is Halmos-dilated (`exists_pvm_dilation_ge`) on the padding
register `PadAnc F m d K`, both at one common size `K` (`exists_padDilation`): the dilated families
are a projective strategy `D` of the padded model `padModel (Anc F m) F m d M K`, the register
model extended by each player's padding register in the product vector `|t₀⟩ ⊗ |t₀⟩`
(`MIPRE/Background/QLD/PhysModel.lean`), whose reference entries are the padded strategy's. A Born
probability of the padded model is the Born probability of the reference entries
(`BipartiteModel.bornProb_expand_basisVec`), so `D` has the padded strategy's value
(`BipartiteModel.povmValue_expand_basisVec`).

The soundness theorem enters as a hypothesis `hL` on the model: the seeded test is sound
(`LIDT.Simul.SoundIn`) in every extension `M.expand e` of `M` by a unit vector. The padded model is
such an extension up to associativity, so the test is sound in it (`soundIn_padModel`), and it is
applied to `D` at one codeword (`r = 1`). Its conclusion is read back along
`Fin 1 → F ≃ F` (`BipartiteModel.inconsistency_map_equiv`), and the dilated point measurements are
replaced by the padded point measurements extended by the identity on the padding register (their
pushforward along the inert embedding of the register model): both have the padded point
measurement as reference entry, so every inconsistency on the padded model is the same
(`BipartiteModel.inconsistency_expand_basisVec_congr`). The final form, `exists_globalPair`,
mentions no dilation.

## The interface `GlobalPair`

A `GlobalPair M S K ι δ` is the output of the lemma in any model `K` into which the register model
embeds along `ι` (`BipartiteModel.Embedding`): two projective low-degree measurements `GA`, `GB`
in `K`'s algebras, consistent with the opposite party's padded point measurements carried along
`ι`, and with each other. Stages 4b and 4c are theorems about a `GlobalPair`, and every expectation
of an operator carried along `ι` is its expectation in the register model, so the conclusions of
stages 2 and 3 transfer. `exists_globalPair` gives one at `K = padModel …`, `ι` the inert embedding,
for every padding size beyond a threshold, so that the two runs of stage 4 (at `S` and at the
strategy with the players exchanged) can share one padding size. `GlobalPair.toSimulPair` builds
the interface `SimulPair` in the same model, with no reindexing.

## The error

`δ_ld = deltaLD q m d ε = deltaSim q (4m) d 1 (deltaGS q m d ε)`: the seeded soundness theorem's
error at `(q, 4m, d, 1)`, one codeword, for a strategy of value `1 - δ_GS`. It is of the
blueprint's displayed form `A (md)^A ((δ_GS)^b + q^{-b} + 2^{-bmd})`, since
`(4md)^A = 4^A (md)^A` and `2^{-4bmd} ≤ 2^{-bmd}`.

The recovered polynomials live on `F^{4m}`, while the point measurements read only the `2m + 2`
coordinates `xBlk`, `zBlk`, `alph`, `bet`. The Schwartz--Zippel argument that the polynomials
mostly do not read the remaining dummy coordinates is `MIPRE/Background/QLD/Dummy.lean`;
`GlobalPair.sum_bad_mass_A_le` is `lem:qld-global-dummy` for the measurements produced here.

## Stated in a bipartite model

Stated in a bipartite model (Phase 5 of `planning/mipco-track.md`). The matrix proof applied the
vendored seeded soundness theorem through `LIDT/Adapter/Registers.lean`, which Naimark-dilated the
padded POVM strategy on an answer ancilla, packaged it on `Fin (card)` and read the conclusion back
on the twice-padded state vector `padState ψ` along `Matrix.reindex`. Here the soundness theorem is
the hypothesis `hL`, the dilation is the Halmos dilation in the players' algebras, the twice-padded
state is the padded model `padModel` (with no `F × F` register: stage 3's joint measurement is
internal to the padded strategy), its compressions are the two-sided compression at
`|t₀⟩ ⊗ |t₀⟩`, the doubly extended operators of the matrix statements are operators carried along
an embedding (`liftOp`, `liftPt`), the swapped padded state is the model `K.swap`, and
`GlobalPair` is generic in its model, so that `toSimulPair` needs no register transport.
-/

noncomputable section

namespace MIPRE.QLD

open Finset Matrix MIPRE MIPRE.LIDT
open scoped Kronecker ComplexOrder

/-! ## The error -/

/-- **`δ_ld`**: the seeded soundness theorem's error at `(q, 4m, d, 1)`, at one codeword, for a
strategy of value `1 - δ_GS`. -/
def deltaLD (q m d : ℕ) (ε : ℝ) : ℝ := LIDT.Simul.deltaSim q (4 * m) d 1 (deltaGS q m d ε)

/-! ## The expanded point measurements, carried to another model -/

section Lift

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {R R' : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] [PartialOrder R]
  [StarOrderedRing R] [StarProper R] [Ring R'] [StarRing R'] [Algebra ℂ R']

/-- A party's expanded point measurement, carried to another algebra along a `⋆`-homomorphism
(the first or the second player's map of an embedding): the matrix proof's double extension by the
identity. -/
def liftOp (f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R')
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) (a : F) : R' :=
  f (hatMats P W u a)

theorem isPVM_liftOp {f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R'} (hf : f 1 = 1)
    {P : Question F m → POVMIn (Answer F m d) R} (hP : ∀ q, IsPVMIn (P q).op) (W : Bas)
    (u : Point F m) : IsPVMIn (liftOp f P W u) :=
  (isPVM_hatMats hP W u).pushforward hf

/-- The sandwich combination of the carried measurements is the carried padded point
measurement. -/
theorem sandComb_liftOp (f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R')
    (P : Question F m → POVMIn (Answer F m d) R) (u : Point F (4 * m)) (c : F) :
    sandComb (liftOp f P .X) (liftOp f P .Z) u c
      = f (ptComb (sand (hatMats P .X (xBlk u)) (hatMats P .Z (zBlk u))) (alph u) (bet u) c) := by
  simp only [sandComb, ptComb, sand, liftOp, map_sum, map_mul]

theorem comm_liftOp (f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R')
    (P : Question F m → POVMIn (Answer F m d) R) (x z : Point F m) (p : F × F) :
    comm (liftOp f P .X x) (liftOp f P .Z z) p = f (hatComm P x z p.1 p.2) := by
  simp only [comm, liftOp, hatComm, map_sub, map_mul]

variable [PartialOrder R'] [StarOrderedRing R']

/-- The padded point measurement, carried to another algebra along a unital `⋆`-homomorphism: the
expanded sandwich combination, carried. -/
theorem padPt_aOp_mats (f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R') (hf : f 1 = 1)
    {S : Question F m → POVMIn (Answer F m d) R} (hS : ∀ q, IsPVMIn (S q).op)
    (u : Point F (4 * m)) (a : F) :
    ((padPt hS u).pushforward f hf).op a
      = f (ptComb (sand (hatMats S .X (xBlk u)) (hatMats S .Z (zBlk u))) (alph u) (bet u) a) := by
  rw [POVMIn.pushforward_op, padPt_mats]

/-- The opposite party's expanded point measurement, carried to another algebra along a unital
`⋆`-homomorphism. -/
def liftPt (f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R') (hf : f 1 = 1)
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) : POVMIn F R' :=
  (hatPtPOVM P W u).pushforward f hf

theorem liftPt_mats (f : Matrix (Anc F m) (Anc F m) R →⋆ₙₐ[ℂ] R') (hf : f 1 = 1)
    (P : Question F m → POVMIn (Answer F m d) R) (W : Bas) (u : Point F m) (a : F) :
    (liftPt f hf P W u).op a = liftOp f P W u a := rfl

end Lift

/-! ## The commutator weights of the two strategies, carried to another model -/

section Comm

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
variable {M : BipartiteModel 𝒞 𝒜 ℬ} {PA : Question F m → POVMIn (Answer F m d) 𝒜}
  {PB : Question F m → POVMIn (Answer F m d) ℬ} {ε : ℝ} {K : BipartiteModel 𝒞' 𝒜' ℬ'}

omit [StarModule ℂ 𝒜] [StarProper 𝒜] in
/-- Bob's commutator weight, from `lem:qld-combined-points`, carried along an embedding of the
register model. -/
theorem sum_comm_liftOp_B_le (hM : ‖M.ψ‖ = 1) (hPB : ∀ q, IsPVMIn (PB q).op)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (ι : (M.reg (Anc F m)).Embedding K) :
    ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z) * ∑ p : F × F,
        K.swap.stateSqNorm (comm (liftOp ι.ΦB PB .X x) (liftOp ι.ΦB PB .Z z) p)
      ≤ 57676416 * ε := by
  have h := sum_content_hatComm_le_B (PA := PA) hM hPB hfail
  rw [sum_content_blocks (fun x z => ∑ p : F × F,
    (M.reg (Anc F m)).swap.stateSqNorm (hatComm PB x z p.1 p.2))] at h
  simpa only [comm_liftOp, ι.swap_stateSqNorm] using h

omit [StarModule ℂ ℬ] [StarProper ℬ] in
/-- Alice's commutator weight, carried along an embedding of the register model. -/
theorem sum_comm_liftOp_A_le (hM : ‖M.ψ‖ = 1) (hPA : ∀ q, IsPVMIn (PA q).op)
    (hfail : 1 - M.povmValue (qldGame hm) PA PB ≤ ε) (ι : (M.reg (Anc F m)).Embedding K) :
    ∑ x, ∑ z, (uniform (Point F m) x * uniform (Point F m) z) * ∑ p : F × F,
        K.stateSqNorm (comm (liftOp ι.ΦA PA .X x) (liftOp ι.ΦA PA .Z z) p)
      ≤ 57676416 * ε := by
  have h := sum_content_hatComm_le (PB := PB) hM hPA hfail
  rw [sum_content_blocks (fun x z => ∑ p : F × F,
    (M.reg (Anc F m)).stateSqNorm (hatComm PA x z p.1 p.2))] at h
  simpa only [comm_liftOp, ι.stateSqNorm] using h

end Comm

/-! ## The output of the lemma, as a structure -/

section Global

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']

/-- **The output of `lem:qld-global-pvm`, as a structure**, for a projective strategy `S` of the
Pauli basis test in a bipartite model `M`, in a model `K` into which the expanded model
`M.reg (Anc F m)` embeds along `ι`: two projective low-degree measurements in `K`'s algebras, the
two point consistencies against the opposite party's padded point measurements carried along `ι`,
and their mutual consistency, all with error `δ`. Stages 4b and 4c are theorems about a
`GlobalPair`. -/
structure GlobalPair {hm : m ∣ Fintype.card F} (M : BipartiteModel 𝒞 𝒜 ℬ)
    (S : M.ProjStrat (qldGame (d := d) hm)) (K : BipartiteModel 𝒞' 𝒜' ℬ')
    (ι : (M.reg (Anc F m)).Embedding K) (δ : ℝ) where
  /-- Alice's global measurement. -/
  GA : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) 𝒜'
  /-- Bob's global measurement. -/
  GB : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d)) ℬ'
  GA_proj : IsPVMIn GA.op
  GB_proj : IsPVMIn GB.op
  /-- Alice's padded points against Bob's evaluated global measurement. -/
  consA : K.inconsistency (uniform (Point F (4 * m)))
    (fun u => (padPt S.projA u).pushforward ι.ΦA ι.ΦA_one) (evalPOVMIn GB) ≤ δ
  /-- Alice's evaluated global measurement against Bob's padded points. -/
  consB : K.inconsistency (uniform (Point F (4 * m))) (evalPOVMIn GA)
    (fun u => (padPt S.projB u).pushforward ι.ΦB ι.ΦB_one) ≤ δ
  /-- The two global measurements against each other. -/
  consAB : K.inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB) ≤ δ

/-- The state of the model of a `GlobalPair` is a unit vector, the strategy's being one. -/
theorem GlobalPair.ψ_unit {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
    {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
    {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ} (_P : GlobalPair M S K ι δ) : ‖K.ψ‖ = 1 := by
  rw [ι.norm_ψ]
  exact hatVec_unit S.ψ_unit

end Global

/-! ## The lemma -/

section Exists

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {M : BipartiteModel 𝒞 𝒜 ℬ} {ε : ℝ}

/-- **The Halmos dilation of the padded strategy**, both players at one padding size: for every
padding size beyond a threshold, a projective strategy of the padded model for the seeded test
whose reference entries are the padded strategy's. -/
theorem exists_padDilation (hm4 : 4 * m ∣ Fintype.card F) (S : M.ProjStrat (qldGame (d := d) hm)) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      ∃ D : (padModel (Anc F m) F m d M K).ProjStrat (CL.clGame (d := d) (ldc := 1) hm4),
        (∀ y a, (D.PA y).op a t₀ t₀ = (padStrat hm hm4 S.projA y).op a)
          ∧ ∀ y b, (D.PB y).op b t₀ t₀ = (padStrat hm hm4 S.projB y).op b := by
  obtain ⟨KA, hKA⟩ :=
    exists_pvm_dilation_ge (padStrat hm hm4 S.projA) (ansZero : CL.Answer F (4 * m) d 1)
  obtain ⟨KB, hKB⟩ :=
    exists_pvm_dilation_ge (padStrat hm hm4 S.projB) (ansZero : CL.Answer F (4 * m) d 1)
  refine ⟨max KA KB, fun K hK => ?_⟩
  obtain ⟨QA, hQA, hQA0⟩ := hKA K (le_of_max_le_left hK)
  obtain ⟨QB, hQB, hQB0⟩ := hKB K (le_of_max_le_right hK)
  exact ⟨⟨fun y => (hQA y).toPOVMIn, fun y => (hQB y).toPOVMIn, hQA, hQB,
    ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
      norm_basisVec).norm_ψ.trans (hatVec_unit S.ψ_unit)⟩, hQA0, hQB0⟩

/-- **`lem:qld-global-pvm`, as the soundness theorem returns it.** For a legal projective strategy
of the Pauli basis test of value `1 - ε`, if the seeded test is sound in every extension of the
model by a unit vector: for every padding size beyond a threshold, a projective dilation `D` of the
padded strategy in the padded model, whose point measurements have the padded point measurements
as reference entries, and projective low-degree measurements `GA`, `GB` in the padded model's
algebras, with the two point-consistency estimates against `D` and the full-polynomial
consistency, all with error `δ_ld`. -/
theorem exists_global_pvm
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (hm4 : 4 * m ∣ Fintype.card F) (S : M.ProjStrat (qldGame (d := d) hm)) (hε : 0 ≤ ε)
    (hfail : 1 - S.value ≤ ε) (hlegA : LegalSupport S.PA) (hlegB : LegalSupport S.PB)
    (hd : 1 ≤ d) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      ∃ (D : (padModel (Anc F m) F m d M K).ProjStrat (CL.clGame (d := d) (ldc := 1) hm4))
        (GA : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d))
          (Matrix (PadAnc F m d K) (PadAnc F m d K) (Matrix (Anc F m) (Anc F m) 𝒜)))
        (GB : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d))
          (Matrix (PadAnc F m d K) (PadAnc F m d K) (Matrix (Anc F m) (Anc F m) ℬ))),
        (∀ u a, ((D.PA (.point u)).map CL.Answer.toValue).op a t₀ t₀ = (padPt S.projA u).op a)
        ∧ (∀ u b, ((D.PB (.point u)).map CL.Answer.toValue).op b t₀ t₀ = (padPt S.projB u).op b)
        ∧ IsPVMIn GA.op ∧ IsPVMIn GB.op
        ∧ (padModel (Anc F m) F m d M K).inconsistency (uniform (Point F (4 * m)))
            (fun u => (D.PA (.point u)).map CL.Answer.toValue) (evalPOVMIn GB)
            ≤ deltaLD (Fintype.card F) m d ε
        ∧ (padModel (Anc F m) F m d M K).inconsistency (uniform (Point F (4 * m)))
            (evalPOVMIn GA) (fun u => (D.PB (.point u)).map CL.Answer.toValue)
            ≤ deltaLD (Fintype.card F) m d ε
        ∧ (padModel (Anc F m) F m d M K).inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
            ≤ deltaLD (Fintype.card F) m d ε := by
  obtain ⟨K₀, hK₀⟩ := exists_padDilation hm4 S
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨D, hDA, hDB⟩ := hK₀ K hK
  -- the dilated strategy has the padded strategy's value
  have hval : 1 - deltaGS (Fintype.card F) m d ε ≤ D.value :=
    (padStrat_value hm hm4 S.ψ_unit hfail S.projA S.projB hε hlegA hlegB hd).trans_eq
      ((M.reg (Anc F m)).povmValue_expand_basisVec t₀ t₀ _ D.PA D.PB _ _ hDA hDB).symm
  -- the soundness of the seeded test in the padded model, at one codeword
  obtain ⟨k, hk⟩ := exists_card_eq_two_pow (F := F)
  obtain ⟨GA, GB, hGA, hGB, h1, h2, h3⟩ :=
    soundIn_padModel (I := Anc F m) (F := F) (m := m) (d := d) hL K hk hm4 hd le_rfl D
      (deltaGS (Fintype.card F) m d ε) (deltaGS_nonneg hε) hval
  -- the reading of a one-codeword tuple
  have hval1 : ∀ a : CL.Answer F (4 * m) d 1,
      Equiv.funUnique (Fin 1) F (LIDT.Simul.valsOf a) = CL.Answer.toValue a := by
    intro a
    cases a <;> rfl
  have hptA : ∀ u, (LIDT.Simul.tuplePOVMAIn hm4 D u).map (Equiv.funUnique (Fin 1) F)
      = (D.PA (.point u)).map CL.Answer.toValue := fun u => by
    rw [LIDT.Simul.tuplePOVMAIn, POVMIn.map_map]
    simp only [hval1]
  have hptB : ∀ u, (LIDT.Simul.tuplePOVMBIn hm4 D u).map (Equiv.funUnique (Fin 1) F)
      = (D.PB (.point u)).map CL.Answer.toValue := fun u => by
    rw [LIDT.Simul.tuplePOVMBIn, POVMIn.map_map]
    simp only [hval1]
  have hevA : ∀ u, (LIDT.Simul.evalTuplePOVMIn GA u).map (Equiv.funUnique (Fin 1) F)
      = evalPOVMIn (GA.map (Equiv.funUnique (Fin 1) _)) u := fun u => by
    rw [LIDT.Simul.evalTuplePOVMIn, evalPOVMIn, POVMIn.map_map, POVMIn.map_map]
    rfl
  have hevB : ∀ u, (LIDT.Simul.evalTuplePOVMIn GB u).map (Equiv.funUnique (Fin 1) F)
      = evalPOVMIn (GB.map (Equiv.funUnique (Fin 1) _)) u := fun u => by
    rw [LIDT.Simul.evalTuplePOVMIn, evalPOVMIn, POVMIn.map_map, POVMIn.map_map]
    rfl
  refine ⟨D, GA.map (Equiv.funUnique (Fin 1) _), GB.map (Equiv.funUnique (Fin 1) _),
    fun u a => ?_, fun u b => ?_, POVMIn.isPVMIn_map hGA _, POVMIn.isPVMIn_map hGB _, ?_, ?_, ?_⟩
  · rw [POVMIn.map_op, Matrix.sum_apply]
    simp only [hDA]
    rw [← padStrat_point_map_toValue hm hm4 S.projA u, POVMIn.map_op]
  · rw [POVMIn.map_op, Matrix.sum_apply]
    simp only [hDB]
    rw [← padStrat_point_map_toValue hm hm4 S.projB u, POVMIn.map_op]
  · have h := (BipartiteModel.inconsistency_map_equiv _ (Equiv.funUnique (Fin 1) F) _
      (LIDT.Simul.tuplePOVMAIn hm4 D) (LIDT.Simul.evalTuplePOVMIn GB)).trans_le h1
    simp only [hptA, hevB] at h
    exact h
  · have h := (BipartiteModel.inconsistency_map_equiv _ (Equiv.funUnique (Fin 1) F) _
      (LIDT.Simul.evalTuplePOVMIn GA) (LIDT.Simul.tuplePOVMBIn hm4 D)).trans_le h2
    simp only [hptB, hevA] at h
    exact h
  · exact (BipartiteModel.inconsistency_map_equiv _ (Equiv.funUnique (Fin 1) _) _
      (fun _ => GA) (fun _ => GB)).trans_le h3

/-- **`lem:qld-global-pvm`, with the dilation's point measurements replaced.** As
`exists_global_pvm`, with the consistencies against the padded point measurements extended by the
identity on the padding register (carried along the inert embedding of the register model into the
padded model): no dilation appears in the statement. -/
theorem exists_global_pvm_hat
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (hm4 : 4 * m ∣ Fintype.card F) (S : M.ProjStrat (qldGame (d := d) hm)) (hε : 0 ≤ ε)
    (hfail : 1 - S.value ≤ ε) (hlegA : LegalSupport S.PA) (hlegB : LegalSupport S.PB)
    (hd : 1 ≤ d) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K →
      ∃ (GA : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d))
          (Matrix (PadAnc F m d K) (PadAnc F m d K) (Matrix (Anc F m) (Anc F m) 𝒜)))
        (GB : POVMIn (LowIndDegPoly (F := F) (m := 4 * m) (d := d))
          (Matrix (PadAnc F m d K) (PadAnc F m d K) (Matrix (Anc F m) (Anc F m) ℬ))),
        IsPVMIn GA.op ∧ IsPVMIn GB.op
        ∧ (padModel (Anc F m) F m d M K).inconsistency (uniform (Point F (4 * m)))
            (fun u => (padPt S.projA u).pushforward
              ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
                norm_basisVec).ΦA
              ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
                norm_basisVec).ΦA_one)
            (evalPOVMIn GB) ≤ deltaLD (Fintype.card F) m d ε
        ∧ (padModel (Anc F m) F m d M K).inconsistency (uniform (Point F (4 * m)))
            (evalPOVMIn GA)
            (fun u => (padPt S.projB u).pushforward
              ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
                norm_basisVec).ΦB
              ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
                norm_basisVec).ΦB_one)
            ≤ deltaLD (Fintype.card F) m d ε
        ∧ (padModel (Anc F m) F m d M K).inconsistency (uniform Unit) (fun _ => GA) (fun _ => GB)
            ≤ deltaLD (Fintype.card F) m d ε := by
  obtain ⟨K₀, hK₀⟩ := exists_global_pvm hL hm4 S hε hfail hlegA hlegB hd
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨D, GA, GB, hDA, hDB, hGA, hGB, h1, h2, h3⟩ := hK₀ K hK
  refine ⟨GA, GB, hGA, hGB, ?_, ?_, h3⟩
  · refine le_of_eq_of_le ((M.reg (Anc F m)).inconsistency_expand_basisVec_congr t₀ t₀ _
      (fun u a => ?_) (fun u b => rfl)) h1
    rw [POVMIn.pushforward_op, BipartiteModel.inertEmb_ΦA, diagonal_apply_eq, hDA u a]
  · refine le_of_eq_of_le ((M.reg (Anc F m)).inconsistency_expand_basisVec_congr t₀ t₀ _
      (fun u a => rfl) (fun u b => ?_)) h2
    rw [POVMIn.pushforward_op, BipartiteModel.inertEmb_ΦB, diagonal_apply_eq, hDB u b]

/-- **`lem:qld-global-pvm`**, packaged: for a legal projective strategy of value `1 - ε`, if the
seeded test is sound in every extension of the model by a unit vector, then for every padding size
beyond a threshold the padded model has a `GlobalPair` with error `δ_ld`, along the inert embedding
of the register model. The threshold lets the two runs of stage 4 share one padding size. -/
theorem exists_globalPair
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (hm4 : 4 * m ∣ Fintype.card F) (S : M.ProjStrat (qldGame (d := d) hm)) (hε : 0 ≤ ε)
    (hfail : 1 - S.value ≤ ε) (hlegA : LegalSupport S.PA) (hlegB : LegalSupport S.PB)
    (hd : 1 ≤ d) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → Nonempty (GlobalPair M S (padModel (Anc F m) F m d M K)
      ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
        norm_basisVec)
      (deltaLD (Fintype.card F) m d ε)) := by
  obtain ⟨K₀, hK₀⟩ := exists_global_pvm_hat hL hm4 S hε hfail hlegA hlegB hd
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨GA, GB, hGA, hGB, h1, h2, h3⟩ := hK₀ K hK
  exact ⟨⟨GA, GB, hGA, hGB, h1, h2, h3⟩⟩

/-- **`lem:qld-global-pvm` for the strategy with the players exchanged**: `exists_globalPair` for
`S.swap` in the model `M.swap`, from the soundness of the seeded test in the extensions of `M`
(the test is symmetric in the players, `LIDT.Simul.soundIn_swap_expand_of_norm`). This is the
second run of stage 4; with `exists_globalPair` it gives both runs at any common padding size
beyond the two thresholds. -/
theorem exists_globalPair_swap
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (hm4 : 4 * m ∣ Fintype.card F) (S : M.ProjStrat (qldGame (d := d) hm)) (hε : 0 ≤ ε)
    (hfail : 1 - S.value ≤ ε) (hlegA : LegalSupport S.PA) (hlegB : LegalSupport S.PB)
    (hd : 1 ≤ d) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → Nonempty (GlobalPair M.swap (S.swap (qldGame (d := d) hm))
      (padModel (Anc F m) F m d M.swap K)
      ((M.swap.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
        norm_basisVec)
      (deltaLD (Fintype.card F) m d ε)) :=
  exists_globalPair (M := M.swap) (fun e he => LIDT.Simul.soundIn_swap_expand_of_norm hL e he) hm4
    (S.swap (qldGame (d := d) hm)) hε (povmValue_swapped_le hfail) hlegB hlegA hd

end Exists

/-! ## Stage 4b, on a `GlobalPair` -/

namespace GlobalPair

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ} (P : GlobalPair M S K ι δ) {ε : ℝ}

/-- **`lem:qld-global-dummy` for Alice's global measurement**: under `16 m d ≤ q`, the outcomes
that read a dummy coordinate weigh at most `4δ`. -/
theorem sum_bad_mass_A_le (hq : 16 * m * d ≤ Fintype.card F) :
    ∑ g ∈ univ.filter (fun g => ¬ WIndep g), K.bornProb (P.GA.op g) 1 ≤ 4 * δ :=
  sum_bad_mass_le_of_le P.ψ_unit P.GA (fun u => (padPt S.projB u).pushforward ι.ΦB ι.ΦB_one)
    (fun u u' => by simp only [padPt_mix]) P.consB hq

/-- **`lem:qld-global-dummy` for Bob's global measurement.** -/
theorem sum_bad_mass_B_le (hq : 16 * m * d ≤ Fintype.card F) :
    ∑ g ∈ univ.filter (fun g => ¬ WIndep g), K.bornProb 1 (P.GB.op g) ≤ 4 * δ := by
  have h1 := P.consA
  rw [← BipartiteModel.inconsistency_swap] at h1
  have := sum_bad_mass_le_of_le (K := K.swap) P.ψ_unit P.GB
    (fun u => (padPt S.projA u).pushforward ι.ΦA ι.ΦA_one) (fun u u' => by simp only [padPt_mix])
    h1 hq
  simpa only [BipartiteModel.bornProb_swap] using this

/-- Alice's global measurement is consistent with the sandwich combination of Bob's carried point
measurements: the form `lem:qld-global-products` consumes. -/
theorem cons_sandComb_A :
    1 - δ ≤ ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.bornProb (P.GA.op g)
      (sandComb (liftOp ι.ΦB S.PB .X) (liftOp ι.ΦB S.PB .Z) u (g.eval u)) := by
  have h := P.consB
  rw [inconsistency_evalPOVM_eq _ (sum_uniform_eq_one _) P.ψ_unit] at h
  have hmats : ∀ (u : Point F (4 * m)) (c : F),
      ((padPt S.projB u).pushforward ι.ΦB ι.ΦB_one).op c
        = sandComb (liftOp ι.ΦB S.PB .X) (liftOp ι.ΦB S.PB .Z) u c := fun u c => by
    rw [padPt_aOp_mats, sandComb_liftOp]
  simp only [hmats] at h
  linarith

/-- Bob's version, in the model with the players exchanged. -/
theorem cons_sandComb_B :
    1 - δ ≤ ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.swap.bornProb (P.GB.op g)
      (sandComb (liftOp ι.ΦA S.PA .X) (liftOp ι.ΦA S.PA .Z) u (g.eval u)) := by
  have h := P.consA
  rw [← BipartiteModel.inconsistency_swap,
    inconsistency_evalPOVM_eq (K := K.swap) _ (sum_uniform_eq_one _) P.ψ_unit] at h
  have hmats : ∀ (u : Point F (4 * m)) (c : F),
      ((padPt S.projA u).pushforward ι.ΦA ι.ΦA_one).op c
        = sandComb (liftOp ι.ΦA S.PA .X) (liftOp ι.ΦA S.PA .Z) u c := fun u c => by
    rw [padPt_aOp_mats, sandComb_liftOp]
  simp only [hmats] at h
  linarith

/-- **`lem:qld-global-products`, Alice's measurement against Bob's `Z_b X_a`.** -/
theorem products_ZX_A (hfail : 1 - S.value ≤ ε) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm (K.πA (P.GA.op g)
        * K.πB (1 - ordComb ordZX (liftOp ι.ΦB S.PB .X) (liftOp ι.ΦB S.PB .Z) u (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * (57676416 * ε) :=
  sum_snorm_sq_ordZX_le P.ψ_unit P.GA P.GA_proj (isPVM_liftOp ι.ΦB_one S.projB .X)
    (isPVM_liftOp ι.ΦB_one S.projB .Z) P.cons_sandComb_A
    (sum_comm_liftOp_B_le S.ψ_unit S.projB hfail ι)

/-- **`lem:qld-global-products`, Alice's measurement against Bob's `X_a Z_b`.** -/
theorem products_XZ_A (hfail : 1 - S.value ≤ ε) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.snorm (K.πA (P.GA.op g)
        * K.πB (1 - ordComb ordXZ (liftOp ι.ΦB S.PB .X) (liftOp ι.ΦB S.PB .Z) u (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * (57676416 * ε) :=
  sum_snorm_sq_ordXZ_le P.ψ_unit P.GA P.GA_proj (isPVM_liftOp ι.ΦB_one S.projB .X)
    (isPVM_liftOp ι.ΦB_one S.projB .Z) P.cons_sandComb_A
    (sum_comm_liftOp_B_le S.ψ_unit S.projB hfail ι)

/-- **`lem:qld-global-products`, Bob's measurement against Alice's `Z_b X_a`**, in the model with
the players exchanged. -/
theorem products_ZX_B (hfail : 1 - S.value ≤ ε) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.swap.snorm (K.swap.πA (P.GB.op g)
        * K.swap.πB (1 - ordComb ordZX (liftOp ι.ΦA S.PA .X) (liftOp ι.ΦA S.PA .Z) u
          (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * (57676416 * ε) :=
  sum_snorm_sq_ordZX_le (K := K.swap) P.ψ_unit P.GB P.GB_proj (isPVM_liftOp ι.ΦA_one S.projA .X)
    (isPVM_liftOp ι.ΦA_one S.projA .Z) P.cons_sandComb_B
    (sum_comm_liftOp_A_le S.ψ_unit S.projA hfail ι)

/-- **`lem:qld-global-products`, Bob's measurement against Alice's `X_a Z_b`.** -/
theorem products_XZ_B (hfail : 1 - S.value ≤ ε) :
    ∑ u, uniform (Point F (4 * m)) u * ∑ g, K.swap.snorm (K.swap.πA (P.GB.op g)
        * K.swap.πB (1 - ordComb ordXZ (liftOp ι.ΦA S.PA .X) (liftOp ι.ΦA S.PA .Z) u
          (g.eval u))) ^ 2
      ≤ 2 * δ + 2 * (57676416 * ε) :=
  sum_snorm_sq_ordXZ_le (K := K.swap) P.ψ_unit P.GB P.GB_proj (isPVM_liftOp ι.ΦA_one S.projA .X)
    (isPVM_liftOp ι.ΦA_one S.projA .Z) P.cons_sandComb_B
    (sum_comm_liftOp_A_le S.ψ_unit S.projA hfail ι)

/-- **`lem:qld-global-linear` for Alice's global measurement**: the outcomes that are not linear
in the combining coordinates `(α, β)` weigh at most `2Δ / (1 - 2η)`, where
`Δ = 2δ + 2 · 57676416 ε` is the `X_a Z_b` products bound and `η = (1 + 2d + 4md)/q`. -/
theorem sum_bad_linear_mass_A_le (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε) :
    (1 - 2 * ((1 + 2 * d + 4 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g), K.bornProb (P.GA.op g) 1
      ≤ 2 * (2 * δ + 2 * (57676416 * ε)) :=
  sum_bad_linear_mass_le hd K P.GA P.GA_proj (isPVM_liftOp ι.ΦB_one S.projB .X)
    (isPVM_liftOp ι.ΦB_one S.projB .Z) (P.products_XZ_A hfail)

/-- **`lem:qld-global-linear` for Bob's global measurement.** -/
theorem sum_bad_linear_mass_B_le (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε) :
    (1 - 2 * ((1 + 2 * d + 4 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsLinAB g), K.bornProb 1 (P.GB.op g)
      ≤ 2 * (2 * δ + 2 * (57676416 * ε)) := by
  have h := sum_bad_linear_mass_le hd K.swap P.GB P.GB_proj (isPVM_liftOp ι.ΦA_one S.projA .X)
    (isPVM_liftOp ι.ΦA_one S.projA .Z) (P.products_XZ_B hfail)
  simpa only [BipartiteModel.bornProb_swap] using h

/-- **`lem:qld-global-separate` for Alice's global measurement**: the outcomes that are not of the
form `α g_X(x) + β g_Z(z)` weigh at most `4Δ / (1 - 2η)`, where `Δ = 2δ + 2 · 57676416 ε` is the
bound of `lem:qld-global-products` for either order and `η = (2 + 2d + 8md)/q`. -/
theorem sum_not_isGood_mass_A_le (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε) :
    (1 - 2 * ((2 + 2 * d + 8 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (P.GA.op g) 1
      ≤ 4 * (2 * δ + 2 * (57676416 * ε)) := by
  have h := sum_not_isGood_mass_le hd K P.GA P.GA_proj (isPVM_liftOp ι.ΦB_one S.projB .X)
    (isPVM_liftOp ι.ΦB_one S.projB .Z) (P.products_XZ_A hfail) (P.products_ZX_A hfail)
  linarith

/-- **`lem:qld-global-separate` for Bob's global measurement.** -/
theorem sum_not_isGood_mass_B_le (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε) :
    (1 - 2 * ((2 + 2 * d + 8 * m * d) / Fintype.card F))
        * ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb 1 (P.GB.op g)
      ≤ 4 * (2 * δ + 2 * (57676416 * ε)) := by
  have h := sum_not_isGood_mass_le hd K.swap P.GB P.GB_proj (isPVM_liftOp ι.ΦA_one S.projA .X)
    (isPVM_liftOp ι.ΦA_one S.projA .Z) (P.products_XZ_B hfail) (P.products_ZX_B hfail)
  simp only [BipartiteModel.bornProb_swap] at h
  linarith

end GlobalPair

/-! ## The errors of stage 4c -/

/-- **`Δ`**, the ordered-products bound of `lem:qld-global-products` for a `GlobalPair` of error
`δ` on a strategy of failure `ε`: `2 δ + 2 κ` with `κ = 57676416 ε`. -/
def deltaProd (δ ε : ℝ) : ℝ := 2 * δ + 2 * (57676416 * ε)

/-- **`δ_G`**, the weight of the outcomes that are not of the separated form
`α g_X(x) + β g_Z(z)`: `8 Δ`, from `lem:qld-global-separate` under `48 m d ≤ q`. -/
def deltaSep (δ ε : ℝ) : ℝ := 8 * deltaProd δ ε

/-- **`δ_S`**, the error of `lem:qld-simultaneous`: the marginal estimate
`2 √Δ + 2/q + δ_G`. -/
noncomputable def deltaS (q : ℕ) (δ ε : ℝ) : ℝ :=
  2 * Real.sqrt (deltaProd δ ε) + 2 / q + deltaSep δ ε

namespace GlobalPair

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞'] [Ring 𝒜'] [StarRing 𝒜']
  [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ'] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  [PartialOrder ℬ'] [StarOrderedRing ℬ']
variable {hm : m ∣ Fintype.card F} {M : BipartiteModel 𝒞 𝒜 ℬ}
  {S : M.ProjStrat (qldGame (d := d) hm)} {K : BipartiteModel 𝒞' 𝒜' ℬ'}
  {ι : (M.reg (Anc F m)).Embedding K} {δ : ℝ} (P : GlobalPair M S K ι δ) {ε : ℝ}

omit [DecidableEq F] [Algebra (ZMod 2) F] in
/-- Under `48 m d ≤ q` the factor `1 - 2η` of `lem:qld-global-separate` is at least `1/2`. -/
theorem one_sub_two_eta_ge (hd : 1 ≤ d) (hq : 48 * m * d ≤ Fintype.card F) :
    (1 : ℝ) / 2 ≤ 1 - 2 * ((2 + 2 * d + 8 * m * d) / Fintype.card F) := by
  have hm1 : (1 : ℝ) ≤ m := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq0 : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hqc : (48 : ℝ) * m * d ≤ Fintype.card F := by exact_mod_cast hq
  have hkey : ((2 : ℝ) + 2 * d + 8 * m * d) / Fintype.card F ≤ 1 / 4 := by
    rw [div_le_iff₀ hq0]
    nlinarith
  linarith

/-- **`lem:qld-global-separate`, solved for the weight**: under `48 m d ≤ q` the outcomes of
Alice's global measurement that are not of the separated form weigh at most `δ_G`. -/
theorem sum_not_isGood_mass_A_le' (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) :
    ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (P.GA.op g) 1 ≤ deltaSep δ ε := by
  have h := P.sum_not_isGood_mass_A_le hd hfail
  have h2 := one_sub_two_eta_ge (F := F) (m := m) (d := d) hd hq
  have h0 : 0 ≤ ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb (P.GA.op g) 1 :=
    Finset.sum_nonneg fun g _ => K.bornProb_nonneg (P.GA_proj.nonneg g) zero_le_one
  rw [deltaSep, deltaProd]
  nlinarith

/-- **`lem:qld-global-separate`, solved for the weight**, for Bob's global measurement, in the
model with the players exchanged. -/
theorem sum_not_isGood_mass_B_le' (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) :
    ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.swap.bornProb (P.GB.op g) 1 ≤ deltaSep δ ε := by
  have h := P.sum_not_isGood_mass_B_le hd hfail
  simp only [BipartiteModel.bornProb_swap]
  have h2 := one_sub_two_eta_ge (F := F) (m := m) (d := d) hd hq
  have h0 : 0 ≤ ∑ g ∈ univ.filter (fun g => ¬ IsGood g), K.bornProb 1 (P.GB.op g) :=
    Finset.sum_nonneg fun g _ => K.bornProb_nonneg zero_le_one (P.GB_proj.nonneg g)
  rw [deltaSep, deltaProd]
  nlinarith

/-! ## The evaluated marginals of the completed pair measurement -/

/-- **`lem:qld-global-sandwich` for Alice's completed pair measurement**: its evaluated `W`
marginal is consistent with Bob's expanded `(Point, W)` measurement carried along `ι`, with error
`δ_S`. -/
theorem inconsistency_evalMarg_A_le (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) (W : Bas) :
    K.inconsistency (uniform (Point F m)) (fun u => evalMarg (pairMeas hd P.GA) W u)
        (fun u => liftPt ι.ΦB ι.ΦB_one S.PB W u)
      ≤ deltaS (Fintype.card F) δ ε := by
  have hbad := P.sum_not_isGood_mass_A_le' hd hfail hq
  cases W with
  | X =>
      refine inconsistency_evalMarg_X_le hd P.ψ_unit P.GA P.GA_proj
        (isPVM_liftOp ι.ΦB_one S.projB .X) (isPVM_liftOp ι.ΦB_one S.projB .Z)
        (fun u => liftPt ι.ΦB ι.ΦB_one S.PB .X u)
        (fun u a => liftPt_mats ι.ΦB ι.ΦB_one S.PB .X u a) ?_ hbad
      rw [deltaProd]
      exact P.products_ZX_A hfail
  | Z =>
      refine inconsistency_evalMarg_Z_le hd P.ψ_unit P.GA P.GA_proj
        (isPVM_liftOp ι.ΦB_one S.projB .X) (isPVM_liftOp ι.ΦB_one S.projB .Z)
        (fun u => liftPt ι.ΦB ι.ΦB_one S.PB .Z u)
        (fun u a => liftPt_mats ι.ΦB ι.ΦB_one S.PB .Z u a) ?_ hbad
      rw [deltaProd]
      exact P.products_XZ_A hfail

/-- **`lem:qld-global-sandwich` for Bob's completed pair measurement**, read in the model with the
players exchanged. -/
theorem inconsistency_evalMarg_B_le (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) (W : Bas) :
    K.inconsistency (uniform (Point F m)) (fun u => liftPt ι.ΦA ι.ΦA_one S.PA W u)
        (fun u => evalMarg (pairMeas hd P.GB) W u)
      ≤ deltaS (Fintype.card F) δ ε := by
  have hbad := P.sum_not_isGood_mass_B_le' hd hfail hq
  rw [← BipartiteModel.inconsistency_swap]
  cases W with
  | X =>
      refine inconsistency_evalMarg_X_le hd (K := K.swap) P.ψ_unit P.GB P.GB_proj
        (isPVM_liftOp ι.ΦA_one S.projA .X) (isPVM_liftOp ι.ΦA_one S.projA .Z)
        (fun u => liftPt ι.ΦA ι.ΦA_one S.PA .X u)
        (fun u a => liftPt_mats ι.ΦA ι.ΦA_one S.PA .X u a) ?_ hbad
      rw [deltaProd]
      exact P.products_ZX_B hfail
  | Z =>
      refine inconsistency_evalMarg_Z_le hd (K := K.swap) P.ψ_unit P.GB P.GB_proj
        (isPVM_liftOp ι.ΦA_one S.projA .X) (isPVM_liftOp ι.ΦA_one S.projA .Z)
        (fun u => liftPt ι.ΦA ι.ΦA_one S.PA .Z u)
        (fun u a => liftPt_mats ι.ΦA ι.ΦA_one S.PA .Z u a) ?_ hbad
      rw [deltaProd]
      exact P.products_XZ_B hfail

/-! ## The interface instance -/

/-- **`lem:qld-simultaneous`**: the completed pair measurements of a `GlobalPair` are a
`SimulPair` in the same model, along the same embedding, of error `δ_S = 2 √Δ + 2/q + δ_G`. -/
noncomputable def toSimulPair (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) : SimulPair M S K ι (deltaS (Fintype.card F) δ ε) where
  SA := pairMeas hd P.GA
  SA_proj := isPVM_pairMeas hd P.GA_proj
  SB := pairMeas hd P.GB
  SB_proj := isPVM_pairMeas hd P.GB_proj
  consA W := P.inconsistency_evalMarg_A_le hd hfail hq W
  consB W := P.inconsistency_evalMarg_B_le hd hfail hq W

@[simp]
theorem toSimulPair_SA (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) : (P.toSimulPair hd hfail hq).SA = pairMeas hd P.GA := rfl

@[simp]
theorem toSimulPair_SB (hd : 1 ≤ d) (hfail : 1 - S.value ≤ ε)
    (hq : 48 * m * d ≤ Fintype.card F) : (P.toSimulPair hd hfail hq).SB = pairMeas hd P.GB := rfl

end GlobalPair

/-! ## `lem:qld-simultaneous`, from the strategy -/

section ExistsSimul

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m] {hm : m ∣ Fintype.card F}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] [StarModule ℂ 𝒜] [StarProper 𝒜] [StarModule ℂ ℬ]
  [StarProper ℬ]
variable {M : BipartiteModel 𝒞 𝒜 ℬ} {ε : ℝ}

/-- **`lem:qld-simultaneous`**: for a legal projective strategy of the Pauli basis test of value
`1 - ε`, if the seeded test is sound in every extension of the model by a unit vector, then inside
the regime `48 m d ≤ q`, for every padding size beyond a threshold, the padded model has a
simultaneous pair measurement with error `δ_S(q, δ_ld, ε) = 2 √Δ + 2/q + 8 Δ`,
`Δ = 2 δ_ld + 2 · 57676416 ε`. -/
theorem exists_simulPair
    (hL : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (e : α × β → ℂ), ‖evec e‖ = 1 → LIDT.Simul.SoundIn (M.expand e))
    (S : M.ProjStrat (qldGame (d := d) hm)) (hε : 0 ≤ ε) (hfail : 1 - S.value ≤ ε)
    (hlegA : LegalSupport S.PA) (hlegB : LegalSupport S.PB) (hd : 1 ≤ d)
    (hq : 48 * m * d ≤ Fintype.card F) :
    ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → Nonempty (SimulPair M S (padModel (Anc F m) F m d M K)
      ((M.reg (Anc F m)).inertEmb (basisVec (t₀ : PadAnc F m d K) (t₀ : PadAnc F m d K))
        norm_basisVec)
      (deltaS (Fintype.card F) (deltaLD (Fintype.card F) m d ε) ε)) := by
  obtain ⟨K₀, hK₀⟩ := exists_globalPair hL (four_mul_dvd_card_of_regime hm hd hq) S hε hfail
    hlegA hlegB hd
  exact ⟨K₀, fun K hK => (hK₀ K hK).map fun P => P.toSimulPair hd hfail hq⟩

end ExistsSimul

end MIPRE.QLD

end

end


