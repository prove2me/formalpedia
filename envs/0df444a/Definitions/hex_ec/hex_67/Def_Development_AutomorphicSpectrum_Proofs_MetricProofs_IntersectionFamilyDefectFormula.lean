-- Prove2me | Definitions.hex_ec.hex_67.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IntersectionFamilyDefectFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:00:41.085371+00:00
-- url     : https://prove2.me/theorems/ec67f3b3-4d99-4167-8107-c6672e85760c
-- title:
--   Intersection Family Defect Formula
-- statement:
--   Definitions and structural lemmas for Intersection Family Defect Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IntersectionFamilyDefectFormula.lean

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_86.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UnitRatioSameDivisorMultiplicitiesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot
open MvPolynomial MeasureTheory Filter Topology Set
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
def blockNorm (k : K) (z : (Σ k, ι k) → ℂ) : ℝ := Real.sqrt (∑ i, ‖z ⟨k, i⟩‖ ^ 2)
theorem blockNorm_smul (c : K → ℂ) (z : (Σ k, ι k) → ℂ) (k : K) :
    blockNorm k (fun p => c p.1 * z p) = ‖c k‖ * blockNorm k z := by
  unfold blockNorm
  simp only [norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
theorem sum_sq_pos {z : (Σ k, ι k) → ℂ} {k : K} (hz : ∃ i, z ⟨k, i⟩ ≠ 0) :
    0 < ∑ i, ‖z ⟨k, i⟩‖ ^ 2 := by
  obtain ⟨i, hi⟩ := hz
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
def blockSet (ι : K → Type) [∀ k, Fintype (ι k)] : Set ((Σ k, ι k) → ℂ) :=
  {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0}
theorem smul_mem_blockSet {c : K → ℂ} (hc : ∀ k, c k ≠ 0) {z : (Σ k, ι k) → ℂ} :
    (fun p => c p.1 * z p) ∈ blockSet ι ↔ z ∈ blockSet ι := by
  simp only [blockSet, mem_setOf_eq, ne_eq, mul_eq_zero, not_or]
  exact forall_congr' fun k => exists_congr fun i => ⟨fun h => h.2, fun h => ⟨hc k, h⟩⟩
def fsOfDeg (γ : K → ℕ) : HermLine ι where
  a k := γ k
  h := (blockSet ι).indicator fun z => ∏ k, blockNorm k z ^ γ k
  pos z hz := by
    rw [indicator_of_mem (show z ∈ blockSet ι from hz)]
    exact Finset.prod_pos fun k _ => pow_pos (Real.sqrt_pos.mpr (sum_sq_pos (hz k))) _
  smul c z hc := by
    by_cases hz : z ∈ blockSet ι
    · rw [indicator_of_mem ((smul_mem_blockSet hc).mpr hz), indicator_of_mem hz,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [blockNorm_smul, mul_pow, zpow_natCast]
    · rw [indicator_of_notMem (fun h => hz ((smul_mem_blockSet hc).mp h)), indicator_of_notMem hz,
        mul_zero]
def twist (M A B : HermLine ι) : HermLine ι := (M.tensor A).tensor B.inv
section Zeros
variable {P J : Ideal (MRing ι)} {e : ℕ}
end Zeros
section Main
variable {P J : Ideal (MRing ι)} {e : ℕ}
end Main
end GlobalTheory.CompanionTheory.Ar.Cmp.OneSlot


