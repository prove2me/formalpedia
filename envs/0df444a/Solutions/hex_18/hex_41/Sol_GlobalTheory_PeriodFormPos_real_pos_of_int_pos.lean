-- Prove2me | solution 1 for GlobalTheory.PeriodFormPos.real_pos_of_int_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:29:40.180012+00:00
-- url     : https://prove2.me/submissions/f3307fc1-5555-4662-866f-5b002bb71253

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrderStatement
import Definitions.hex_0a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocalStatement
import Definitions.hex_3c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealPosOfDiscrete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.PeriodFormPos
open Matrix
namespace GlobalTheory.PeriodFormPos
theorem _root_.solution {ι : Type} [Fintype ι] (M : ι → ι → ℤ) (hs : ∀ i k, M i k = M k i)
    (hM : ∀ z : ι → ℤ, z ≠ 0 → 0 < ∑ i, ∑ k, z i * z k * M i k) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ k, x i * x k * (M i k : ℝ) := by
  classical
  have hM0 : ∀ z : ι → ℤ, 0 ≤ ∑ i, ∑ k, z i * z k * M i k := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · exact (hM z hz).le
  have hQ : ∀ q : ι → ℚ, (0 : ℝ) ≤ ∑ i, ∑ k, (q i : ℝ) * (q k : ℝ) * (M i k : ℝ) := by
    intro q
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
    choose z hz using hd
    have hd0 : ((d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero d.2
    have hz' : ∀ i, (z i : ℝ) = ((d : ℤ) : ℝ) * (q i : ℝ) := by
      intro i
      have h := hz i
      simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
      have := congrArg (fun t : ℚ => (t : ℝ)) h
      simpa using this
    have h1 : (0 : ℝ) ≤ ∑ i, ∑ k, (z i : ℝ) * (z k : ℝ) * (M i k : ℝ) := by exact_mod_cast hM0 z
    have h2 : ∑ i, ∑ k, (z i : ℝ) * (z k : ℝ) * (M i k : ℝ) =
        ((d : ℤ) : ℝ) ^ 2 * ∑ i, ∑ k, (q i : ℝ) * (q k : ℝ) * (M i k : ℝ) := by
      simp only [Finset.mul_sum, hz']
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h2] at h1
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
  have hR : ∀ y : ι → ℝ, (0 : ℝ) ≤ ∑ i, ∑ k, y i * y k * (M i k : ℝ) := by
    intro y
    have hdr : DenseRange (Pi.map (fun (_ : ι) (q : ℚ) => (q : ℝ))) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    refine hdr.induction_on y (isClosed_le continuous_const (by fun_prop)) ?_
    intro q
    exact hQ q
  have hform : ∀ y : ι → ℝ, star y ⬝ᵥ ((Matrix.of M).map (Int.cast : ℤ → ℝ)) *ᵥ y =
      ∑ i, ∑ k, y i * y k * (M i k : ℝ) := by
    intro y
    simp only [dotProduct, mulVec, Finset.mul_sum, star_trivial, map_apply, of_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hpsd : ((Matrix.of M).map (Int.cast : ℤ → ℝ)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, fun y => by rw [hform]; exact hR y⟩
    ext i k
    simp [hs i k]
  have hdet : (Matrix.of M).det ≠ 0 := by
    intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 := hM v hv
    have h2 : ∑ i, ∑ k, v i * v k * M i k = v ⬝ᵥ (Matrix.of M) *ᵥ v := by
      simp only [dotProduct, mulVec, Finset.mul_sum, of_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h2, hv0] at h1
    simp at h1
  have hpd : ((Matrix.of M).map (Int.cast : ℤ → ℝ)).PosDef := by
    refine hpsd.posDef_iff_det_ne_zero.2 ?_
    have := (Int.castRingHom ℝ).map_det (Matrix.of M)
    rw [RingHom.mapMatrix_apply] at this
    simp only [Int.coe_castRingHom, eq_intCast] at this
    rw [← this]
    exact_mod_cast hdet
  rw [← hform]
  exact hpd.dotProduct_mulVec_pos hx
end GlobalTheory.PeriodFormPos
