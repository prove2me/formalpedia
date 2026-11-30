-- Prove2me | solution 1 for GlobalTheory.HCXi.Poisson.exists_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:39:12.017708+00:00
-- url     : https://prove2.me/submissions/fc6b07d9-880b-422f-b4b6-9d4e3aa2b455

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasurePosRank
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_9a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryOfGramEq
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
import Theorems.hex_51.hex_d3.Thm_GlobalTheory_HCXi_Poisson_kset_transitive_of_gram
import Theorems.hex_33.hex_ad.Thm_P2M_GlobalTheory_HCXi_Poisson_sqLen_nonneg__07c3bb508e83
import Theorems.hex_39.hex_e7.Thm_P2M_GlobalTheory_HCXi_Poisson_sqLen_smul__789f0e0a0888
import Theorems.hex_e4.hex_c5.Thm_GlobalTheory_HCXi_Poisson_star_dot_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.Poisson
namespace GlobalTheory.HCXi.Poisson
theorem _root_.solution {k r : ℕ} {x v : Fin (2 * r + k + 1) → ℂ} (hx0 : herm (Hpk k r) x x = 0)
    (hx1 : sqLen x = 1) (hv0 : herm (Hpk k r) v v = 0) :
    ∃ κ ∈ Kset k r, ∃ c : ℂ, Complex.normSq c = sqLen v ∧ v = c • (κ *ᵥ x) := by
  set c : ℂ := ((Real.sqrt (sqLen v) : ℝ) : ℂ) with hc
  have hcn : Complex.normSq c = sqLen v := by
    rw [hc, Complex.normSq_ofReal, Real.mul_self_sqrt (sqLen_nonneg' v)]
  have key : ∀ (M : Mat k r) (y : Fin (2 * r + k + 1) → ℂ),
      (replicateCol (Fin 1) y)ᴴ * M * replicateCol (Fin 1) y = Matrix.of fun _ _ => star y ⬝ᵥ (M *ᵥ y) := by
    intro M y
    rw [Matrix.mul_assoc, ← replicateCol_mulVec, conjTranspose_replicateCol]
    ext i j
    simp [replicateRow_mul_replicateCol_apply]
  obtain ⟨κ, hκ, h⟩ := kset_transitive_of_gram k r 1 (replicateCol (Fin 1) (c • x)) (replicateCol (Fin 1) v)
    (by
      have h1 := key 1 (c • x)
      have h2 := key 1 v
      rw [Matrix.mul_one, Matrix.one_mulVec, star_dot_self] at h1 h2
      rw [h1, h2, sqLen_smul', hx1, hcn, mul_one])
    (by
      rw [key, key]
      have h1 : star v ⬝ᵥ (Hpk k r *ᵥ v) = 0 := hv0
      have h2 : star x ⬝ᵥ (Hpk k r *ᵥ x) = 0 := hx0
      rw [h1, Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, h2, smul_zero, smul_zero])
  refine ⟨κ, hκ, c, hcn, ?_⟩
  rw [← replicateCol_mulVec] at h
  have := replicateCol_injective h
  rw [← this, Matrix.mulVec_smul]
end GlobalTheory.HCXi.Poisson
