-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_sum_log_le_080e5aea8b05
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:14:34.648904+00:00
-- url     : https://prove2.me/submissions/364166df-0266-48af-b474-5e1b359c99fb

import Mathlib
import Definitions.hex_fe.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLattice
import Definitions.hex_9f.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_Assembly
import Definitions.hex_77.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PRelSlopeQuot
import Definitions.hex_cc.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SaturatedSaturation
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open NumberField TensorProduct ComplexAt
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LatticeLemmas
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (E : HermitianBundle.{0} K) (lam : (K →+* ℂ) → ℝ) (F : ShortFamily E lam)
    {k : ℕ} (s : Fin k → Fin (bundleRank E)) :
    ∑ j, ∑ σ : K →+* ℂ, Real.log (E.normAt σ (F.vec (s j))) ≤
      k * ∑ σ : K →+* ℂ, Real.log (lam σ) := by
  have h : ∀ j, ∑ σ : K →+* ℂ, Real.log (E.normAt σ (F.vec (s j))) ≤
      ∑ σ : K →+* ℂ, Real.log (lam σ) := fun j ↦ Finset.sum_le_sum fun σ _ ↦ by
    have hpos : 0 < E.normAt σ (F.vec (s j)) :=
      norm_pos_iff.mpr ((linearIndependent_fibreVec E.metric σ F.linearIndependent).ne_zero (s j))
    exact Real.log_le_log hpos (F.norm_le σ (s j))
  calc _ ≤ ∑ _j : Fin k, ∑ σ : K →+* ℂ, Real.log (lam σ) := Finset.sum_le_sum fun j _ ↦ h j
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel
