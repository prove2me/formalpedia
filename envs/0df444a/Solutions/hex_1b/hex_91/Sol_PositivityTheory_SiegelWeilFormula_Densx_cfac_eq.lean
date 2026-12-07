-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Densx.cfac_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:35.049275+00:00
-- url     : https://prove2.me/submissions/7d409e87-c32b-480a-b21c-7e9a057c5d34

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Definitions.hex_80.hex_91.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_Bridge
import Theorems.hex_e1.hex_54.Thm_PositivityTheory_SiegelWeilFormula_Densx_eSp_eq
import Theorems.hex_80.hex_df.Thm_PositivityTheory_SiegelWeilFormula_Densx_one_le_absNorm
import Theorems.hex_4d.hex_71.Thm_GroundTheory_Global_one_le_absNorm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.SW
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.Densx
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) :
    (((cfac E v : ℝ≥0) : ℝ) : ℂ) = (1 - PositivityTheory.SiegelWeilFormula.Gen.eSp E v / (Ideal.absNorm v.asIdeal : ℂ))⁻¹ := by
  obtain ⟨h1, h2⟩ := eSp_eq (E := E) v
  have hq := one_le_absNorm v
  have hq0 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  have hr : 0 ≤ 1 - eR E v / (Ideal.absNorm v.asIdeal : ℝ) := by
    rcases h2 with h | h <;> rw [h]
    · rw [sub_nonneg, div_le_one hq0]; exact hq
    · have : 0 ≤ 1 / (Ideal.absNorm v.asIdeal : ℝ) := by positivity
      rw [neg_div]; linarith
  rw [h1, cfac, Real.coe_toNNReal _ (inv_nonneg.2 hr)]
  push_cast
  rfl
end PositivityTheory.SiegelWeilFormula.Densx
