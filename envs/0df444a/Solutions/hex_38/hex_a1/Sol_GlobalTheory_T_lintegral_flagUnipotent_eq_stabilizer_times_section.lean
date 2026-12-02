-- Prove2me | solution 1 for GlobalTheory.T.lintegral_flagUnipotent_eq_stabilizer_times_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:30:30.42524+00:00
-- url     : https://prove2.me/submissions/5e4cb1b4-397e-4d42-a191-8edb7a897a55

import Mathlib
import Definitions.hex_49.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSection
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_c2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagUnipotentEqStabilizerTimesSectionStatement
import Theorems.hex_95.hex_df.Thm_GlobalTheory_Amp_RadConj_lebN_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k r j : ℕ) (β : Fin r → ℕ), Monotone β → (∀ a b : Fin r, j ≤ b.val → (β a = β b ↔ j ≤ a.val)) → ∀ f : Mt k r → ℝ≥0∞, Measurable f → ∫⁻ n, f n ∂(lebN k r) = ∫⁻ q : PSec k r j × (UToff β → ℂ), ∫⁻ ρ, f (rmulM (sEl k r j β q) ρ) ∂(lebR0 k r j β) := by
  first | exact @GlobalTheory.Amp.RadConj.lebN_split | exact GlobalTheory.Amp.RadConj.lebN_split | (intros; apply GlobalTheory.Amp.RadConj.lebN_split <;> assumption)
end _root_.GlobalTheory.T
