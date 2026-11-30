-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoForms.smul_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:45:50.674267+00:00
-- url     : https://prove2.me/submissions/c35f511a-2763-4683-b946-bccfdbda469e

import Mathlib
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
import Definitions.hex_02.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLaws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Onto
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoForms
open exteriorPower
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {a : ℕ}
namespace GlobalTheory.CompanionTheory.OntoForms
theorem _root_.solution (c g₀ : A) (g : Fin a → A) : c • form K g₀ g = form K (c * g₀) g := by
  simp [form, mul_smul]
end GlobalTheory.CompanionTheory.OntoForms
