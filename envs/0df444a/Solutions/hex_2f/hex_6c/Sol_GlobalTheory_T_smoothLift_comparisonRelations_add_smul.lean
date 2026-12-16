-- Prove2me | solution 1 for GlobalTheory.T.smoothLift_comparisonRelations_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:29.799095+00:00
-- url     : https://prove2.me/submissions/c61a6fbc-2ff1-469d-ab9f-37f7d47352bf

import Mathlib
import Definitions.hex_77.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftComparisonRelationsAddSmul
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_81.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothLiftComparisonRelationsAddSmulStatement
import Theorems.hex_a9.hex_f5.Thm_GlobalTheory_PDForm_rel_add_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Data) (Λ : Lift D), (∀ a b h h', Λ.Rel1 a h → Λ.Rel1 b h' → Λ.Rel1 (a + b) (h + h')) ∧ (∀ (r : D.R) a h, Λ.Rel1 a h → Λ.Rel1 (r • a) (r • h)) ∧ (∀ a b h h', Λ.Rel2 a h → Λ.Rel2 b h' → Λ.Rel2 (a + b) (h + h')) ∧ ∀ (r : D.R) a h, Λ.Rel2 a h → Λ.Rel2 (r • a) (r • h) := by
  first | exact @GlobalTheory.PDForm.rel_add_smul | exact GlobalTheory.PDForm.rel_add_smul | (intros; apply GlobalTheory.PDForm.rel_add_smul <;> assumption)
end _root_.GlobalTheory.T
