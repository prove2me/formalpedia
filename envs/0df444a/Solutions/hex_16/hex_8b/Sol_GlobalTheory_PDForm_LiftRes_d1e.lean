-- Prove2me | solution 1 for GlobalTheory.PDForm.LiftRes.d1e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:48:05.897141+00:00
-- url     : https://prove2.me/submissions/c40ba590-bd25-48e8-9085-eb9052992a18

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
import Theorems.hex_5f.hex_e9.Thm_GlobalTheory_PDForm_LiftRes_liftOneFormsToCompatible_apply
import Theorems.hex_c4.hex_3a.Thm_GlobalTheory_PDForm_LiftRes_fm_apply
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_36.hex_0a.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)
namespace GlobalTheory.PDForm.LiftRes
theorem _root_.solution (U : AffOp D.X) (ω : Ω[Sec D.s U.unop.1⁄D.R]) :
    (KL Λ).d1 U (f1 Λ U ω) = fm Λ U 2 (dOne _ _ ω) := by
  rw [liftOneFormsToCompatible_apply, fm_apply, SemiHom.mOm_dOne]; rfl
end GlobalTheory.PDForm.LiftRes
