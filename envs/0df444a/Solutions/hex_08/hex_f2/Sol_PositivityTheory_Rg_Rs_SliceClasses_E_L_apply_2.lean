-- Prove2me | solution 2 for PositivityTheory.Rg.Rs.SliceClasses.E_L_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:07.57065+00:00
-- url     : https://prove2.me/submissions/a4aad637-135b-4b97-87d9-3453b359e14a

import Definitions.hex_1b.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_EContJoin
import Definitions.hex_16.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_ConstantTermZeroEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.SliceClasses
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.SliceClasses
theorem _root_.solution {N r : ℕ} (t : ℝ) (f : GA E N → ℂ) (g : GA E N) : E_L E N r t f g = f (aT E N r t * g) := rfl
end PositivityTheory.Rg.Rs.SliceClasses
