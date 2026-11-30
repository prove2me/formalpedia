-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.regSupp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:50:50.506129+00:00
-- url     : https://prove2.me/submissions/b887b6bf-304d-452d-9085-18c7abfbe030

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_50.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_VeryCuspZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}
namespace PositivityTheory.Rg.BcB
theorem _root_.solution : RegSupp (0 : GA E n → ℂ) := fun _ _ h => absurd rfl h
end PositivityTheory.Rg.BcB
