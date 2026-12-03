-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.Vanish.wu_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:20:20.691227+00:00
-- url     : https://prove2.me/submissions/5abd9282-857e-48cf-a8f9-b0a76c6f0a62

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
import Definitions.hex_d4.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermOpInhab
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.Vanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Full Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.TermOp.Vanish
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) {s : X.B.I.Ginf} (hs : s ∈ X.NinfU u) (x : X.B.I.Ginf) :
    X.Wu u (s * x) = X.psiInfU u s • X.Wu u x := by
  have h1 : X.Wu u (s * x) = X.psiInfU u s • X.piU u s (X.Wu u x) := (X.Wu_spec u).1 s (fun v => (hs v).1) x
  have h2 : X.piU u s = 1 := (X.piU_rep u).2.2.2.1 s hs
  rw [h1, h2, ContinuousLinearMap.one_apply]
end Formalism.L2.SG.TermOp.Vanish
