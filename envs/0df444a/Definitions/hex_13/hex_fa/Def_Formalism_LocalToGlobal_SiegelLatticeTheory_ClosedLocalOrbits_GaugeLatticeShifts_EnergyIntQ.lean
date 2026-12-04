-- Prove2me | Definitions.hex_13.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntQ
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntQ
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:52:26.778091+00:00
-- url     : https://prove2.me/theorems/13fa1237-249e-5f6e-b02c-2f9ec8406c93
-- title:
--   Energy Int Q
-- statement:
--   Definitions and structural lemmas for Energy Int Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/EnergyIntQ.lean

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuBesselLoc
import Definitions.hex_6f.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BesselOfWPf
import Definitions.hex_3f.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselFunctionalOfSigmaContinuity
import Definitions.hex_cb.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
namespace Formalism.L2.SG.RealObj.EnergyIntQ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
end Formalism.L2.SG.RealObj.EnergyIntQ


