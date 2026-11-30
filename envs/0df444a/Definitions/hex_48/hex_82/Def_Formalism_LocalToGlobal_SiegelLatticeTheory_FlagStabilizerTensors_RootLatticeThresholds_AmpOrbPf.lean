-- Prove2me | Definitions.hex_48.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:08:29.830193+00:00
-- url     : https://prove2.me/theorems/48820c06-e3d9-58e1-8bcb-10808fe39b56
-- title:
--   Amp Orb Pf
-- statement:
--   Definitions and structural lemmas for Amp Orb Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AmpOrbPf.lean

import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_2a.hex_eb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AIsL
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_cb.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothAdd
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_4a.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselNeZeroOfCyclicOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
namespace Formalism.L2.SG.AmpOrbPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
end Formalism.L2.SG.AmpOrbPf


