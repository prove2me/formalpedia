-- Prove2me | Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UMatMulLoc
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UMatMulLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T19:15:08.261093+00:00
-- url     : https://prove2.me/theorems/85855524-1e4b-54c5-a6f7-0b7ecf05300b
-- title:
--   UMat Mul Loc
-- statement:
--   Definitions and structural lemmas for UMat Mul Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UMatMulLoc.lean

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_28.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EquivPf
import Definitions.hex_23.hex_57.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AmpRelAtPt
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_65.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CellRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StabInv
open Formalism.QuantumDeterminants PI.AmpRootCommon PI.AmpRelAtPt
variable {k r : ℕ}
end GlobalTheory.StabInv
namespace GlobalTheory.StabInv
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf.WuDec Formalism.L2.SG.Pf.EquivPf Formalism.L2.SG.Pf.Choice
end GlobalTheory.StabInv


