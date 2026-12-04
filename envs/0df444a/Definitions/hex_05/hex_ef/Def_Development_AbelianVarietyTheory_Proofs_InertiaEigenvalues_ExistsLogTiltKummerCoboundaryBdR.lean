-- Prove2me | Definitions.hex_05.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLogTiltKummerCoboundaryBdR
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLogTiltKummerCoboundaryBdR
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:27:23.072474+00:00
-- url     : https://prove2.me/theorems/05ef7d77-03cd-58e4-92ce-3d13435240c5
-- title:
--   Exists Log Tilt Kummer Coboundary Bd R
-- statement:
--   Definitions and structural lemmas for Exists Log Tilt Kummer Coboundary Bd R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLogTiltKummerCoboundaryBdR.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LMulBeta
import Definitions.hex_1d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerPEqSpanBetaStatement
import Definitions.hex_31.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLogOnePlusKerThetaDeRhamPlusStatement
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisLogTeichmullerRatioEqAddKummerStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.MemLoc GlobalTheory.Pst.StLat GlobalTheory.Pst.NoLog
open scoped Formalism.Per
namespace GlobalTheory.PMon
end GlobalTheory.PMon


