-- Prove2me | Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLawAndFixedCoordinateStabiliserLaw
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteLawAndFixedCoordinateStabiliserLaw
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:33.512097+00:00
-- url     : https://prove2.me/theorems/2ba25ad0-1496-588f-8b52-13bb7fc414ca
-- title:
--   Kernel Site Law And Fixed Coordinate Stabiliser Law
-- statement:
--   Definitions and structural lemmas for Kernel Site Law And Fixed Coordinate Stabiliser Law, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteLawAndFixedCoordinateStabiliserLaw.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_48.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IteratedFDerivConstSmulOfNe
import Definitions.hex_75.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PendTThFLtOfKapLawLt
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiExThetaGeneral
import Definitions.hex_40.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelEntryPeriodNeZeroAndLatticeLaws
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_35.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelPosBadPrimesNoConjugatePair
import Definitions.hex_9e.hex_c3.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Outright
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
namespace GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TwV


