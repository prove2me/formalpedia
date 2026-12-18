-- Prove2me | Definitions.hex_bc.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesDataBelowLastStep
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteSeriesDataBelowLastStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:53:22.30749+00:00
-- url     : https://prove2.me/theorems/bc0e32be-83b6-5854-9a6e-48df4e26a211
-- title:
--   Kernel Site Series Data Below Last Step
-- statement:
--   Definitions and structural lemmas for Kernel Site Series Data Below Last Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteSeriesDataBelowLastStep.lean

import Mathlib
import Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingY
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassC0PrimeNotExceptional
import Definitions.hex_2e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LamPosGOfLamPos
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitDetFrameMatrixOfCharts
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasesCarryWittLatticesStatement
import Definitions.hex_9a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFiniteDataLevelPosBadPrimeFactorsStatement
import Definitions.hex_e5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteResidueCharNotMemBadPrimesStatement
import Definitions.hex_98.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteBaseDatumIntegralOffBadPrimesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.KerInert GlobalTheory.TwV
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TwV
end GlobalTheory.TwV
end


