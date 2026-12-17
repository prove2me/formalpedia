-- Prove2me | Definitions.hex_17.hex_82.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_BergmanKernelThinPartEstimate
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_BergmanKernelThinPartEstimate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:09.235962+00:00
-- url     : https://prove2.me/theorems/1782a449-aab5-5a78-8f14-904670dcf2d5
-- title:
--   Bergman Kernel Thin Part Estimate
-- statement:
--   Definitions and structural lemmas for Bergman Kernel Thin Part Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/BergmanKernelThinPartEstimate.lean

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_33.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameExponentialVolumeLarge
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_95.hex_91.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CardMulSuccLeTwoMulNcol
import Definitions.hex_94.hex_ca.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsConstantTwistOfThinDivisor
import Definitions.hex_76.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameExponentialVolumeLargeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
namespace GlobalTheory.ThinBerg
open MeasureTheory
open scoped ENNReal
end GlobalTheory.ThinBerg
namespace GlobalTheory.ThinBerg
open MeasureTheory
end GlobalTheory.ThinBerg
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.CovHt
end


