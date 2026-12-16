-- Prove2me | Definitions.hex_56.hex_62.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringLowDefectBound
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_CoveringLowDefectBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:50:32.556717+00:00
-- url     : https://prove2.me/theorems/5662c493-d66f-5c75-b6ff-3419524fa22d
-- title:
--   Covering Low Defect Bound
-- statement:
--   Definitions and structural lemmas for Covering Low Defect Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/CoveringLowDefectBound.lean

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_d9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchor
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_64.hex_88.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_DefectBoundOfConnected
import Definitions.hex_f2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDefinitionFromAnchorStatement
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
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.DefPt GlobalTheory.FlatLine
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CovTop.DefLow
end GlobalTheory.CovTop.DefLow
end
end
section
open GlobalTheory.CovTop GlobalTheory.BigTop
end


