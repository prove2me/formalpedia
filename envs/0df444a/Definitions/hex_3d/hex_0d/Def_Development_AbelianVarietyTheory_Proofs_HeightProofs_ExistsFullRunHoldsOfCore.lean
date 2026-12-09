-- Prove2me | Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullRunHoldsOfCore
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullRunHoldsOfCore
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T19:00:16.401502+00:00
-- url     : https://prove2.me/theorems/3d0db6e0-3d47-5463-92fe-f26b0c32cf03
-- title:
--   Exists Full Run Holds Of Core
-- statement:
--   Definitions and structural lemmas for Exists Full Run Holds Of Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullRunHoldsOfCore.lean

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_13.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsTopOfCore
import Definitions.hex_59.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsThresholdRunHoldsStatement
import Definitions.hex_bc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ParametersOkOfLawsStatement
import Definitions.hex_c0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinalJoin2
end GlobalTheory.FinalJoin2


