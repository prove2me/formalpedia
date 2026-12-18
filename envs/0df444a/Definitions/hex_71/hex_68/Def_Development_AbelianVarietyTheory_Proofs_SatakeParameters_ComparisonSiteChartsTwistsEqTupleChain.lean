-- Prove2me | Definitions.hex_71.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonSiteChartsTwistsEqTupleChain
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComparisonSiteChartsTwistsEqTupleChain
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T22:51:30.674488+00:00
-- url     : https://prove2.me/theorems/716844a4-a128-5a2e-9236-dbf27c94b53d
-- title:
--   Comparison Site Charts Twists Eq Tuple Chain
-- statement:
--   Definitions and structural lemmas for Comparison Site Charts Twists Eq Tuple Chain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComparisonSiteChartsTwistsEqTupleChain.lean

import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.AgreeLv Formalism.MainNotions.G.KAat Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.Port
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Port
end GlobalTheory.Port


