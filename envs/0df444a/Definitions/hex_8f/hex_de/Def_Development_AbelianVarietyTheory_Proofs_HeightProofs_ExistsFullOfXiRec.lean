-- Prove2me | Definitions.hex_8f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullOfXiRec
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullOfXiRec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:20.799868+00:00
-- url     : https://prove2.me/theorems/8fde9cf8-1201-5d90-b5a4-1c74c8b70e19
-- title:
--   Exists Full Of Xi Rec
-- statement:
--   Definitions and structural lemmas for Exists Full Of Xi Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsFullOfXiRec.lean

import Mathlib
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
import Definitions.hex_02.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullXi
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFullDataExtension
import Definitions.hex_c2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsShortSeriesTwistCharOfTwistingIdeleCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FinalJoin2.FullExt
end GlobalTheory.FinalJoin2.FullExt


