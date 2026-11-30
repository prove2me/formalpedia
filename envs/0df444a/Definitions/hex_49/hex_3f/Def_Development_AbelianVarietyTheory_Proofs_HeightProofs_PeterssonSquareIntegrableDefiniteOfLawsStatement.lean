-- Prove2me | Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PeterssonSquareIntegrableDefiniteOfLawsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_PeterssonSquareIntegrableDefiniteOfLawsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:08:02.509148+00:00
-- url     : https://prove2.me/theorems/493fb23f-8e65-5601-ac8a-9a1a632cc709
-- title:
--   Petersson Square Integrable Definite Of Laws Statement
-- statement:
--   Definitions and structural lemmas for Petersson Square Integrable Definite Of Laws Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/PeterssonSquareIntegrableDefiniteOfLawsStatement.lean

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PeterssonSquareIntegrableDefiniteOfLaws
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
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


