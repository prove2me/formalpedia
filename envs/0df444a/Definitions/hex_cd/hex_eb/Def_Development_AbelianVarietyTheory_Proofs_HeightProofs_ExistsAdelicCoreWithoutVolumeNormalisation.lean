-- Prove2me | Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdelicCoreWithoutVolumeNormalisation
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdelicCoreWithoutVolumeNormalisation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:56.924043+00:00
-- url     : https://prove2.me/theorems/cdeb0444-48a1-59eb-8675-249b96644db9
-- title:
--   Exists Adelic Core Without Volume Normalisation
-- statement:
--   Definitions and structural lemmas for Exists Adelic Core Without Volume Normalisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdelicCoreWithoutVolumeNormalisation.lean

import Mathlib
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_NormComparisonConstants
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_fb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HeckeCharacterFamilyConductor
import Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PeterssonSquareIntegrableDefiniteOfLawsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FinalJoin2
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.CompRat GlobalTheory.Member
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.FinalJoin2


