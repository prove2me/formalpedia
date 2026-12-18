-- Prove2me | Definitions.hex_e4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteLabelsWithStepZeroClassMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteLabelsWithStepZeroClassMapStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:16:21.340473+00:00
-- url     : https://prove2.me/theorems/e49ea6fc-4ea5-5ba5-be27-66d722684952
-- title:
--   Site Labels With Step Zero Class Map Statement
-- statement:
--   Definitions and structural lemmas for Site Labels With Step Zero Class Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SiteLabelsWithStepZeroClassMapStatement.lean

import Mathlib
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteLabelsWithStepZeroClassMap
import Definitions.hex_83.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JointCmpEmbeddingYAlt
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_48.hex_72.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_GramLevelZeroEqReindex
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StabilisesColumnBaseLatticeIffFirstFactor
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


