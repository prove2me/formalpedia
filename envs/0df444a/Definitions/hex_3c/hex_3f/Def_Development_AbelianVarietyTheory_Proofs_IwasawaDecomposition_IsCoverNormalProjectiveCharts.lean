-- Prove2me | Definitions.hex_3c.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoverNormalProjectiveCharts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoverNormalProjectiveCharts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:30:19.577792+00:00
-- url     : https://prove2.me/theorems/3c3f7721-f611-5def-966c-9781453afe4d
-- title:
--   Is Cover Normal Projective Charts
-- statement:
--   Definitions and structural lemmas for Is Cover Normal Projective Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsCoverNormalProjectiveCharts.lean

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_88.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalClosure
import Definitions.hex_5a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPluckerFlagEmbeddingOfProjectiveBaseStatement
import Definitions.hex_6b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagCellsGlueLocallyClosedPluckerProductStatement
import Definitions.hex_f7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompactNormalNoetherianOfFlagCellCoverStatement
import Definitions.hex_b5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreimageIUnionOpensEqRangeFlagCellsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
namespace GlobalTheory.FlagModel
end GlobalTheory.FlagModel


