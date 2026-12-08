-- Prove2me | Definitions.hex_c9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOnLocalizedModel
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleOnLocalizedModel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T17:35:22.325015+00:00
-- url     : https://prove2.me/theorems/c9926ce1-1508-5e85-b1b1-3d7711a72ff3
-- title:
--   Ample On Localized Model
-- statement:
--   Definitions and structural lemmas for Ample On Localized Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AmpleOnLocalizedModel.lean

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_1e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericEmbeddingLocalizedModelStatement
import Definitions.hex_95.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmplePointsLocalizedModelStatement
import Definitions.hex_b0.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalSectionFlatPreimmersionStatement
import Definitions.hex_40.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSectionsFlatMonomorphismStatement
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MorphismToLocalizedModelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Models GlobalTheory.TorRef
namespace GlobalTheory.DomFine
end GlobalTheory.DomFine


