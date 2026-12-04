-- Prove2me | Definitions.hex_71.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedFormsCommensurableOfUStableInjective
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedFormsCommensurableOfUStableInjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:47:17.197548+00:00
-- url     : https://prove2.me/theorems/711164a5-a18b-521d-b198-e8491a412b1e
-- title:
--   Ramified Forms Commensurable Of UStable Injective
-- statement:
--   Definitions and structural lemmas for Ramified Forms Commensurable Of UStable Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RamifiedFormsCommensurableOfUStableInjective.lean

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IndexAtLevelIffOuterClausesAnd
import Definitions.hex_2c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulMemOfSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
namespace GlobalTheory.LevelCommensurable
end GlobalTheory.LevelCommensurable


