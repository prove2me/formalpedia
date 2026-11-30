-- Prove2me | Definitions.hex_60.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinpolyIrreducibleLocalEmbeddingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinpolyIrreducibleLocalEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:48:14.313616+00:00
-- url     : https://prove2.me/theorems/600b0b92-d795-5cb5-938b-a18f0d2035fb
-- title:
--   Minpoly Irreducible Local Embedding Statement
-- statement:
--   Definitions and structural lemmas for Minpoly Irreducible Local Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinpolyIrreducibleLocalEmbeddingStatement.lean

import Mathlib
import Definitions.hex_44.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinpolyIrreducibleLocalEmbedding
import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_7e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DecompositionGroupLocalGaloisIsoStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory TensorProduct Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocDict
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


