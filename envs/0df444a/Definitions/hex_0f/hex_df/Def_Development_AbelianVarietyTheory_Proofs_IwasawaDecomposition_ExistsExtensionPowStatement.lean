-- Prove2me | Definitions.hex_0f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtensionPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtensionPowStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:11:20.73344+00:00
-- url     : https://prove2.me/theorems/0fdf7210-8b36-5698-aa97-f8f69fa767a0
-- title:
--   Exists Extension Pow Statement
-- statement:
--   Definitions and structural lemmas for Exists Extension Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsExtensionPowStatement.lean

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExtensionPow
import Mathlib
import Definitions.hex_d0.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasNormGroups
import Definitions.hex_71.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChevalleyUnits_44a913e24a17d21a
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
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


