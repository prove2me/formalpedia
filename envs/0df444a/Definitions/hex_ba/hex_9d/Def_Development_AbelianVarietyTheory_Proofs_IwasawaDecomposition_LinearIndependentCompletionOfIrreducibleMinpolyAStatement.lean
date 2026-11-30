-- Prove2me | Definitions.hex_ba.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentCompletionOfIrreducibleMinpolyAStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentCompletionOfIrreducibleMinpolyAStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:14:40.136549+00:00
-- url     : https://prove2.me/theorems/ba9d9d47-8ba3-5d61-8e8d-4ff6e5b1dbcb
-- title:
--   Linear Independent Completion Of Irreducible Minpoly AStatement
-- statement:
--   Definitions and structural lemmas for Linear Independent Completion Of Irreducible Minpoly AStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LinearIndependentCompletionOfIrreducibleMinpolyAStatement.lean

import Mathlib
import Definitions.hex_5e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentCompletionOfIrreducibleMinpolyA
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


