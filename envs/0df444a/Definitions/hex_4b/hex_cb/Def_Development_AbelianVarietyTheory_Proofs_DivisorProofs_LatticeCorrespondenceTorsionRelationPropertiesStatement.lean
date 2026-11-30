-- Prove2me | Definitions.hex_4b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCorrespondenceTorsionRelationPropertiesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCorrespondenceTorsionRelationPropertiesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:32:31.510208+00:00
-- url     : https://prove2.me/theorems/4bcbe9aa-e407-4461-9f16-68a8dcac8785
-- title:
--   Lattice Correspondence Torsion Relation Properties Statement
-- statement:
--   Definitions and structural lemmas for Lattice Correspondence Torsion Relation Properties Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCorrespondenceTorsionRelationPropertiesStatement.lean

import Mathlib
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCorrespondenceTorsionRelationProperties
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open NumberField GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory.CMVal GlobalTheory.HeckeGal
open ModularForm (E₄ E₆)


