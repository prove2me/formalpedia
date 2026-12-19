-- Prove2me | Definitions.hex_57.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_UnitaryGaloisFamilies_RecSpehQuotT
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_UnitaryGaloisFamilies_RecSpehQuotT
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T02:43:22.294153+00:00
-- url     : https://prove2.me/theorems/579478ad-3be1-5647-961c-939b16d77a96
-- title:
--   Rec Speh Quot T
-- statement:
--   Definitions and structural lemmas for Rec Speh Quot T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/AutomorphyLifting/UnitaryGaloisFamilies/RecSpehQuotT.lean

import Definitions.hex_67.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_AutomorphyLifting_UnitaryGaloisFamilies_IrrCaseT
import Definitions.hex_95.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_TotalReciprocity
import Definitions.hex_d2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLanglandsSpehProduct
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSegmentsLanglands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Af UpperTheory.V.Af.Gu UpperTheory.V.Z.Win UpperTheory.V.Z.Win.Gu
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open GlobalTheory.CuspRep GlobalTheory.DefiniteBC UpperTheory.Zero.LLC
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


