-- Prove2me | Definitions.hex_42.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfNotAntitoneInt
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfNotAntitoneInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T18:22:00.584399+00:00
-- url     : https://prove2.me/theorems/42057bbc-e7f8-51bf-99ca-e578c9504028
-- title:
--   Eq Zero Of Not Antitone Int
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Not Antitone Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfNotAntitoneInt.lean

import Mathlib
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_HasGammaX
import Definitions.hex_cc.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniFormula
import Definitions.hex_e8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MultisetProdMapProductEqProdProd
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaCellDecomposition
import Definitions.hex_73.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCellOfUnipotentIwahoriProduct
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_16.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDEqSumOfAgree
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix MeasureTheory
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.WhitTorus
end GlobalTheory.WhitTorus


