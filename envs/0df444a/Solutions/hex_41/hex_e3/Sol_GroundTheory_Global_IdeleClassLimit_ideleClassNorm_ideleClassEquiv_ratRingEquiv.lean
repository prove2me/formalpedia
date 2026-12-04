-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.ideleClassNorm_ideleClassEquiv_ratRingEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:15:39.843469+00:00
-- url     : https://prove2.me/submissions/d899cda4-e986-4966-a8d6-21ac6ddc94dd

import Mathlib
import Definitions.hex_bf.hex_e4.Def_GroundTheory_GlobalFields_IdeleClassGroup_NatCardTateOfIsCyclic
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_18.hex_7a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Valuation
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Theorems.hex_cb.hex_24.Thm_GroundTheory_Global_IdeleClassLimit_ideleClassEquiv_ratRingEquiv
import Theorems.hex_50.hex_52.Thm_GroundTheory_Global_ideleClassNorm_ideleClassMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (c : IdeleClassGroup ℚ) :
    ideleClassNorm ℚ rationals.1 (ideleClassEquiv ratRingEquiv c) = c := by
  rw [ideleClassEquiv_ratRingEquiv, ideleClassNorm_ideleClassMap,
    show Module.finrank ℚ rationals.1 = 1 from IntermediateField.finrank_bot, pow_one]
end GroundTheory.Global.IdeleClassLimit
