-- Prove2me | Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
-- name    : GroundTheory_GlobalFields_GlobalReciprocity_Layers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:16:59.29148+00:00
-- url     : https://prove2.me/theorems/8577b603-83c1-5f04-a37f-53c1713e9753
-- title:
--   Layers
-- statement:
--   Definitions and structural lemmas for Layers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/Layers.lean

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Theorems.hex_6e.hex_06.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_diagonal_eq_one_of_le_sup
import Theorems.hex_02.hex_c5.Thm_GroundTheory_Global_Cyclotomic_zhatField_le_maxCyclotomic
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
theorem range_diagonal_le_ker_ideleSymbol_of_le_sup_zhatField [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]
    (hL : L.1 ≤ K.1 ⊔ zhatField) : (diagonal K.1).range ≤ (ideleSymbol K.1 L.1).ker := by
  rintro _ ⟨a, rfl⟩
  exact ideleSymbol_diagonal_eq_one_of_le_sup K L
    (hL.trans (sup_le_sup_left zhatField_le_maxCyclotomic _)) a
end IdeleClassLimit
end
end GroundTheory.Global


