-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.rootsOfUnityField_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:12:11.437252+00:00
-- url     : https://prove2.me/submissions/06f68e20-2b2b-4704-9dd3-1894f1eedc70

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_08.hex_c3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_mono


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
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (m n : ℕ+) :
    rootsOfUnityField m ≤ rootsOfUnityField (m * n : ℕ+) :=
  adjoin.mono ℚ _ _ fun x (hx : x ^ (m : ℕ) = 1) ↦ by
    change x ^ ((m * n : ℕ+) : ℕ) = 1
    rw [PNat.mul_coe, pow_mul, hx, one_pow]
end GroundTheory.Global.CyclotomicSymbol
