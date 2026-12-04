-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.ideleSymbol_diagonal_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:31:22.36322+00:00
-- url     : https://prove2.me/submissions/9cb9b222-32e3-48e5-a21b-aaf32aec15d2

import Mathlib
import Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_b0.hex_64.Def_GroundTheory_GlobalFields_IdeleGroups_Rational
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Theorems.hex_b3.hex_a4.Thm_GroundTheory_Global_RationalSymbol_ideleSymbol_diagonal_apply_of_pow_eq_one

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
open IsDedekindDomain NumberField IdeleGroup
noncomputable section
open GroundTheory.Global.RationalSymbol
attribute [local instance] galCommGroup
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (S : Set ℕ) [IsCyclotomicExtension S ℚ L] (a : ℚˣ) :
    ideleSymbol ℚ L (diagonal ℚ a) = 1 :=
  IsCyclotomicExtension.algEquiv_eq_of_apply_eq S ℚ L fun m hm hm0 ↦ by
    obtain ⟨r, hr⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ L hm hm0
    exact ⟨r, hr, ideleSymbol_diagonal_apply_of_pow_eq_one L a hm0 hr.pow_eq_one⟩
end GroundTheory.Global.RationalSymbol
