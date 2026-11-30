-- Prove2me | Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_Rational
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:37:49.925751+00:00
-- url     : https://prove2.me/theorems/498fd4fb-4583-541c-9967-17f0d32705b3
-- title:
--   Rational
-- statement:
--   Definitions and structural lemmas for Rational, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Rational.lean

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Definitions.hex_c7.hex_e9.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalCyclotomic
import Theorems.hex_c7.hex_ec.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_isMulCommutative
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open IsDedekindDomain NumberField IdeleGroup IntermediateField
open scoped GroundTheory.LocalField.Abstract
noncomputable section
namespace RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
attribute [local instance] galCommGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
section Unit
def unitAt (y : RationalIdeles.positiveSubgroup) (v : HeightOneSpectrum (𝓞 ℚ)) :
    ℤ_[prime v]ˣ :=
  Units.map ((Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toAlgEquiv.toRingEquiv :
    v.adicCompletionIntegers ℚ →* ℤ_[prime v]) ((RationalIdeles.positiveSubgroupEquiv y).2 v)
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
end Unit
instance (m : ℕ) [NeZero m] :
    IsMulCommutative (rootsOfUnityField m ≃ₐ[ℚ] rootsOfUnityField m) :=
  IsCyclotomicExtension.isMulCommutative {m} ℚ _
theorem rootsOfUnityField_le_maxCyclotomic (m : ℕ) [NeZero m] :
    rootsOfUnityField m ≤ maxCyclotomic :=
  adjoin_le_iff.2 fun _ hx ↦ subset_adjoin ℚ _ ⟨m, Nat.pos_of_neZero m, hx⟩
end RationalSymbol
end
end GroundTheory.Global


