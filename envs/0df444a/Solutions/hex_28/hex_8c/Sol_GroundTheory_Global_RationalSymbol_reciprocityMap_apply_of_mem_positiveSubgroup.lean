-- Prove2me | solution 1 for GroundTheory.Global.RationalSymbol.reciprocityMap_apply_of_mem_positiveSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:27:38.252932+00:00
-- url     : https://prove2.me/submissions/26466e00-363d-486d-94c2-226e91103c5b

import Mathlib
import Definitions.hex_22.hex_49.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalDiagonal
import Definitions.hex_c7.hex_e9.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalCyclotomic
import Definitions.hex_49.hex_8f.Def_GroundTheory_GlobalFields_NormResidueSymbol_Rational
import Theorems.hex_9a.hex_c3.Thm_GroundTheory_Global_RationalSymbol_toPadicInt_unitPart_mk
import Theorems.hex_6b.hex_66.Thm_GroundTheory_Global_Cyclotomic_toZModPow_toPadicInt
import Theorems.hex_12.hex_3b.Thm_GroundTheory_Global_RationalSymbol_cycCharacter_reciprocityMap
import Theorems.hex_e2.hex_dc.Thm_GroundTheory_Global_RationalSymbol_cycCharacter_spec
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
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup IntermediateField
open scoped GroundTheory.LocalField.Abstract
noncomputable section
open GroundTheory.Global.RationalSymbol
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract
attribute [local instance] galCommGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
namespace GroundTheory.Global.RationalSymbol
theorem _root_.solution (y : RationalIdeles.positiveSubgroup)
    (v₀ : HeightOneSpectrum (𝓞 ℚ)) {n : ℕ} {ζ : maxCyclotomic} (hζ : ζ ^ (prime v₀ ^ n) = 1) :
    reciprocityMap (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ)) ζ =
      ζ ^ (PadicInt.toZModPow n (((unitAt y v₀)⁻¹ : ℤ_[prime v₀]ˣ) : ℤ_[prime v₀])).val := by
  rw [cycCharacter_spec _ (primePowPNat (prime v₀) n) hζ, cycCharacter_reciprocityMap,
    ← toZModPow_toPadicInt]
  have h' : Units.map (toPadicInt (prime v₀)).toMonoidHom
      (unitPart (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ))) = unitAt y v₀ :=
    Units.ext (toPadicInt_unitPart_mk y v₀)
  have h'' : toPadicInt (prime v₀)
      (((unitPart (IdeleClassGroup.mk ℚ (y : IdeleGroup ℚ)))⁻¹ : ℤ̂ˣ) : ℤ̂) =
        (((unitAt y v₀)⁻¹ : ℤ_[prime v₀]ˣ) : ℤ_[prime v₀]) := by
    rw [← h', Units.coe_map_inv]
    rfl
  rw [h'']
  rfl
end GroundTheory.Global.RationalSymbol
