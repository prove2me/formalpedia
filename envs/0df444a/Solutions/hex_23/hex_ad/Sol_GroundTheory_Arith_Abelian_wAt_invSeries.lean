-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.wAt_invSeries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:40:57.508402+00:00
-- url     : https://prove2.me/submissions/6f636e6c-8c23-4980-8361-e54eb754e140

import Mathlib
import Definitions.hex_29.hex_5d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupLaw
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Theorems.hex_b9.hex_43.Thm_GroundTheory_Arith_Abelian_zwPoly_neg_mul
import Theorems.hex_0e.hex_6e.Thm_GroundTheory_Arith_Abelian_constantCoeff_invDen
import Theorems.hex_04.hex_6c.Thm_GroundTheory_Arith_Abelian_constantCoeff_invSeries
import Theorems.hex_0b.hex_ad.Thm_GroundTheory_Arith_Abelian_wAt_X_unit
import Theorems.hex_9c.hex_7a.Thm_GroundTheory_Arith_Abelian_constantCoeff_formalW
import Theorems.hex_93.hex_97.Thm_GroundTheory_Arith_Abelian_constantCoeff_wAt
import Theorems.hex_93.hex_03.Thm_GroundTheory_Arith_Abelian_eq_of_zwPoly_eq_zero
import Theorems.hex_de.hex_0d.Thm_GroundTheory_Arith_Abelian_mul_invOfUnit_one
import Theorems.hex_ea.hex_71.Thm_GroundTheory_Arith_Abelian_zwPoly_wAt
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    wAt W (invSeries W) = -formalW W * MvPowerSeries.invOfUnit (invDen W) 1 := by
  set e := MvPowerSeries.invOfUnit (invDen W) 1 with he_def
  have he : (1 - (W.map MvPowerSeries.C).a₁ * (PowerSeries.X : PowerSeries R) -
      (W.map MvPowerSeries.C).a₃ * formalW W) * e = 1 :=
    mul_invOfUnit_one (constantCoeff_invDen W)
  have hX : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries R) = 0 :=
    PowerSeries.constantCoeff_X
  have h0 : zwPoly (W.map MvPowerSeries.C) PowerSeries.X (formalW W) = 0 := by
    have := zwPoly_wAt W hX
    rwa [wAt_X_unit] at this
  have hneg := zwPoly_neg_mul (W.map MvPowerSeries.C) he
  rw [h0, mul_zero] at hneg
  have hi := constantCoeff_invSeries W
  refine eq_of_zwPoly_eq_zero _ (zwPoly_wAt W hi) hneg ?_
  refine MvPowerSeries.isUnit_iff_constantCoeff.2 ?_
  have hw : MvPowerSeries.constantCoeff (formalW W) = 0 := constantCoeff_formalW W
  simp [hi, constantCoeff_wAt W hi, hw]
end GroundTheory.Arith.Abelian
