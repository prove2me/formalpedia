-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_wAt_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:33.966983+00:00
-- url     : https://prove2.me/submissions/8d3ecc8b-27a8-4514-b114-c725afc89567

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_58.hex_4a.Thm_GroundTheory_Arith_Abelian_coeff_subst_X
import Theorems.hex_f1.hex_02.Thm_GroundTheory_Arith_Abelian_degree_fin_two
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
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (i : Fin 2) :
    (2 : ℕ∞) ≤ MvPowerSeries.order (wAt W (MvPowerSeries.X i : MvPowerSeries (Fin 2) R)) := by
  refine MvPowerSeries.nat_le_order fun d hd => ?_
  have hd2 : d.degree < 2 := by exact_mod_cast hd
  rw [wAt, coeff_subst_X]
  split_ifs with h
  · have : d i ≤ d.degree := by
      rw [degree_fin_two]; fin_cases i <;> simp
    rw [formalW, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rfl
end GroundTheory.Arith.Abelian
