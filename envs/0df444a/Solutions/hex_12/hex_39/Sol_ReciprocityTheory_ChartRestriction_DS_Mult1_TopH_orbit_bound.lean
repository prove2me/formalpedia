-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.TopH.orbit_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:04.584789+00:00
-- url     : https://prove2.me/submissions/ae8355cc-c473-4616-b9e6-f52db1deaf0e

import Definitions.hex_e4.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HpkMulVecMulVec
import Definitions.hex_a6.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_SigIntIntegrable
import Theorems.hex_b3.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_C_nonneg
import Theorems.hex_d7.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_KH_pos
import Theorems.hex_a9.hex_40.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_inv_le
import Theorems.hex_4b.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_le_inv
import Theorems.hex_29.hex_58.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_mul_le
import Theorems.hex_6d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_nonneg
import Theorems.hex_c3.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gN_pos
import Theorems.hex_6a.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_inv_mem
import Theorems.hex_ae.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul
import Theorems.hex_9e.hex_ff.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_gv_mul_inv
import Theorems.hex_e5.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_rpow_neg_le
import Theorems.hex_c1.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_inner
import Theorems.hex_3c.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopH_sig_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
theorem _root_.solution (X : SigData k r) (ha0 : 0 ≤ X.a) {x y : Mat k r} (hx : x ∈ GV k r) (hy : y ∈ GV k r) :
    ‖⟪X.σ y X.w, X.σ x X.w⟫_ℂ‖ ≤ X.Cw * ((KH k r ^ 2 * gN x) ^ X.a * gN y ^ (-X.a)) := by
  have hyx : y⁻¹ * x ∈ GV k r := gv_mul (gv_inv_mem hy) hx
  rw [sig_inner X hy, ← ContinuousLinearMap.comp_apply, ← sig_mul X (gv_inv_mem hy) hx]
  have h1 : gN y ≤ (KH k r ^ 2 * gN x) * gN (y⁻¹ * x) := by
    calc gN y ≤ KH k r * gN y⁻¹ := gN_le_inv hy
      _ = KH k r * gN (y⁻¹ * x * x⁻¹) := by rw [Matrix.mul_assoc, gv_mul_inv hx, Matrix.mul_one]
      _ ≤ KH k r * (gN (y⁻¹ * x) * gN x⁻¹) := mul_le_mul_of_nonneg_left (gN_mul_le _ _) KH_pos.le
      _ ≤ KH k r * (gN (y⁻¹ * x) * (KH k r * gN x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gN_inv_le hx) (gN_nonneg _)) KH_pos.le
      _ = _ := by unfold KH; ring
  calc ‖⟪X.w, X.σ (y⁻¹ * x) X.w⟫_ℂ‖ ≤ X.Cw * gN (y⁻¹ * x) ^ (-X.a) := X.dec _ hyx
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (rpow_neg_le (gN_pos hy) (mul_pos (pow_pos KH_pos 2) (gN_pos hx)) ha0 h1)
        (C_nonneg X.dec)
end ReciprocityTheory.ChartRestriction.DS.Mult1.TopH
