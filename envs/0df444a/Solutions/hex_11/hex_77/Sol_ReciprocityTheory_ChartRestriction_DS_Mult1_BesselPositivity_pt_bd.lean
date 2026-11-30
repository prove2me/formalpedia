-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.pt_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:17.364736+00:00
-- url     : https://prove2.me/submissions/970cca62-035c-49c6-99a7-0d859da831dc

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_34.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_AB_pos
import Theorems.hex_e1.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_pair_bd
import Theorems.hex_2f.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mulS_mem
import Theorems.hex_84.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_norm_Kf
import Theorems.hex_c0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_sP_mem
import Theorems.hex_9d.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_nonneg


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) {g : Mat k r}
    (hg : g ∈ GV k r) {p : Mt k r × Mt k r} (hp : p ∈ SS D.z) :
    ‖c (g * sP p)‖ * ‖c g‖ * ‖Kf D ξ p‖ ≤
      (C ^ 2 * ‖ξ‖ ^ 2 * (cc k r)⁻¹ ^ (-(a / 2))) * (gN g ^ (-(a / 2)) * gN (sP p) ^ (-(a / 2))) := by
  have ha : 0 ≤ a := by linarith [hc.a0, AB_pos (k := k) (r := r)]
  have hs := sP_mem H.cg hp
  have hgs := mulS_mem D H hg hp
  have b1 := hc.bd _ hgs
  have b2 := hc.bd _ hg
  have b3 := norm_Kf D hp ξ
  have b4 := pair_bd H.gl hg hs hgs ha
  have hA : 0 ≤ C * gN (g * sP p) ^ (-a) := mul_nonneg hc.C0 (Real.rpow_nonneg (ConjugateNormInequalities.gN_nonneg _) _)
  have hB : 0 ≤ C * gN g ^ (-a) := mul_nonneg hc.C0 (Real.rpow_nonneg (ConjugateNormInequalities.gN_nonneg _) _)
  calc ‖c (g * sP p)‖ * ‖c g‖ * ‖Kf D ξ p‖
      ≤ (C * gN (g * sP p) ^ (-a)) * (C * gN g ^ (-a)) * ‖ξ‖ ^ 2 :=
        mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) hA) b3 (norm_nonneg _) (mul_nonneg hA hB)
    _ = C ^ 2 * ‖ξ‖ ^ 2 * (gN (g * sP p) ^ (-a) * gN g ^ (-a)) := by ring
    _ ≤ C ^ 2 * ‖ξ‖ ^ 2 * ((cc k r)⁻¹ ^ (-(a / 2)) * (gN (sP p) ^ (-(a / 2)) * gN g ^ (-(a / 2)))) :=
        mul_le_mul_of_nonneg_left b4 (by positivity)
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
