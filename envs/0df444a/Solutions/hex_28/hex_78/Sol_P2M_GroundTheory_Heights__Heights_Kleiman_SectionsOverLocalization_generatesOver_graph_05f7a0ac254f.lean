-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_generatesOver_graph_05f7a0ac254f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:37:38.165698+00:00
-- url     : https://prove2.me/submissions/3bddf71e-9274-468e-b1f7-59eb157c9589

import Mathlib
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_ae.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingFiniteSt
import Definitions.hex_03.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsAmpleByFiniteMapOfFinite
import Theorems.hex_8f.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pow_sub_iff_graph_3c139aa34853
import Theorems.hex_f8.hex_85.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_pow_graphDeg_exp_941c7880ed8a
import Theorems.hex_7a.hex_30.Thm_GroundTheory_Arith_Toric_LowerBound_pow
import Theorems.hex_4d.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_graphRing_c35bfa382e4a
import Theorems.hex_85.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
import Theorems.hex_22.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_eta_34f82f9271e8
import Theorems.hex_81.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) (hgen : IsGraphGen Q n s)
    (D : Kleiman.AmpleData S x Q) : GeneratesOver S (graphVec x s) (D.m • graphDeg n) D.h := by
  intro c hc
  obtain ⟨i, j, rfl⟩ : ∃ (i : Fin (N + 1)) (j : Fin m), c = graphChart i j :=
    ⟨c (Sum.inl ()), c (Sum.inr ()), graphChart_eta c⟩
  have hi : x i ≠ 0 := hc (Sum.inl ())
  have hj : s j ≠ 0 := hc (Sum.inr ())
  have hone : x i ^ (-n) * s j * (x i ^ n * (s j)⁻¹) = 1 := by
    rw [zpow_neg]
    field_simp
  have hy : (x i ^ (-n) * s j) ^ D.m ∈ (Q.pow D.m).sub (Kleiman.singleChart hi) := by
    refine (mem_pow_sub_iff_graph Q n s hgen hi D.m _).mpr fun j' hj' => ?_
    rw [← mul_pow]
    have : x i ^ (-n) * s j * (x i ^ n * (s j')⁻¹) = s j / s j' := by
      rw [zpow_neg]
      field_simp
    rw [this]
    exact Subalgebra.pow_mem _ (div_mem_graphRing_inr x s i j' j) _
  rw [← D.generates (Kleiman.singleChart hi)] at hy
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  refine ⟨fun l => a l, fun l => chartRing_le_graphRing x s hi j (a l).2, ?_⟩
  rw [prod_graph, pow_graphDeg_exp]
  calc ∑ l, (a l : Ω) * (D.h l * (x i ^ n * (s j)⁻¹) ^ D.m)
      = (∑ l, a l • D.h l) * (x i ^ n * (s j)⁻¹) ^ D.m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    _ = 1 := by rw [ha, ← mul_pow, hone, one_pow]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
