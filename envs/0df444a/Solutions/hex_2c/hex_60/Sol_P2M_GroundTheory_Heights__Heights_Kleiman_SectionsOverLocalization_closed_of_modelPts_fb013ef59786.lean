-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_closed_of_modelPts_fb013ef59786
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:11:50.569397+00:00
-- url     : https://prove2.me/submissions/c119da4b-a181-4b68-b9ec-93246faeb6a7

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_f9.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_locIn_5d7e69861a7c
import Theorems.hex_14.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_adjoin_d9f5ea381584
import Theorems.hex_e6.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_chartRingOver_oneBlock_21e268054f42
import Theorems.hex_fd.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_not_mem_of_sum_eq_one_3a0e52149014
import Theorems.hex_7b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_sum_mul_eq_of_sum_e606139d866f
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_b3.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_a2be6766052d
import Theorems.hex_85.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_graphRing_inr_c9ec6578aa00
import Theorems.hex_a2.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_graph_inverse_6789f0eec251
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_e4.hex_57.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphRing_between_eed39202e4e4
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_81.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_prod_graph_0ffb398eefa9
import Theorems.hex_e4.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_span_graphGens_eq_a5403f41f6d5
import Theorems.hex_a5.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_pow_sub_25f1e2a30df9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (Q : Kleiman.LineBundle S x) (n : ℤ) {m : ℕ} (s : Fin m → Ω)
    (hgen : IsGraphGen Q n s) {r : ℕ} (x' : Fin (r + 1) → Ω)
    (hgo : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.GeneratesOver S (graphVec x s) (graphDeg n) x')
    (hpts : IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') =
      IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x))
    (j : Fin (r + 1)) (hj : x' j ≠ 0) :
    Kleiman.ampleRing Q.toSubSystem 1 (x' j) ⊆ Kleiman.ampleBase (S := S) x' j := by
  intro z hz
  have hBeq : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') (fun _ => j) = Kleiman.ampleBase (S := S) x' j := by
    rw [chartRingOver_oneBlock_eq_adjoin]
    rfl
  rw [← hBeq]
  apply mem_of_forall_locIn
  intro q hq
  have hmem : IndefiniteRowSideFullHecke.Kleiman2.locIn _ q ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) := by
    rw [← hpts]
    exact ⟨fun _ => j, fun _ => hj, q, hq, rfl⟩
  obtain ⟨c, hc, p, hp, hpeq⟩ := hmem
  obtain ⟨i, rfl⟩ : ∃ i, c = fun _ => i := ⟨c (), funext fun _ => rfl⟩
  have hi : x i ≠ 0 := hc ()
  rw [hpeq]
  have hA : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i) =
      Kleiman.chartRing S x (Kleiman.singleChart hi) := chartRingOver_oneBlock x (fun _ => i) hi
  obtain ⟨w, hw, hsum⟩ := exists_graph_inverse Q n s hgen hi
  obtain ⟨c', hc'⟩ := exists_not_mem_of_sum_eq_one p (fun _ => (1 : Ω)) (fun k => x i ^ (-n) * s k * w k)
    (fun _ => Subalgebra.one_mem _) (fun k => hw k k) (by simpa using hsum)
  have hsc' : s c' ≠ 0 := fun h0 => coe_ne_zero_of_not_mem_ideal hc' (by simp [h0])
  obtain ⟨-, hle⟩ := graphRing_between hi n s w hw hsc' c'
  have hgr : ∀ g ∈ graphRing S x s i c', g ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn _ p := by
    intro g hg
    obtain ⟨M, hM⟩ := hle hg
    have hpow : (⟨x i ^ (-n) * s c' * w c', hw c' c'⟩ : chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)) ^ M ∉ p :=
      fun h' => hc' (hp.mem_of_pow_mem _ h')
    have h0 := coe_ne_zero_of_not_mem_ideal hpow
    rw [mem_locIn_iff]
    refine ⟨⟨_, hM⟩, _, hpow, ?_⟩
    simp only [SubmonoidClass.coe_pow] at h0 ⊢
    rw [mul_div_cancel_left₀ g h0]
  have hxl : ∀ l, x' l / x' j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn _ p := fun l => by
    rw [← hpeq]
    exact le_locInV _ q (div_mem_chartRingOver_oneBlock x' j l)
  obtain ⟨u, hu, husum⟩ := hgo (graphChart i c') (by rintro (⟨⟩ | ⟨⟩); exacts [hi, hsc'])
  rw [prod_graph, graphDeg_inl, graphDeg_inr, neg_neg] at husum
  have hσ' := sum_mul_eq_of_sum hi hsc' husum
  have hσ : x i ^ (-n) * s c' / x' j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn _ p := by
    rw [← hσ', Finset.sum_div]
    exact Subring.sum_mem _ fun l _ => by
      rw [mul_div_assoc]
      exact Subring.mul_mem _ (hgr _ (hu l)) (hxl l)
  have hQ : ∀ t ∈ Q.sub (Kleiman.singleChart hi), t / x' j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn _ p := by
    intro t ht
    rw [← span_graphGens_eq Q n s hgen hi] at ht
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp ht
    rw [Finset.sum_div]
    refine Subring.sum_mem _ fun b _ => ?_
    have e2 : a b • (x i ^ (-n) * s b) / x' j = a b * (s b / s c') * (x i ^ (-n) * s c' / x' j) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      field_simp
    rw [e2]
    refine Subring.mul_mem _ (Subring.mul_mem _ (le_locInV _ p ?_) (hgr _ (div_mem_graphRing_inr x s i c' b))) hσ
    rw [hA]
    exact (a b).2
  have hpowQ : ∀ e : ℕ, ∀ t ∈ Q.sub (Kleiman.singleChart hi) ^ e,
      t / x' j ^ e ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)) p := by
    intro e
    induction e with
    | zero =>
      intro t ht
      rw [pow_zero] at ht
      obtain ⟨a, rfl⟩ := Submodule.mem_one.mp ht
      rw [pow_zero, div_one]
      refine le_locInV _ p ?_
      rw [hA]
      exact a.2
    | succ e ih =>
      intro t ht
      rw [pow_succ] at ht
      refine Submodule.mul_induction_on
        (C := fun t => t / x' j ^ (e + 1) ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn (chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i)) p)
        ht ?_ ?_
      · intro a ha b hb
        rw [pow_succ, ← div_mul_div_comm]
        exact Subring.mul_mem _ (ih a ha) (hQ b hb)
      · intro a b ha hb
        rw [add_div]
        exact Subring.add_mem _ ha hb
  obtain ⟨e, he⟩ := Set.mem_iInter.mp hz (Kleiman.singleChart hi)
  rw [one_mul, Kleiman.SubSystem.pow_sub] at he
  have h3 := hpowQ e _ he
  rwa [mul_div_assoc, div_self (pow_ne_zero _ hj), mul_one] at h3
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
