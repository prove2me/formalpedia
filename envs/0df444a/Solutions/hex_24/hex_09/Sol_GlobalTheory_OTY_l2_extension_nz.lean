-- Prove2me | solution 1 for GlobalTheory.OTY.l2_extension_nz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:12:33.961079+00:00
-- url     : https://prove2.me/submissions/55323d00-d10c-4620-b56e-b8f9489cc949

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_82.hex_f0.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatNullB
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_41.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionAcrossDenseNonvanishing
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_OTY_nz_coeff_diff
import Theorems.hex_98.hex_59.Thm_P2M_GlobalTheory_OTY_nz_coeff_ne_iff__9474fc55560c
import Theorems.hex_bd.hex_c9.Thm_GlobalTheory_OTY_nz_loc
import Theorems.hex_04.hex_d5.Thm_GlobalTheory_OTY_nz_sub_closure
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open GlobalTheory GlobalTheory.OTY
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y Set
open scoped ENNReal ContDiff
noncomputable section
variable {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {Λ : La} {τ : ι → Y → ℂ}
namespace GlobalTheory.OTY
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (Λ la : La) (τ F : ι → Y → ℂ), A.IsSec Λ τ → Dense (nz A τ) → A.IsSecOn la (nz A τ) F → ∫⁻ y in nz A τ, ENNReal.ofReal (A.nsq la F y) ∂A.mu < ⊤ → ∃ G : ι → Y → ℂ, A.IsSec la G ∧ ∀ i y, y ∈ nz A τ → y ∈ (A.chart i).source → G i y = F i y := by
  intro n Y _ _ _ _ _ ι La _ A Λ la τ F hτ hdense hFs hfin
  have hloc : ∀ y, ∃ U ∈ 𝓝 y, ∫⁻ x in U ∩ nz A τ, ENNReal.ofReal (A.nsq la F x) ∂A.mu < ⊤ :=
    fun y => ⟨univ, univ_mem, by simpa using hfin⟩
  have hex : ∀ i, ∀ v ∈ (A.chart i).target, ∃ r > 0, Metric.ball v r ⊆ (A.chart i).target ∧
      ∃ U : V n → ℂ, DifferentiableOn ℂ U (Metric.ball v r) ∧
        EqOn U (F i ∘ (A.chart i).symm)
          (Metric.ball v r \ {u | (τ i ∘ (A.chart i).symm) u = 0}) := by
    intro i v hv
    obtain ⟨r, hr, hBt, hfin'⟩ := nz_loc A hτ hFs hloc i hv
    have hu : DifferentiableOn ℂ (F i ∘ (A.chart i).symm)
        (Metric.ball v r \ {u | (τ i ∘ (A.chart i).symm) u = 0}) :=
      (hFs.1 i).mono fun u (hu : u ∈ Metric.ball v r \ {u | (τ i ∘ (A.chart i).symm) u = 0}) =>
        ⟨hBt hu.1, (nz_coeff_ne_iff' A hτ (hBt hu.1)).1 hu.2⟩
    obtain ⟨U, hU, hUeq⟩ := ReciprocityTheory.L2DbarEstimates.ext n v r (τ i ∘ (A.chart i).symm)
      (F i ∘ (A.chart i).symm) ((nz_coeff_diff A hτ i).mono hBt) hu hfin'
    exact ⟨r, hr, hBt, U, hU, hUeq⟩
  choose! R hR hRt U hU hUeq using hex
  have hagree : ∀ i, ∀ v ∈ (A.chart i).target,
      EqOn (fun u => U i u u) (U i v) (Metric.ball v (R i v)) := by
    intro i v hv u hu
    have hut := hRt i v hv hu
    have hO : IsOpen (Metric.ball v (R i v) ∩ Metric.ball u (R i u)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hOt : Metric.ball v (R i v) ∩ Metric.ball u (R i u) ⊆ (A.chart i).target :=
      inter_subset_left.trans (hRt i v hv)
    have key := Set.EqOn.of_subset_closure
      (s := (Metric.ball v (R i v) ∩ Metric.ball u (R i u)) ∩
        {x | (τ i ∘ (A.chart i).symm) x ≠ 0})
      (f := U i v) (g := U i u) ?_ ((hU i v hv).continuousOn.mono inter_subset_left)
      ((hU i u hut).continuousOn.mono inter_subset_right) inter_subset_left
      (nz_sub_closure A hτ hdense i hO hOt)
    · exact (key ⟨hu, Metric.mem_ball_self (hR i u hut)⟩).symm
    · intro x hx
      rw [hUeq i v hv ⟨hx.1.1, hx.2⟩, hUeq i u hut ⟨hx.1.2, hx.2⟩]
  have hGcd : ∀ i, DifferentiableOn ℂ (fun u => U i u u) (A.chart i).target := by
    intro i v hv
    have hev : (fun u => U i u u) =ᶠ[𝓝 v] U i v :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds v (hR i v hv)) (hagree i v hv)
    exact (((hU i v hv).differentiableAt (Metric.ball_mem_nhds v (hR i v hv))).congr_of_eventuallyEq
      hev).differentiableWithinAt
  have hGcF : ∀ i, ∀ v ∈ (A.chart i).target, (A.chart i).symm v ∈ nz A τ →
      U i v v = F i ((A.chart i).symm v) := by
    intro i v hv hM
    exact hUeq i v hv ⟨Metric.mem_ball_self (hR i v hv), (nz_coeff_ne_iff' A hτ hv).2 hM⟩
  have hGF : ∀ i y, y ∈ nz A τ → y ∈ (A.chart i).source →
      U i (A.chart i y) (A.chart i y) = F i y := by
    intro i y hyM hys
    rw [hGcF i _ ((A.chart i).map_source hys) (by rw [(A.chart i).left_inv hys]; exact hyM),
      (A.chart i).left_inv hys]
  refine ⟨fun i y => U i (A.chart i y) (A.chart i y), ⟨fun i => ?_, ?_⟩, hGF⟩
  · refine ((hGcd i).mono inter_subset_left).congr fun u hu => ?_
    simp [(A.chart i).right_inv hu.1]
  · intro i j y _ hyi hyj
    have hcont : ∀ k, ContinuousOn (fun y => U k (A.chart k y) (A.chart k y)) (A.chart k).source :=
      fun k => (hGcd k).continuousOn.comp (A.chart k).continuousOn
        fun x hx => (A.chart k).map_source hx
    have hgc : ContinuousOn (A.g la i j) ((A.chart i).source ∩ (A.chart j).source) := by
      refine ((A.holo_g la i j).continuousOn.comp ((A.chart i).continuousOn.mono inter_subset_left)
        fun x hx => ?_).congr fun x hx => ?_
      · show A.chart i x ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source
        refine ⟨(A.chart i).map_source hx.1, ?_⟩
        show (A.chart i).symm (A.chart i x) ∈ (A.chart j).source
        rw [(A.chart i).left_inv hx.1]; exact hx.2
      · simp [(A.chart i).left_inv hx.1]
    have hO : IsOpen ((A.chart i).source ∩ (A.chart j).source) :=
      (A.chart i).open_source.inter (A.chart j).open_source
    refine Set.EqOn.of_subset_closure
      (s := ((A.chart i).source ∩ (A.chart j).source) ∩ nz A τ)
      (f := fun y => U i (A.chart i y) (A.chart i y))
      (g := fun y => A.g la i j y * U j (A.chart j y) (A.chart j y)) ?_
      ((hcont i).mono inter_subset_left) (hgc.mul ((hcont j).mono inter_subset_right))
      inter_subset_left (hdense.open_subset_closure_inter hO) ⟨hyi, hyj⟩
    intro x hx
    simp only
    rw [hGF i x hx.2 hx.1.1, hGF j x hx.2 hx.1.2]
    exact hFs.2 i j x hx.2 hx.1.1 hx.1.2
end GlobalTheory.OTY
