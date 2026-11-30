-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.Y.levi_flat_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:41:54.255232+00:00
-- url     : https://prove2.me/submissions/cfd4930b-3d8a-4f8b-aeeb-ca0e0d93ea54

import Definitions.hex_90.hex_70.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatCalc
import Definitions.hex_b9.hex_1b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLocA
import Definitions.hex_aa.hex_12.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FlatLoc
import Theorems.hex_14.hex_4f.Thm_ReciprocityTheory_L2DbarEstimates_Y_flL_inverse
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_3d.hex_d3.Thm_ReciprocityTheory_L2DbarEstimates_Y_flA_leviV_comp
import Theorems.hex_3f.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_leviV_congr
import Theorems.hex_06.hex_9b.Thm_ReciprocityTheory_L2DbarEstimates_wd_congr
import Theorems.hex_f9.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_wdb_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
section Helpers
variable {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La]
  (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ}
  {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ}
end Helpers
section Det
variable {n : ℕ}
end Det
private theorem chart_symm_eventuallyEq_of_isChart' {n : ℕ} {M : Type*} [TopologicalSpace M] {z : M → V n} {E E' : OpenPartialHomeomorph M (V n)}
    (hE : IsChart n z E) (hE' : IsChart n z E') {q : M} (hq : q ∈ E.source) (hq' : q ∈ E'.source) :
    (E.symm : V n → M) =ᶠ[𝓝 (z q)] E'.symm := by
  have h1 : z q = E q := hE hq
  have h2 : z q = E' q := hE' hq'
  have hW : IsOpen (E.source ∩ E'.source) := E.open_source.inter E'.open_source
  have hc := E.continuousAt_symm (E.map_source hq)
  rw [ContinuousAt, E.left_inv hq] at hc
  have ha : ∀ᶠ v in 𝓝 (E q), E.symm v ∈ E.source ∩ E'.source :=
    hc.eventually_mem (hW.mem_nhds ⟨hq, hq'⟩)
  have hb : E'.target ∈ 𝓝 (E q) := by
    rw [← h1, h2]
    exact E'.open_target.mem_nhds (E'.map_source hq')
  rw [h1]
  filter_upwards [ha, E.open_target.mem_nhds (E.map_source hq), hb] with v h3 h4 h5
  apply E'.injOn h3.2 (E'.map_target h5)
  rw [E'.right_inv h5, ← hE' h3.2, hE h3.1, E.right_inv h4]
private theorem d_eq_wd_comp_chart_symm' {n : ℕ} {M : Type*} [TopologicalSpace M] {z : M → V n} {E : OpenPartialHomeomorph M (V n)} (hE : IsChart n z E)
    {x : M} (hx : x ∈ E.source) (j : Fin n) (G : M → ℂ) :
    d n z j G x = wd n j (G ∘ E.symm) (z x) := by
  unfold d
  have h : ∃ e : OpenPartialHomeomorph M (V n), IsChart n z e ∧ x ∈ e.source := ⟨E, hE, hx⟩
  rw [dif_pos h]
  obtain ⟨hc, hxc⟩ := Classical.choose_spec h
  apply wd_congr
  filter_upwards [chart_symm_eventuallyEq_of_isChart' hc hE hxc hx] with v hv
  simp only [Function.comp_apply, hv]
private theorem db_eq_wdb_comp_chart_symm' {n : ℕ} {M : Type*} [TopologicalSpace M] {z : M → V n} {E : OpenPartialHomeomorph M (V n)} (hE : IsChart n z E)
    {x : M} (hx : x ∈ E.source) (j : Fin n) (G : M → ℂ) :
    db n z j G x = wdb n j (G ∘ E.symm) (z x) := by
  unfold db
  have h : ∃ e : OpenPartialHomeomorph M (V n), IsChart n z e ∧ x ∈ e.source := ⟨E, hE, hx⟩
  rw [dif_pos h]
  obtain ⟨hc, hxc⟩ := Classical.choose_spec h
  apply wdb_congr
  filter_upwards [chart_symm_eventuallyEq_of_isChart' hc hE hxc hx] with v hv
  simp only [Function.comp_apply, hv]
end
end ReciprocityTheory.L2DbarEstimates.Y
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory Filter Topology WeightedAtlas
open scoped ContDiff ENNReal Pointwise Matrix
noncomputable section
universe u
namespace ReciprocityTheory.L2DbarEstimates.Y
theorem _root_.solution {n : ℕ} {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} {La : Type*} [AddCommGroup La] (A : WeightedAtlas n Y ι La) {L : La} {N : ℕ} {w : Fin N → ι → Y → ℂ} {w0 : ι → Y → ℂ} {s : Fin n → ι → Y → ℂ} {De : MvPolynomial (Fin n) ℂ} (hD : A.D0 L w w0 s) (hF : A.Flat w0 s De) (φ : Y → ℝ) (i : ι) (x : A.Mset w0 s De)
    (hx : (x : Y) ∈ (A.chart i).source)
    (hφ : ContDiffAt ℝ ∞ (φ ∘ (A.chart i).symm) (A.chart i x)) (ξ : Fin n → ℂ) :
    A.leviAt i φ x ξ =
      (Levi n (flatStein A hD hF).z (fun y : A.Mset w0 s De => φ y) x
        (fun k => jz A w0 s i x (WithLp.toLp 2 ξ) k)).re := by

  obtain ⟨E, hxE, hfE⟩ := hF.localHomeo x
  have hE : IsChart n (flatStein A hD hF).z E := fun q _ => congrFun hfE q
  have hEx : E.symm (E x) = x := E.left_inv hxE
  have hi : ((E.symm (E x) : A.Mset w0 s De) : Y) ∈ (A.chart i).source := by
    rw [hEx]; exact hx
  obtain ⟨hG, hsrc, hJ⟩ := flL_inverse A hD hF E hE (E x) (E.map_source hxE) i hi
  rw [hEx] at hJ
  have hzx : (flatStein A hD hF).z x = E x := hE hxE
  have hL : ∀ η : Fin n → ℂ, Levi n (flatStein A hD hF).z (fun y : A.Mset w0 s De => φ y) x η =
      leviV n ((fun y : A.Mset w0 s De => ((φ y : ℝ) : ℂ)) ∘ E.symm) (E x) η := by
    intro η
    unfold Levi leviV
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [d_eq_wd_comp_chart_symm' hE hxE, hzx]
    congr 2
    apply wd_congr
    filter_upwards [E.open_target.mem_nhds (E.map_source hxE)] with v hv
    simp only [Function.comp_apply]
    rw [db_eq_wdb_comp_chart_symm' hE (E.map_target hv), hE (E.map_target hv), E.right_inv hv]
  have hU : ContDiffAt ℝ 2 (fun p => ((φ ((A.chart i).symm p) : ℝ) : ℂ))
      (A.chart i ((E.symm (E x) : A.Mset w0 s De) : Y)) := by
    rw [hEx]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hφ).of_le (by first | exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤) | decide | norm_num | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
  have hG2 : ContDiffAt ℂ 2 (fun v' => A.chart i (E.symm v' : Y)) (E x) := hG.of_le (by first | exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤) | decide | norm_num | exact_mod_cast (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤))
  have hcomp : (fun y : A.Mset w0 s De => ((φ y : ℝ) : ℂ)) ∘ E.symm =ᶠ[𝓝 (E x)]
      (fun p => ((φ ((A.chart i).symm p) : ℝ) : ℂ)) ∘ (fun v' => A.chart i (E.symm v' : Y)) := by
    filter_upwards [hsrc] with v' h
    simp only [Function.comp_apply, (A.chart i).left_inv h]
  have hJ' : fderiv ℂ (fun v' => A.chart i (E.symm v' : Y)) (E x)
      (WithLp.toLp 2 (fun k => jz A w0 s i x (WithLp.toLp 2 ξ) k)) = WithLp.toLp 2 ξ := hJ _
  rw [hL, leviV_congr hcomp, flA_leviV_comp (U := fun p => ((φ ((A.chart i).symm p) : ℝ) : ℂ))
    (G := fun v' => A.chart i (E.symm v' : Y)) (y := E x) hU hG2, hJ']
  unfold WeightedAtlas.leviAt
  simp only [hEx]
end ReciprocityTheory.L2DbarEstimates.Y
