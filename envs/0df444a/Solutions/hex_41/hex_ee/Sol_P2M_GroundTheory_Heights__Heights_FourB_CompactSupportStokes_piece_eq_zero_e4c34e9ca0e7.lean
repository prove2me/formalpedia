-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_piece_eq_zero_e4c34e9ca0e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:18.598957+00:00
-- url     : https://prove2.me/submissions/bd6bdcdd-279c-47e3-b219-dd21a2e08111

import Mathlib
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_df.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_CompactSupportStokes
import Theorems.hex_bb.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_localize_1b457a9de8ff
import Theorems.hex_67.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_FourB_CompactSupportStokes_integrableOn_term_ecea057f1f1f
import Theorems.hex_27.hex_34.Thm_ReciprocityTheory_AnForm_A_massZero_thm
import Theorems.hex_05.hex_8d.Thm_ReciprocityTheory_AnForm_M_locDensBase
import Theorems.hex_82.hex_8b.Thm_ReciprocityTheory_AnForm_M_st_isPotential_cons
import Theorems.hex_a5.hex_b1.Thm_ReciprocityTheory_AnForm_M_st_locDens_cons_eq_zero
import Theorems.hex_e2.hex_8d.Thm_ReciprocityTheory_AnForm_M_st_maDens_cons_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
open MeasureTheory Filter Topology Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff Manifold
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
theorem _root_.solution [T2Space X] (A : FinHolAtlas (e + 1) X) (χ : ChartPartition A)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (j : Fin A.n) (G : Set X)
    (hGo : IsOpen G) (hG : G ⊆ (A.chart j).source) (x0 : Fin e → X)
    (hGU : ∀ i, G ⊆ (Φ i).U (x0 i)) (w : X → ℝ) (hw : A.Smooth w)
    (hwc : IsCompact (tsupport w)) (hwG : tsupport w ⊆ G) :
    integralWith A χ (Fin.cons (LocPot.ofFun w) Φ) (fun _ => 1) = 0 := by
  have hpot := st_isPotential_cons A hw hΦ
  rw [localize A χ _ hpot j (fun _ => 1) ?hs ?hint]
  case hs =>
    intro k y hy hyj
    rw [st_locDens_cons_eq_zero A k w Φ hy (fun h => hyj (hG (hwG h))), mul_zero]
  case hint =>
    intro k
    exact integrableOn_term A χ Φ hΦ k j w hw hwc subset_rfl (Or.inr (hwG.trans hG))
  set T := (A.chart j).target with hT
  set s := (A.chart j).symm with hs
  set V := T ∩ s ⁻¹' G with hVdef
  have hVo : IsOpen V := (A.chart j).isOpen_inter_preimage_symm hGo
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (A.chart j).open_target.measurableSet
    (inter_subset_left : V ⊆ T) ?hz]
  case hz =>
    rintro y ⟨hy, hyV⟩
    have : s y ∉ tsupport w := fun h => hyV ⟨hy, hwG h⟩
    rw [st_locDens_cons_eq_zero A j w Φ hy this, mul_zero]
  set φh : Fin e → (Fin (e + 1) → ℂ) → ℝ := fun i => (Φ i).φ (x0 i) ∘ s with hφh
  set v : (Fin (e + 1) → ℂ) → ℝ := T.indicator (w ∘ s) with hv
  have hloc : ∀ y ∈ V, (fun _ : X => (1 : ℝ)) (s y) * locDens A (Fin.cons (LocPot.ofFun w) Φ) j y =
      maDens (Fin.cons v φh) y := by
    intro y hy
    have hb := locDensBase A (Fin.cons (LocPot.ofFun w) Φ) hpot j y hy.1 (Fin.cons (s y) x0) (by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [LocPot.ofFun]
      · simpa using hGU i hy.2)
    rw [one_mul, hb]
    have hev : w ∘ s =ᶠ[𝓝 y] v := by
      filter_upwards [(A.chart j).open_target.mem_nhds hy.1] with z hz
      exact (indicator_of_mem (s := T) hz _).symm
    rw [← st_maDens_cons_congr φh hev]
    congr 1
    funext i y'
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [LocPot.ofFun, hs]
    · simp [hφh, hs]
  rw [setIntegral_congr_fun hVo.measurableSet hloc]
  have hVT : V ⊆ T ∩ s ⁻¹' univ := fun y hy => ⟨hy.1, mem_univ _⟩
  have hCc : IsCompact ((A.chart j) '' tsupport w) :=
    hwc.image_of_continuousOn ((A.chart j).continuousOn.mono (hwG.trans hG))
  have hCV : (A.chart j) '' tsupport w ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(A.chart j).map_source (hG (hwG hx)), ?_⟩
    show s (A.chart j x) ∈ G
    rw [hs, (A.chart j).left_inv (hG (hwG hx))]
    exact hwG hx
  have hsupp : tsupport v ⊆ (A.chart j) '' tsupport w := by
    refine closure_minimal ?_ hCc.isClosed
    intro y hy
    have hyT : y ∈ T := by
      by_contra h
      exact hy (indicator_of_notMem h _)
    rw [Function.mem_support, hv, indicator_of_mem hyT] at hy
    exact ⟨s y, subset_tsupport _ hy, (A.chart j).right_inv hyT⟩
  have h3 : ∀ {f : X → ℝ}, A.Smooth f → ContDiffOn ℝ 3 (f ∘ s) V := fun hf =>
    ((hf j).of_le (by norm_cast)).mono hVT
  exact ReciprocityTheory.AnForm.A.massZero_thm e φh v V ⟨hVo,
    (h3 hw).congr fun y hy => indicator_of_mem hy.1 _,
    HasCompactSupport.intro' hCc hCc.isClosed (fun y hy => image_eq_zero_of_notMem_tsupport
      fun h => hy (hsupp h)),
    hsupp.trans hCV, contDiffOn_const, fun i => (((hΦ i).1 (x0 i) j).of_le (by norm_cast)).mono
      fun y hy => ⟨hy.1, hGU i hy.2⟩⟩
end GroundTheory.Heights₂.Heights.FourB.CompactSupportStokes
