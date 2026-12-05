-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_gou_actual_affine_shift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:35:05.17441+00:00
-- url     : https://prove2.me/submissions/4e3f3a45-fb6a-46cf-b15d-475a644c3253

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_ae.hex_37.Thm_Kyprianou_Ch08_StageB_ou_measurable_raw_path_ito_functional
import Theorems.hex_38.hex_6f.Thm_Kyprianou_Ch08_StageB_actualGOUIntegralPathwiseRepresentationV1
import Theorems.hex_f3.hex_4b.Thm_Kyprianou_Ch08_StageB_ou_deterministic_affine_path_shift
import Theorems.hex_1b.hex_cb.Thm_Kyprianou_Ch08_StageB_gouExponentialPathCorrectionCadlagV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GOUInput Ω P)
    (s t : ℝ≥0) (hst : s ≤ t) (y : ℝ) :
    let r := M.meanReversion
    let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
    let K := fun f : ℝ≥0 → ℝ =>
      c * limUnder atTop (fun n => gouItoApprox (fun u (_ : Unit) => f u) r n (t-s) ())
    Measurable K ∧
      (∀ᵐ w ∂P, K (fun u => M.driver.X u w) = c*M.stochasticIntegral (t-s) w) ∧
      (∀ᵐ w ∂P, GOUPath M y t w =
        c*GOUPath M y s w + K (fun u => M.driver.X (s+u) w - M.driver.X s w)) := by
  let r := M.meanReversion
  let Δ : ℝ≥0 := t-s
  let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
  let J := fun (b : ℝ≥0) (f : ℝ≥0 → ℝ) =>
    limUnder atTop (fun n => gouItoApprox (fun u (_ : Unit) => f u) r n b ())
  have hJ b := Kyprianou.Ch08.StageB.ou_measurable_raw_path_ito_functional
    r M.positiveMeanReversion b
  have hRep := Kyprianou.Ch08.StageB.actualGOUIntegralPathwiseRepresentationV1 Ω P M
  change Measurable (fun f => c*J Δ f) ∧ _ ∧ _
  refine ⟨measurable_const.mul (hJ Δ).1, ?_, ?_⟩
  · filter_upwards [M.driver.levy.cadlag_ae,hRep] with w hw hR
    have h0 := congrFun M.driver.levy.start_zero w
    exact congrArg (c*·) (((hJ Δ).2 (fun u => M.driver.X u w) hw h0).trans (hR Δ).symm)
  · filter_upwards [M.driver.levy.cadlag_ae,hRep] with w hw hR
    let f := fun u : ℝ≥0 => M.driver.X u w
    let g := fun u : ℝ≥0 => f (s+u)-f s
    have h0 : f 0 = 0 := congrFun M.driver.levy.start_zero w
    have hG0 : g 0 = 0 := by simp [g]
    have hCad : IsCadlag g := by
      intro u
      have hCont : Continuous (fun v : ℝ≥0 => s+v) := continuous_const.add continuous_id
      refine ⟨((hw (s+u)).1.comp hCont.continuousWithinAt
        (fun v hv => by
          change s+u ≤ s+v
          simpa only [add_comm] using add_le_add_left hv s)).sub_const (f s), ?_⟩
      obtain ⟨l, hl⟩ := (hw (s+u)).2
      refine ⟨l-f s, (hl.comp ?_).sub_const (f s)⟩
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with v hv
        change s+v < s+u
        simpa only [add_comm] using add_lt_add_left hv s
    have hΔ : (Δ:ℝ) = (t:ℝ)-(s:ℝ) := NNReal.coe_sub hst
    have hΔ' : s+Δ = t := add_tsub_cancel_of_le hst
    have hJg := (hJ Δ).2 g hCad hG0
    change J Δ g = Real.exp (r*(Δ:ℝ))*(f (s+Δ)-f s) -
      ∫ u in (0:ℝ)..(Δ:ℝ), r*Real.exp (r*(u.toNNReal:ℝ))*g u.toNNReal at hJg
    have hJs' := hR s
    have hJt' := hR t
    let F := fun u : ℝ => f u.toNNReal
    have hWi := (Kyprianou.Ch08.StageB.gouExponentialPathCorrectionCadlagV1 f hw r).1
    have hW (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
        IntervalIntegrable (fun u => r*Real.exp (r*u)*F u) volume a b := by
      apply (hWi a b).congr_uIoo
      intro u hu
      rw [uIoo_of_le hab] at hu
      have hh : 0 ≤ u := ha.trans hu.1.le
      change r*Real.exp (r*(u.toNNReal:ℝ))*f u.toNNReal =
        r*Real.exp (r*u)*f u.toNNReal
      rw [Real.coe_toNNReal _ hh]
    have hSt : (s:ℝ) ≤ (t:ℝ) := NNReal.coe_le_coe.mpr hst
    have hA := Kyprianou.Ch08.StageB.ou_deterministic_affine_path_shift F y r s t hSt
      (hW 0 s le_rfl s.coe_nonneg) (hW s t s.coe_nonneg hSt)
    have hW' (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
        (∫ u in a..b, r*Real.exp (r*(u.toNNReal:ℝ))*f u.toNNReal) =
        ∫ u in a..b, r*Real.exp (r*u)*F u := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro u hu
      change r*Real.exp (r*(u.toNNReal:ℝ))*f u.toNNReal =
        r*Real.exp (r*u)*f u.toNNReal
      rw [Real.coe_toNNReal _ (ha.trans hu.1)]
    have hWg :
        (∫ u in (0:ℝ)..(Δ:ℝ), r*Real.exp (r*(u.toNNReal:ℝ))*g u.toNNReal) =
        ∫ u in (0:ℝ)..(Δ:ℝ), r*Real.exp (r*u)*(F ((s:ℝ)+u)-F s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le Δ.coe_nonneg]
      intro u hu
      change r*Real.exp (r*(u.toNNReal:ℝ))*(f (s+u.toNNReal)-f s) =
        r*Real.exp (r*u)*(f (((s:ℝ)+u).toNNReal)-f ((s:ℝ).toNNReal))
      rw [Real.coe_toNNReal _ hu.1, Real.toNNReal_add s.coe_nonneg hu.1,Real.toNNReal_coe]
    rw [hW' 0 s le_rfl s.coe_nonneg] at hJs'
    rw [hW' 0 t le_rfl t.coe_nonneg] at hJt'
    rw [hWg, hΔ', hΔ] at hJg
    change GOUPath M y t w = c*GOUPath M y s w + c*J Δ g
    unfold GOUPath
    rw [hJt', hJs', hJg]
    simpa only [F, Real.toNNReal_coe, c,r] using hA
