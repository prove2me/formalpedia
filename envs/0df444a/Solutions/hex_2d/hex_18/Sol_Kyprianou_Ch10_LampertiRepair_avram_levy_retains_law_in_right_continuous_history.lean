-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.avram_levy_retains_law_in_right_continuous_history
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T12:19:37.982408+00:00
-- url     : https://prove2.me/submissions/f45c6dae-cee8-4103-8de4-c0a4980b9c16

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
open AvramDividend.Classical

private theorem preserve {Ω A : Type*} [MeasurableSpace Ω] [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] [HasOuterApproxClosed A]
    (P : Measure Ω) (Q : Measure A) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (Z : ℕ → Ω → A) (z : Ω → A) (hZ : ∀ n, Measurable (Z n)) (hz : Measurable z)
    (hLaw : ∀ n, P.map (Z n) = Q)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (𝓝 (z w))) :
    P.map z = Q := by
  let R (n : ℕ) : ProbabilityMeasure A :=
    ⟨P.map (Z n), Measure.isProbabilityMeasure_map (hZ n).aemeasurable⟩
  let L : ProbabilityMeasure A := ⟨P.map z, Measure.isProbabilityMeasure_map hz.aemeasurable⟩
  let U : ProbabilityMeasure A := ⟨Q, inferInstance⟩
  have he (n : ℕ) : R n = U := ProbabilityMeasure.toMeasure_injective (hLaw n)
  have hc : Tendsto R atTop (𝓝 U) := by
    simpa only [show R = fun _ => U from funext he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => U) atTop (𝓝 U))
  have hl : Tendsto R atTop (𝓝 L) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    change Tendsto (fun n => ∫ y, f y ∂P.map (Z n)) atTop (𝓝 (∫ y, f y ∂P.map z))
    simp_rw [integral_map (hZ _).aemeasurable f.continuous.aestronglyMeasurable]
    rw [integral_map hz.aemeasurable f.continuous.aestronglyMeasurable]
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n
      exact (f.continuous.measurable.comp (hZ n)).aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Eventually.of_forall (fun w => f.norm_coe_le_norm (Z n w))
    · filter_upwards [hLim] with w hw
      exact f.continuous.continuousAt.tendsto.comp hw
  exact congrArg (fun a : ProbabilityMeasure A => (a : Measure A)) (tendsto_nhds_unique hl hc)
private theorem avramRightHistoryJointIncrement
    {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (L : SpectrallyNegativeLevy P F)
    (s u : ℝ≥0) (A : Set Ω) (hA : MeasurableSet[F.rightCont s] A) :
    P.map (fun w => (A.indicator (fun _ : Ω => (1 : ℝ)) w,L.X (s+u) w - L.X s w)) =
      (P.map (A.indicator (fun _ : Ω => (1 : ℝ)))).prod (P.map (L.X u)) := by
  letI := L.isProbability
  let i := A.indicator (fun _ : Ω => (1 : ℝ))
  have hi : Measurable i := measurable_const.indicator (F.rightCont.le s _ hA)
  have hX (r : ℝ≥0) : Measurable (L.X r) := (L.adapted r).mono (F.le r) le_rfl
  have K (r : ℝ≥0) (hr : s < r) :
      P.map (fun w => (i w,L.X (r+u) w - L.X r w)) = (P.map i).prod (P.map (L.X u)) := by
    have hAr : MeasurableSet[F r] A := by
      exact (show F.rightCont s ≤ F r from (F.rightCont_eq s).le.trans (iInf₂_le r hr)) _ hA
    have hir : Measurable[F r] i := measurable_const.indicator hAr
    let V := fun w => L.X (r+u) w - L.X r w
    have hv : Measurable V := (hX (r+u)).sub (hX r)
    have hI : IndepFun i V P := indep_of_indep_of_le_left
      (L.indepIncrements r (r+u) (by simp)).symm (measurable_iff_comap_le.1 hir)
    have hL : P.map V = P.map (L.X u) := by
      simpa only [add_tsub_cancel_left] using (L.stationaryIncrements r (r+u) (by simp)).map_eq
    rw [← hL]
    exact hI.map_prod_eq_prod_map_map hi.aemeasurable hv.aemeasurable
  have hfr : ∃ᶠ r : ℝ≥0 in 𝓝[>] s, s < r :=
    Eventually.frequently (eventually_nhdsWithin_of_forall (fun _ h => h))
  obtain ⟨g, hgT, hg⟩ := exists_seq_forall_of_frequently hfr
  let Q := (P.map i).prod (P.map (L.X u))
  haveI : IsProbabilityMeasure (P.map i) := Measure.isProbabilityMeasure_map hi.aemeasurable
  haveI : IsProbabilityMeasure (P.map (L.X u)) := Measure.isProbabilityMeasure_map (hX u).aemeasurable
  haveI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((P.map i).prod (P.map (L.X u))))
  apply preserve P Q (fun n w => (i w,L.X (g n+u) w-L.X (g n) w))
  · intro n
    exact hi.prodMk ((hX _).sub (hX _))
  · exact hi.prodMk ((hX _).sub (hX _))
  · exact fun n => K (g n) (hg n)
  · apply Eventually.of_forall
    intro w
    have h1 : Tendsto g atTop (𝓝[≥] s) := hgT.mono_right (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h2 : Tendsto (fun n => g n + u) atTop (𝓝[≥] (s+u)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(tendsto_nhdsWithin_iff.mp hgT).1.add tendsto_const_nhds,
        Eventually.of_forall (fun n => add_le_add (hg n).le (le_refl u))⟩
    exact tendsto_const_nhds.prodMk_nhds
      (((show Tendsto (fun r => L.X r w) (𝓝[≥] (s+u)) (𝓝 (L.X (s+u) w))
        from L.rightCont w (s+u)).comp h2).sub
        ((show Tendsto (fun r => L.X r w) (𝓝[≥] s) (𝓝 (L.X s w))
          from L.rightCont w s).comp h1))

theorem solution {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} (L : SpectrallyNegativeLevy P F)
    : ∃ L' : SpectrallyNegativeLevy P F.rightCont,
      L'.X = L.X ∧ L'.c = L.c ∧ L'.σ = L.σ ∧ L'.ν = L.ν := by
  letI := L.isProbability
  have hX (r : ℝ≥0) : Measurable (L.X r) := (L.adapted r).mono (F.le r) le_rfl
  have hInd (s t : ℝ≥0) (hst : s ≤ t) :
      Indep (MeasurableSpace.comap (fun w => L.X t w - L.X s w) inferInstance)
        (F.rightCont s) P := by
    let V := fun w => L.X t w - L.X s w
    have hV : Measurable V := (hX t).sub (hX s)
    apply (indep_iff_forall_indepSet P).2
    intro B A hB hA
    obtain ⟨C,hC,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
    let I := A.indicator (fun _ : Ω => (1 : ℝ))
    have hAm : MeasurableSet A := F.rightCont.le s _ hA
    have hI : Measurable I := measurable_const.indicator hAm
    have hVlaw : P.map V = P.map (L.X (t-s)) := (L.stationaryIncrements s t hst).map_eq
    have hJ : P.map (fun w => (I w,V w)) = (P.map I).prod (P.map V) := by
      rw [hVlaw]
      simpa only [I,V,add_tsub_cancel_of_le hst] using avramRightHistoryJointIncrement L s (t-s) A hA
    have hE : I ⁻¹' ({1} : Set ℝ) = A := by
      ext w
      by_cases hw : w ∈ A <;> simp [I,hw]
    have hJ' := congrArg (fun M : Measure (ℝ × ℝ) => M (({1} : Set ℝ) ×ˢ C)) hJ
    rw [Measure.map_apply (hI.prodMk hV) ((measurableSet_singleton _).prod hC), Measure.prod_prod,
      Measure.map_apply hI (measurableSet_singleton _), Measure.map_apply hV hC, hE] at hJ'
    change IndepSet (V ⁻¹' C) A P
    refine (indepSet_iff_measure_inter_eq_mul (hV hC) hAm P).2 ?_
    rw [inter_comm, mul_comm]
    have hpre :
        (fun w => (I w,V w)) ⁻¹' (({1} : Set ℝ) ×ˢ C) = A ∩ V ⁻¹' C := by
      rw [← hE]
      rfl
    rwa [hpre] at hJ' 
  let L' : SpectrallyNegativeLevy P F.rightCont := {
    X := L.X
    c := L.c
    σ := L.σ
    ν := L.ν
    isProbability := L.isProbability
    σ_nonneg := L.σ_nonneg
    ν_Ici := L.ν_Ici
    ν_integrable := L.ν_integrable
    X_zero := L.X_zero
    rightCont := L.rightCont
    leftLim := L.leftLim
    noPosJumps := L.noPosJumps
    adapted := fun t => (L.adapted t).mono ((F.le_rightCont) t) le_rfl
    indepIncrements := hInd
    stationaryIncrements := L.stationaryIncrements
    laplace := L.laplace }
  exact ⟨L',rfl,rfl,rfl,rfl⟩
