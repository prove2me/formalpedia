-- Prove2me | solution 1 for Noba2021.section6
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:10:38.081329+00:00
-- url     : https://prove2.me/submissions/0e74bca7-7d93-45c2-83c2-e82ad6cbd326

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_6e.Thm_Noba2021_Bridges_negationPreservesLeanLevyProcess
import Theorems.hex_69.hex_12.Thm_Noba2021_Bridges_comapRealNegationInvariant
import Mathlib
import Theorems.hex_7a.hex_1e.Thm_Noba2021_Bridges_dualExitTransform
import Theorems.hex_56.hex_ab.Thm_Noba2021_Bridges_exitRegularFromC1
import Theorems.hex_ab.hex_d9.Thm_Noba2021_Bridges_finiteStrictPositiveJumpExitC1
import Theorems.hex_12.hex_6e.Thm_Noba2021_Bridges_zeroPositiveJumpExitC1

open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem reflectedNobaModelForSectionSix {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ N : Model P F, (∀ t ω,N.X t ω = -M.X t ω) ∧ N.γ = -M.γ ∧ N.σ2=M.σ2 ∧
      N.ν=M.ν.map (fun z : ℝ => -z) ∧ (BV N ↔ BV M) ∧ (Base M → Base N) := by
  let X (t : ℝ≥0) (ω : Ω) := -M.X t ω
  let f (z : ℝ) := -z
  let ν := M.ν.map f
  have hf : Measurable f := measurable_neg
  have hν0 : ν {0}=0 := by
    rw [Measure.map_apply hf (measurableSet_singleton _)]
    simpa [f] using M.triplet.1
  have hν2 : (∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν)<⊤ := by
    rw [lintegral_map (by fun_prop) hf]
    simpa [f] using M.triplet.2.1
  have hExp (ξ : ℝ) : Measurable (fun z : ℝ => Complex.exp (Complex.I *((ξ*z:ℝ):ℂ))-1-
        (if |z|<1 then Complex.I*((ξ*z:ℝ):ℂ) else 0)) := by
    have H : Measurable (fun z : ℝ => Complex.I*((ξ*z:ℝ):ℂ)) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id))
    exact ((Complex.continuous_exp.measurable.comp H).sub measurable_const).sub
      (H.ite (measurableSet_lt measurable_abs measurable_const) measurable_const)
  have hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X (-M.γ) M.σ2 ν := by
    refine ⟨hν0,hν2,?_,?_⟩
    · intro ξ
      have H := M.triplet.2.2.1 (-ξ)
      apply (integrable_map_measure (hExp ξ).aestronglyMeasurable hf.aemeasurable).2
      simpa only [Function.comp_def,f,mul_neg,neg_mul,abs_neg] using H
    · intro t ξ
      have H := M.triplet.2.2.2 t (-ξ)
      rw [integral_map hf.aemeasurable (hExp ξ).aestronglyMeasurable]
      simpa only [X,f,neg_mul,mul_neg,abs_neg,neg_sq] using H
  have hNat : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F := by
    intro t
    rw [M.natural t]
    unfold PerfCorrMSQ.natFiltr
    simp only [X,Noba2021.Bridges.comapRealNegationInvariant]
  let N : Model P F :=
    { X := X
      γ := -M.γ
      σ2 := M.σ2
      ν := ν
      levy := Noba2021.Bridges.negationPreservesLeanLevyProcess P M.X M.levy
      adapted := fun t => (M.adapted t).neg
      triplet := hTrip
      natural := hNat
      rightContinuous := M.rightContinuous }
  refine ⟨N,fun _ _ => rfl,rfl,rfl,rfl,?_,?_⟩
  · have H : (∫⁻ z in {z : ℝ | |z|<1}, ENNReal.ofReal |z| ∂ν) =
        ∫⁻ z in {z : ℝ | |z|<1}, ENNReal.ofReal |z| ∂M.ν := by
      let S := {z : ℝ | |z|<1}
      have hS : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
      change (∫⁻ z in S, ENNReal.ofReal |z| ∂ν)=∫⁻ z in S, ENNReal.ofReal |z| ∂M.ν
      rw [← lintegral_indicator hS,← lintegral_indicator hS]
      rw [lintegral_map (measurable_abs.ennreal_ofReal.indicator hS) hf]
      apply lintegral_congr
      intro z
      by_cases hz : z∈S
      · have hn : f z∈S := by simpa [S,f] using hz
        rw [indicator_of_mem hz,indicator_of_mem hn]
        simp [f]
      · have hn : f z∉S := by simpa [S,f] using hz
        rw [indicator_of_notMem hz,indicator_of_notMem hn]
    change (M.σ2=0 ∧ (∫⁻ z in {z : ℝ | |z|<1}, ENNReal.ofReal |z| ∂ν)<⊤) ↔ _
    rw [H]
    rfl
  · intro hM
    unfold Base Nonmonotone at hM ⊢
    refine ⟨⟨?_,?_⟩,hM.2.neg⟩
    · intro hN
      exact hM.1.2 (hN.mono (fun _ h => by simpa [N,X] using h.neg))
    · intro hN
      exact hM.1.1 (hN.mono (fun _ h => by simpa [N,X] using h.neg))

open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem exitRegularOfPositiveFiniteSideForSectionSix {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0<q) (hbv : ¬ BV M)
    (hfinite : M.ν (Ioi 0)<⊤ ∨ M.ν (Iio 0)<⊤)
    (hPos : ∀ N : Model P F, Base N → ¬ BV N → N.ν (Ioi 0)<⊤ →
      ∀ a>0, ContDiffOn ℝ 1 (phiUp N q a) (Ioo 0 a) ∧
        ContDiffOn ℝ 1 (phiDown N q a) (Ioo 0 a)) :
    ∀ a>0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
      ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q := by
  have H : ∀ a>0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
      ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) := by
    rcases hfinite with hp|hn
    · exact hPos M hM hbv hp
    · obtain ⟨N,hX,_,_,hν,hV,hBN⟩ := reflectedNobaModelForSectionSix M
      have hN : N.ν (Ioi 0)<⊤ := by
        rw [hν,Measure.map_apply measurable_neg measurableSet_Ioi]
        have he : (fun z : ℝ => -z) ⁻¹' Ioi (0:ℝ)=Iio 0 := by ext z; simp
        rwa [he]
      intro a ha
      obtain ⟨hu,hd⟩ := hPos N (hBN hM) (fun h => hbv (hV.mp h)) hN a ha
      let g (x : ℝ) := a-x
      have hg : ContDiff ℝ 1 g := contDiff_const.sub contDiff_id
      have hgS : MapsTo g (Ioo 0 a) (Ioo 0 a) := by
        intro x hx
        exact ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
      have hD (x : ℝ) := Noba2021.Bridges.dualExitTransform M N hX q a x
      exact ⟨(hd.comp hg.contDiffOn hgS).congr (fun x _ => (hD x).2.symm),
        (hu.comp hg.contDiffOn hgS).congr (fun x _ => (hD x).1.symm)⟩
  have hReg := Noba2021.Bridges.exitRegularFromC1 M q H
  exact fun a ha => ⟨(H a ha).1,(H a ha).2,hReg⟩

open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q)
    (hbv : ¬ BV M) (hfinite : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤) :
    ∀ a > 0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧
      ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q := by
  apply exitRegularOfPositiveFiniteSideForSectionSix P F M hM q hq hbv hfinite
  intro N _ hN hfin a ha
  rcases eq_or_lt_of_le (zero_le : 0 ≤ N.ν (Ioi 0)) with hz | hp
  · exact Noba2021.Bridges.zeroPositiveJumpExitC1 N q a hq ha hN hz.symm
  · exact Noba2021.Bridges.finiteStrictPositiveJumpExitC1 N q a hq ha hN hfin hp
