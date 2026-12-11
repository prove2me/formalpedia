-- Prove2me | solution 1 for Mata2024.Bridges.finiteControlledGeneratorLedgerFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.990143+00:00
-- url     : https://prove2.me/submissions/ffce65dc-3f95-4656-86c0-bc2c31c6d8a5

import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_aa.hex_c7.Thm_Mata2024_Bridges_expectedDiscountedControlledGridFromUnitMoment
import Theorems.hex_4e.hex_d7.Thm_Noba2021_Bridges_leftGridExpectedOccupationLimit
import Theorems.hex_b9.hex_5c.Thm_Noba2021_Bridges_rightGridExpectedCashConverges
import Theorems.hex_3e.hex_67.Thm_Noba2021_Bridges_boundedUniformGridErrorVanishes
import Theorems.hex_4c.hex_73.Thm_Noba2021_Bridges_controlledLedgerLimitIdentity
import Theorems.hex_34.hex_47.Thm_Noba2021_Bridges_lipschitzAdditiveTransition
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (q x β : ℝ) (hq : 0≤q) (π : Policy Ω) (hπ : Admissible M q x π)
    (w g : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hg : Continuous g)
    (A T : ℝ≥0) (hT : 0<T)
    (hA : ∀ᵐ ω ∂P, ∀ t, reserve M x π t ω∈Icc 0 (A:ℝ))
    (hL : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0≤π.L 0 ω ∧
       ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t)
    (hR : ∀ᵐ ω ∂P, Monotone (fun t => π.R t ω) ∧ 0≤π.R 0 ω ∧
       ∀ t, ContinuousWithinAt (fun s => π.R s ω) (Ici t) t)
    (hPath : ∀ᵐ ω ∂P,
      let Y (s : ℝ) := reserve M x π (Real.toNNReal s) ω
      (∀ s, ContinuousWithinAt Y (Ici s) s) ∧
      (∀ s, ∃ l : ℝ, Tendsto Y (𝓝[<] s) (𝓝 l)))
    (B : ℝ → ℝ) (hB : ∀ t, 0≤B t) (hBt : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 0))
    (hApprox : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ y∈Icc (0:ℝ) (A:ℝ),
       |Real.exp (-q*t)*(∫ z,w (y+M.X (Real.toNNReal t) z) ∂P)-w y-t*g y|≤t*B t)
    (C : ℝ) :
    let U := reserve M x π
    let δ (n : ℕ) := T/((n:ℝ≥0)+1)
    let t (n i : ℕ) := (i:ℝ≥0)*δ n
    let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    (Tendsto (fun n => ∑ i ∈ Finset.range (n+1), Real.exp (-q*(t n (i+1):ℝ)) *
      ∫ ω, let y := U (t n (i+1)) ω
           let l := π.L (t n (i+1)) ω-π.L (t n i) ω
           let r := π.R (t n (i+1)) ω-π.R (t n i) ω
           w y-w (y+l-r)+l-β*r ∂P) atTop (𝓝 C)) →
    Real.exp (-q*(T:ℝ))*(∫ ω,w (U T ω) ∂P)-(∫ ω,w (U 0 ω) ∂P)
      + (V π.L-(∫ ω,π.L 0 ω ∂P))-β*(V π.R-(∫ ω,π.R 0 ω ∂P)) =
      (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ), Real.exp (-q*s)*g (U (Real.toNNReal s) ω) ∂volume ∂P)+C := by
  dsimp only
  intro hC
  let U := reserve M x π
  let δ (n : ℕ) := T/((n:ℝ≥0)+1)
  let t (n i : ℕ) := (i:ℝ≥0)*δ n
  let b (n i : ℕ) := Real.exp (-q*(t n i:ℝ))
  have hδ (n : ℕ) : 0<δ n := by unfold δ; positivity
  have hδR (n : ℕ) : (δ n:ℝ)=(T:ℝ)/((n:ℝ)+1) := by simp [δ]
  have hT' : (0:ℝ)<(T:ℝ) := NNReal.coe_pos.mpr hT
  have hEnd (n : ℕ) : t n (n+1)=T := by
    have H : ((n:ℝ≥0)+1)≠0 := by positivity
    unfold t δ
    push_cast
    field_simp [H]
  have hδt : Tendsto (fun n => (δ n:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n => NNReal.coe_pos.mpr (hδ n))⟩
    have H := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
    simpa [hδR,div_eq_mul_inv,mul_assoc] using H
  have hApprox' := hδt.eventually hApprox
  have hin (t : ℝ≥0) := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment M hM q x hq π hπ t
  have hU (s : ℝ≥0) : Measurable (U s) :=
    (((measurable_const.add (M.adapted s)).sub (hπ.1.1 s)).add (hπ.1.2.1 s)).mono (F.le s) le_rfl
  have hFree (d s : ℝ≥0) : Integrable (fun ω => ∫ z,w (U s ω+M.X d z) ∂P) P := by
    have h := Noba2021.Bridges.lipschitzAdditiveTransition P (M.X d)
      (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM d) w L hw
    let v (y : ℝ) := ∫ z,w (y+M.X d z) ∂P
    have hv (y : ℝ) : |v y|≤|v 0|+(L:ℝ)*|y| := by
      have hh := h.2.dist_le_mul y 0
      change dist (v y) (v 0)≤_ at hh
      simp only [Real.dist_eq,sub_zero] at hh
      linarith [abs_sub_abs_le_abs_sub (v y) (v 0)]
    refine ((integrable_const (|v 0| : ℝ)).add ((hin s).2.2.abs.const_mul (L:ℝ))).mono'
      (h.2.continuous.measurable.comp (hU s)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    exact hv (U s ω)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hg).isBounded.subset_ball (0:ℝ)
  let K' := max K 0
  have hK' (y : ℝ) (hy : y∈Icc (0:ℝ) (A:ℝ)) : |g y|≤K' := by
    have h := hK (show g y∈g '' Icc (0:ℝ) (A:ℝ) from ⟨y,hy,rfl⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h
    exact h.le.trans (le_max_left ..)
  let G (ω : Ω) (s : ℝ) := Real.exp (-q*s)*g (U (Real.toNNReal s) ω)
  have hGB : ∀ᵐ ω ∂P, ∀ s∈Icc (0:ℝ) (T:ℝ), |G ω s|≤K' := by
    filter_upwards [hA] with ω ho
    intro s hs
    have he : Real.exp (-q*s)≤1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hs.1)
    rw [show G ω s=Real.exp (-q*s)*g (U (Real.toNNReal s) ω) by rfl,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (hK' _ (ho _))
  have hGP : ∀ᵐ ω ∂P, (∀ s, ContinuousWithinAt (G ω) (Ici s) s) ∧
      (∀ s, ∃ l : ℝ, Tendsto (G ω) (𝓝[<] s) (𝓝 l)) := by
    filter_upwards [hPath] with ω ho
    have hc : Continuous (fun s : ℝ => Real.exp (-q*s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    refine ⟨fun s => hc.continuousWithinAt.mul
      (hg.continuousAt.comp_continuousWithinAt (ho.1 s)),?_⟩
    intro s
    obtain ⟨l,hl⟩ := ho.2 s
    exact ⟨Real.exp (-q*s)*g l,(hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
      (hg.continuousAt.tendsto.comp hl)⟩
  let J (n : ℕ) := (δ n:ℝ)*∑ i ∈ Finset.range (n+1), b n i*(∫ ω,g (U (t n i) ω) ∂P)
  have heJ (n i : ℕ) :
      (∫ ω,G ω ((i:ℝ)*((T:ℝ)/((n:ℝ)+1))) ∂P)=b n i*(∫ ω,g (U (t n i) ω) ∂P) := by
    have hti : (t n i:ℝ)=(i:ℝ)*((T:ℝ)/((n:ℝ)+1)) := by simp [t,hδR]
    rw [← hti]
    simp only [G,Real.toNNReal_coe,integral_const_mul,b]
  have hJ : Tendsto J atTop (𝓝 (∫ ω, ∫ s in Ioc (0:ℝ) (T:ℝ), G ω s ∂volume ∂P)) := by
    have H := Noba2021.Bridges.leftGridExpectedOccupationLimit P (T:ℝ) K' hT'
      (le_max_right ..) G (fun s => measurable_const.mul (hg.measurable.comp (hU _))) hGB hGP
    exact (by simpa only [hδR,J,heJ] using H)
  let V (D : ℝ≥0 → Ω → ℝ) := (∫⁻ ω,
    ∫⁻ s in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (Real.exp (-q*s))
      ∂pathMeasure (fun u => D u ω) ∂P).toReal
  let S (D : ℝ≥0 → Ω → ℝ) (n : ℕ) :=
    ∑ i ∈ Finset.range (n+1), b n (i+1)*(∫ ω,D (t n (i+1)) ω-D (t n i) ω ∂P)
  have hS (D : ℝ≥0 → Ω → ℝ) (hDi : ∀ t, Integrable (D t) P)
      (hD : ∀ᵐ ω ∂P, Monotone (fun t => D t ω) ∧ 0≤D 0 ω ∧
        ∀ t, ContinuousWithinAt (fun s => D s ω) (Ici t) t) :
      Tendsto (S D) atTop (𝓝 (V D-(∫ ω,D 0 ω ∂P))) := by
    have H := (Noba2021.Bridges.rightGridExpectedCashConverges P D hDi hD q hq T).2
    simpa only [S,V,b,t,δ,add_sub_cancel_left] using H.sub_const (∫ ω,D 0 ω ∂P)
  let E (n : ℕ) := ((n:ℝ)+1)*(δ n:ℝ)*B (δ n:ℝ)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,hδR] using Noba2021.Bridges.boundedUniformGridErrorVanishes (T:ℝ) hT' B hBt
  let Ch (n : ℕ) := ∑ i ∈ Finset.range (n+1), b n (i+1) *
    ∫ ω, let y := U (t n (i+1)) ω
         let l := π.L (t n (i+1)) ω-π.L (t n i) ω
         let r := π.R (t n (i+1)) ω-π.R (t n i) ω
         w y-w (y+l-r)+l-β*r ∂P
  apply Noba2021.Bridges.controlledLedgerLimitIdentity _ _ β (S π.L) (S π.R) J Ch E
    _ _ _ C (hS π.L (fun t => (hin t).1) hL)
      (hS π.R (fun t => (hin t).2.1) hR) hJ hC hE
  filter_upwards [hApprox'] with n hn
  have H := Mata2024.Bridges.expectedDiscountedControlledGridFromUnitMoment M hM q x β hq π hπ
    w g L hw hg.measurable A (B (δ n:ℝ)) (hB _) hA (δ n) (n+1)
    (hFree _) ⟨K',hK'⟩ (by simpa only [Real.toNNReal_coe] using hn)
  have hsplit :
      (∑ i ∈ Finset.range (n+1), b n (i+1)*
        ((∫ ω,π.L (t n (i+1)) ω-π.L (t n i) ω ∂P)-
        β*(∫ ω,π.R (t n (i+1)) ω-π.R (t n i) ω ∂P)))=S π.L n-β*S π.R n := by
    unfold S
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  dsimp only at H
  have HC :
      |b n (n+1)*(∫ ω,w (U (t n (n+1)) ω) ∂P)-
        (∫ ω,w (U 0 ω) ∂P)+
        (∑ i ∈ Finset.range (n+1), b n (i+1)*
          ((∫ ω,π.L (t n (i+1)) ω-π.L (t n i) ω ∂P)-
          β*(∫ ω,π.R (t n (i+1)) ω-π.R (t n i) ω ∂P)))-J n-Ch n|
        ≤ (↑(n+1):ℝ)*(δ n:ℝ)*B (δ n:ℝ) := H
  have hbn : b n (n+1)=Real.exp (-q*(T:ℝ)) := by unfold b; rw [hEnd]
  rw [hbn,hEnd,hsplit] at HC
  simpa only [E,Nat.cast_succ,← add_sub_assoc] using HC
