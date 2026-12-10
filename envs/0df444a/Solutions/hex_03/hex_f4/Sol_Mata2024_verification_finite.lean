-- Prove2me | solution 1 for Mata2024.verification_finite
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:41:59.576269+00:00
-- url     : https://prove2.me/submissions/95e3d4c2-475b-430c-a2ec-bd424900fceb
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_bb.hex_f0.Thm_Noba2021_finite_first_moment
import Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
import Theorems.hex_60.hex_55.Thm_Noba2021_Bridges_finiteCashRealToEReal
import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_de.hex_47.Thm_Mata2024_Bridges_finiteRewardRepresentation
import Theorems.hex_8f.hex_5e.Thm_Mata2024_Bridges_reservePayoffModulus
import Theorems.hex_40.hex_bf.Thm_Mata2024_Bridges_regulatedLeftGrid
import Theorems.hex_32.hex_04.Thm_Mata2024_Bridges_smoothnessAdapter
import Theorems.hex_0e.hex_27.Thm_Mata2024_Bridges_smoothTripleWithSource
import Theorems.hex_f6.hex_80.Thm_Mata2024_Bridges_finiteVerificationWithSource
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q) (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (f d e : ℝ → ℝ) (hf : Cline1 f d) (hf2 : ¬ BV M → Cline2 f d e) (hs : Slopes f β) (hg : ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν ∧ generator M f d e x-(q+r)*f x+r*w x ≤ 0) (x : ℝ) (π : Policy Ω) (hp : Admissible M (q+r) x π) (T : ℝ≥0) :
  let α := q+r;
    let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P;
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P;
    let Wp := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-α*t)*w (reserve M x π t.toNNReal ω)) ∂volume ∂P;
    let Wn := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (-(Real.exp (-α*t)*w (reserve M x π t.toNNReal ω))) ∂volume ∂P;
    (L : EReal) - (β : EReal)*(R : EReal) + (r : EReal)*((Wp : EReal)-(Wn : EReal)) +
      ((Real.exp (-α*(T : ℝ))*f 0 : ℝ) : EReal) ≤ (f x : EReal) := by
  dsimp only
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let α := q+r
  let p (x : ℝ) := r*w x
  let K := β*α/r
  have ha : 0 < α := add_pos hq hr
  have hb : 0 < β := zero_lt_one.trans hβ
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hb.le ha.le) hr.le
  have hW (u : ℝ) (hu : 0 ≤ u) (v : ℝ) (hv : 0 ≤ v) : |w u-w v| ≤ K*|u-v| := by
    rcases le_total u v with h | h
    · obtain ⟨h0,h1⟩ := hw.2.2.2.1 u hu v h
      rw [abs_sub_comm (w u),abs_sub_comm u,abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h)]
      exact h1
    · obtain ⟨h0,h1⟩ := hw.2.2.2.1 v hv u h
      rwa [abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h)]
  have hpMon : MonotoneOn p (Ici 0) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (hw.2.1 hx hy hxy) hr.le
  have hpI (s : ℝ≥0) : Integrable (fun ω => p (Noba2021.reserve N x π s ω)) P := by
    have H := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment N hM.1 α x ha.le π hp s
    let U := reserve M x π s
    have hU : Integrable U P := H.2.2
    have hC : Continuous (fun z : ℝ => w (max 0 z)) :=
      hw.1.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have hA : (fun ω => w (max 0 (U ω))) =ᵐ[P] fun ω => w (U ω) := by
      exact hp.2.1.mono fun ω h => by
        change w (max 0 (U ω)) = w (U ω)
        rw [max_eq_right (h s)]
    have hi : Integrable (fun ω => w (U ω)) P := by
      refine ((integrable_const |w 0|).add (hU.abs.const_mul K)).mono'
        ((hC.measurable.comp_aemeasurable hU.aemeasurable).congr hA).aestronglyMeasurable ?_
      filter_upwards [hp.2.1] with ω ho
      change ‖w (U ω)‖ ≤ |w 0|+K*|U ω|
      rw [Real.norm_eq_abs]
      have h := hW _ (ho s) 0 le_rfl
      have hh := abs_add_le (w (U ω)-w 0) (w 0)
      rw [sub_add_cancel] at hh
      simp only [sub_zero] at h
      linarith
    exact hi.const_mul r
  let A (t : ℝ) := Real.exp (-α*t)*(∫ ω, w (reserve M x π t.toNNReal ω) ∂P)
  let J := ∫ t in (0:ℝ)..(T:ℝ), A t
  obtain ⟨hAI,hWp,hWn,hOcc⟩ := Mata2024.Bridges.finiteRewardRepresentation P F M hM.1 α x K ha.le hK π hp T w hw.1 hW
  obtain ⟨B,hB,hMod⟩ := Mata2024.Bridges.reservePayoffModulus P F M hM.1 α x K ha.le hK π hp T w hw.1 hW
  have Hq := Mata2024.Bridges.regulatedLeftGrid (T:ℝ) T.coe_nonneg A B hAI hB hMod
  have hPay : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n+1),
      Real.exp (-α*(k:ℝ)*((T:ℝ)/((n:ℝ)+1)))*((T:ℝ)/((n:ℝ)+1))*
        (∫ ω,p (Noba2021.reserve N x π ((k:ℝ≥0)*(T/((n:ℝ≥0)+1))) ω) ∂P))
      atTop (𝓝 (r*J)) := by
    have H : Tendsto (fun n : ℕ => r*(∑ k ∈ Finset.range (n+1),
        ((T:ℝ)/((n:ℝ)+1))*A ((k:ℝ)*((T:ℝ)/((n:ℝ)+1))))) atTop (𝓝 (r*J)) := Hq.const_mul r
    refine H.congr (fun n => ?_)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hTime : ((k:ℝ)*((T:ℝ)/((n:ℝ)+1))).toNNReal = (k:ℝ≥0)*(T/((n:ℝ≥0)+1)) := by
      apply NNReal.coe_injective
      rw [Real.coe_toNNReal _ (by positivity)]
      simp
    dsimp [A,p]
    rw [hTime,integral_const_mul]
    rw [← mul_assoc (-α)]
    ring <;> rfl
  obtain ⟨hC,hSame,hC₂⟩ := Mata2024.Bridges.smoothnessAdapter f d e hf
  let d' := (Ioi (0:ℝ)).piecewise d (fun _ => 0)
  have hG (y : ℝ) (hy : 0 < y) : Noba2021.generator N f d' e y-α*f y+p y ≤ 0 := by
    have hd' : d' y = d y := hSame hy
    unfold Noba2021.generator Noba2021.jumpIntegrand
    rw [hd']
    exact (hg y hy).2
  have hC₂' (hBN : ¬ Noba2021.BV N) : Noba2021.Cline2 f d' e := hC₂ (hf2 hBN)
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} N.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        ((Noba2021.finite_first_moment P F N).1.mp hM.1)⟩
  let V (A : ℝ≥0 → Ω → ℝ) := ∫⁻ ω, ∫⁻ t in Icc 0 (T:ℝ),
    ENNReal.ofReal (Real.exp (-α*t)) ∂(pathMeasure (fun s => A s ω)) ∂P
  let c := Real.exp (-α*(T:ℝ))
  let ε (n : ℕ) := 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have HH (n : ℕ) : ∃ U : ℝ → ℝ, (∀ y, |U y-f y| ≤ 6*β*ε n) ∧
      V π.L < ⊤ ∧ V π.R < ⊤ ∧ (V π.L).toReal-β*(V π.R).toReal+c*U 0+r*J ≤ U x := by
    obtain ⟨U,hS,hL,hU₃,hU,⟨B₂,B₃,hB₂,hB₃,hb₂,hb₃⟩,hGU⟩ :=
      Mata2024.Bridges.smoothTripleWithSource N hBig f d' e hC hC₂' β α (ε n)
        hb (he n) hs p hpMon hG
    obtain ⟨g,hi,ht,hstep⟩ := Noba2021.Bridges.actualLevySmoothUniformStep N hBig U _
      hL hU₃ B₂ B₃ hB₂ hB₃ hb₂ hb₃
    refine ⟨U,hU,Mata2024.Bridges.finiteVerificationWithSource N hM.1 α x β ha.le hb.le π hp
      U hS T g p hi ht (fun t ht₀ ht₁ y hy => ?_) hpI (r*J) hPay⟩
    have H₀ := le_abs_self ((∫ ω, U (y+N.X t ω) ∂P)-U y-
      (t:ℝ)*Noba2021.generator N U (deriv U) (iteratedDeriv 2 U) y)
    have H₁ := H₀.trans (hstep t ht₀ ht₁ y)
    have H₂ := mul_le_mul_of_nonneg_left (show Noba2021.generator N U (deriv U) (iteratedDeriv 2 U) y
      ≤ α*U y - p y by linarith [hGU y hy]) t.coe_nonneg
    linarith
  choose U hU hL hR hLedger using HH
  have hlimε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlim (y : ℝ) : Tendsto (fun n => U n y) atTop (𝓝 (f y)) := by
    have H : Tendsto (fun n => 6*β*ε n) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using hlimε.const_mul (6*β)
    rw [← tendsto_sub_nhds_zero_iff]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun n => abs_nonneg (U n y-f y))
      (fun n => hU n y) H
  have hL' := (hlim 0).const_mul c
  have Hreal : (V π.L).toReal-β*(V π.R).toReal+c*f 0+r*J ≤ f x :=
    le_of_tendsto_of_tendsto (((hL').const_add ((V π.L).toReal-β*(V π.R).toReal)).add_const (r*J))
      (hlim x) (Eventually.of_forall hLedger)
  have HH := Noba2021.Bridges.finiteCashRealToEReal (V π.L) (V π.R) β (r*J+c*f 0) (f x)
    (hL 0) (hR 0) (by linarith)
  change (V π.L : EReal) - (β : EReal)*(V π.R : EReal) + (r : EReal)*_ + (c*f 0 : ℝ) ≤ _
  rw [hOcc,← EReal.coe_mul,add_assoc,← EReal.coe_add]
  exact HH
