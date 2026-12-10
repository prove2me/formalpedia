-- Prove2me | solution 1 for Mata2024.Bridges.bVActualEffectiveDriftWithoutNonmonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:43:37.836546+00:00
-- url     : https://prove2.me/submissions/2306f5d4-c6d0-457b-8b2a-6b509ad3fba6

import Theorems.hex_ae.hex_41.Thm_Noba2021_Bridges_bvActualResidualDriftSeries
import Theorems.hex_08.hex_70.Thm_Noba2021_Bridges_bvScaledMarginalConvergesToDrift
import Theorems.hex_b9.hex_0a.Thm_Noba2021_Bridges_locallySummableJumpPathDerivative
import Theorems.hex_aa.hex_d1.Thm_Noba2021_Bridges_residualDriftFromPathDerivative
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hBV : Noba2021.BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
    ∀ᵐ ω ∂P,
      (∀ T : ℝ≥0, Summable (fun s : Ioc (0:ℝ≥0) T => |J ω s|)) ∧
      ∀ T : ℝ≥0, M.X T ω=b*(T:ℝ)+∑' s : Ioc (0:ℝ≥0) T,J ω s := by
  let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
  let J (ω : Ω) (s : ℝ≥0) := M.X s ω-Function.leftLim (fun u => M.X u ω) s
  obtain ⟨d,hD⟩ := Noba2021.Bridges.bvActualResidualDriftSeries M hBV hBig
  obtain ⟨Z,hZa,_,hZc,hZX⟩ := Noba2021.Bridges.adaptedCadlagModification M
  obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  let X (p : ℝ×Ω) := Z (Real.toNNReal p.1) p.2
  have hZm : Measurable (fun ω : Ω => fun t : ℝ≥0 => Z t ω) :=
    measurable_pi_lambda _ (fun t => (hZa t).mono (F.le t) le_rfl)
  have hXm : Measurable X := by
    have H := hEm.comp ((hZm.comp measurable_snd).prodMk (measurable_fst.real_toNNReal))
    convert H using 1
    funext p
    exact (hE _ (fun t => (hZc p.2 t).1) _).symm
  have hXd : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 0 1),
      HasDerivAt (fun t => X (t,ω)) d s := by
    filter_upwards [hD,hZX] with ω ho hZ
    have hEq : (fun t : ℝ => X (t,ω))=fun t => M.X (Real.toNNReal t) ω :=
      funext (fun t => hZ _)
    rw [hEq]
    exact Noba2021.Bridges.locallySummableJumpPathDerivative (fun t => M.X t ω)
      (J ω) d ho.1 ho.2
  let t (n : ℕ) : ℝ≥0 := 1/((n:ℝ≥0)+1)
  have ht (n : ℕ) : 0<(t n:ℝ) := by unfold t; positivity
  have hT : Tendsto (fun n => (t n:ℝ)) atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hXZ (u : ℝ) : ∀ᵐ ω ∂P, X (u,ω)=M.X (Real.toNNReal u) ω :=
    hZX.mono (fun ω ho => ho _)
  have hXE (n : ℕ) :
      P.map (fun ω => X ((t n:ℝ),ω)/(t n:ℝ))=
        P.map (fun ω => M.X (t n) ω/(t n:ℝ)) :=
    Measure.map_congr ((hXZ (t n:ℝ)).mono (fun ω ho => by
      change X ((t n:ℝ),ω)/(t n:ℝ)=M.X (t n) ω/(t n:ℝ)
      rw [ho,Real.toNNReal_coe]))
  have hLaw (u : ℝ) (hu : u∈Ioo (0:ℝ) 1) (n : ℕ) :
      P.map (fun ω => (X (u+(t n:ℝ),ω)-X (u,ω))/(t n:ℝ))=
        P.map (fun ω => X ((t n:ℝ),ω)/(t n:ℝ)) := by
    rw [hXE]
    have hS : Real.toNNReal (u+(t n:ℝ))=Real.toNNReal u+t n := by
      rw [Real.toNNReal_add hu.1.le (t n).coe_nonneg,Real.toNNReal_coe]
    calc
      _ = P.map (fun ω => (M.X (Real.toNNReal u+t n) ω-M.X (Real.toNNReal u) ω)/(t n:ℝ)) :=
        Measure.map_congr (by filter_upwards [hXZ u,hXZ (u+(t n:ℝ))] with ω h₁ h₂; rw [h₁,h₂,hS])
      _ = _ := by
        have hδ := (M.levy.stationary_increments (Real.toNNReal u) (t n)).map_eq
        change P.map (fun ω => M.X (u.toNNReal+t n) ω-M.X u.toNNReal ω) =
          P.map (fun ω => M.X (t n) ω-M.X 0 ω) at hδ
        rw [M.levy.start_zero] at hδ
        simp only [sub_zero] at hδ
        let f (z : ℝ) := z/(t n:ℝ)
        have hf : Measurable f := measurable_id.div_const _
        have hm₁ : Measurable (fun ω => M.X (Real.toNNReal u+t n) ω-M.X (Real.toNNReal u) ω) :=
          ((M.adapted _).mono (F.le _) le_rfl).sub ((M.adapted _).mono (F.le _) le_rfl)
        have hm₂ : Measurable (M.X (t n)) := (M.adapted _).mono (F.le _) le_rfl
        change P.map (f ∘ (fun ω => M.X (Real.toNNReal u+t n) ω-M.X (Real.toNNReal u) ω))=
          P.map (f ∘ M.X (t n))
        rw [← Measure.map_map hf hm₁,← Measure.map_map hf hm₂,hδ]
  obtain ⟨μ,ζ,hμ,hζ,hLim⟩ := Noba2021.Bridges.bvScaledMarginalConvergesToDrift M hBV hBig
  have hb : d=b := Noba2021.Bridges.residualDriftFromPathDerivative P X hXm d b hXd
    (fun n => (t n:ℝ)) ht hT hLaw μ (fun n => (hμ n).trans (hXE n).symm) ζ hζ hLim
  simpa only [hb] using hD
