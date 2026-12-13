-- Prove2me | solution 1 for RefractedLevy2010.Bridges.poissonIntegralPrefixMartingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:47:43.549095+00:00
-- url     : https://prove2.me/submissions/9232ab25-6e42-4c13-9cb6-26895a206dda

import Mathlib
import Definitions.hex_58.hex_d5.Def_LeanLevy_RandomMeasure_PoissonMartingale
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated
import Theorems.hex_66.hex_55.Thm_ProbabilityTheory_integral_compensatedPoissonIntegral
import Theorems.hex_4a.hex_6e.Thm_ProbabilityTheory_indep_prmEvalSigma
import Theorems.hex_41.hex_24.Thm_ProbabilityTheory_prmFiltration_apply

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℕ → Ω → ℕ} {X : ℕ → ℕ → Ω → ℝ × ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hd : IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) P)
    (φ : ℝ≥0 → Lp ℝ 2 (volume.prod ν))
    (hBand : ∀ (s t : ℝ≥0), s ≤ t → ∀ᵐ z ∂(volume.prod ν),
      z ∉ Ioc (s:ℝ) t ×ˢ (univ : Set ℝ) → (φ t-φ s) z=0)
    (M : ℝ≥0 → Ω → ℝ)
    (hM : ∀ t, StronglyMeasurable[prmFiltration K X ν hd.measurable_count hd.measurable_point t] (M t))
    (hEval : ∀ t, M t =ᵐ[P] compensatedPoissonIntegral hd (φ t)) :
    Martingale M (prmFiltration K X ν hd.measurable_count hd.measurable_point) P := by
  have hi (t : ℝ≥0) : Integrable (M t) P :=
    ((Lp.memLp (compensatedPoissonIntegral hd (φ t))).integrable one_le_two).congr (hEval t).symm
  refine ⟨hM,?_⟩
  intro s t hst
  simp only [prmFiltration_apply]
  let νt : Measure (ℝ × ℝ) := volume.prod ν
  let B := Ioc (s:ℝ) t ×ˢ (univ : Set ℝ)
  let A := Iic (s:ℝ) ×ˢ (univ : Set ℝ)
  let mb (_ : Unit) : MeasurableSpace Ω := prmEvalSigma K X νt B
  let ma (_ : Unit) : MeasurableSpace Ω := prmEvalSigma K X νt A
  have hLoc := aestronglyMeasurable_compensatedPoissonIntegral_prmEvalSigma hd
    (measurableSet_Ioc.prod MeasurableSet.univ) (hBand s t hst)
  let C : Ω → ℝ := hLoc.mk _
  have hCm : StronglyMeasurable[mb ()] C := hLoc.stronglyMeasurable_mk
  have hCE : C =ᵐ[P] compensatedPoissonIntegral hd (φ t-φ s) := hLoc.ae_eq_mk.symm
  have hCi : Integrable C P :=
    ((Lp.memLp (compensatedPoissonIntegral hd (φ t-φ s))).integrable one_le_two).congr hCE.symm
  have hD : M t =ᵐ[P] M s+C := by
    have e₀ := (Lp.coeFn_sub (compensatedPoissonIntegral hd (φ t))
      (compensatedPoissonIntegral hd (φ s))).symm
    rw [← compensatedPoissonIntegral_sub hd] at e₀
    filter_upwards [hEval t,hEval s,hCE,e₀] with ω ht hs hC hE
    dsimp only [Pi.add_apply,Pi.sub_apply] at hE ⊢
    rw [ht,hs,hC,← hE]
    ring
  have hMa : ma () ≤ ‹MeasurableSpace Ω› := prmEvalSigma_le (m := νt) hd.measurable_count hd.measurable_point A
  have hMb : mb () ≤ ‹MeasurableSpace Ω› := prmEvalSigma_le (m := νt) hd.measurable_count hd.measurable_point B
  haveI : IsFiniteMeasure (P.trim hMa) := isFiniteMeasure_trim hMa
  have hI : Indep (mb ()) (ma ()) P :=
    indep_prmEvalSigma hd (Set.Disjoint.set_prod_left
      (Set.Iic_disjoint_Ioc (le_refl (s:ℝ))).symm Set.univ Set.univ)
  have hZ : ∫ ω,C ω ∂P = 0 := by
    rw [integral_congr_ae hCE]
    exact integral_compensatedPoissonIntegral hd _
  have h0 : P[C|ma ()] =ᵐ[P] 0 := by
    change P[C|ma ()] =ᵐ[P] (fun _ => (0:ℝ))
    exact (condExp_indep_eq hMb hMa hCm hI).trans (ae_of_all P (fun _ => hZ))
  have hMs : StronglyMeasurable[ma ()] (M s) := by
    change StronglyMeasurable[prmFiltration K X ν hd.measurable_count hd.measurable_point s] (M s)
    exact hM s
  change P[M t|ma ()] =ᵐ[P] M s
  refine (condExp_congr_ae hD).trans ((condExp_add (hi s) hCi (ma ())).trans ?_)
  rw [condExp_of_stronglyMeasurable hMa hMs (hi s)]
  filter_upwards [h0] with ω hω
  simp [hω]
