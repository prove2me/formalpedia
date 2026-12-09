-- Prove2me | solution 1 for Noba2021.Bridges.stoppedStateFutureDiscountedKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:41:11.220631+00:00
-- url     : https://prove2.me/submissions/0c164788-297e-4dcd-a1a6-dbdf9dbb4739

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω A : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (M : Model P F) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (U : Ω → A) (hU : Measurable[hτ.measurableSpace] U)
    (G : A × (ℝ≥0 → ℝ) → ℝ≥0∞) (hG : Measurable G)
    (q : ℝ) (hq : 0 < q) :
    let S := {ω | τ ω ≠ ⊤}
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    (∫⁻ ω in S, ENNReal.ofReal (disc q (τ ω))*G (U ω,V ω) ∂P) =
      ∫⁻ ω in S, ENNReal.ofReal (disc q (τ ω)) *
        (∫⁻ u, G (U ω,fun t => M.X t u) ∂P) ∂P := by
  dsimp only
  let S := {ω | τ ω ≠ ⊤}
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
  let Z (ω : Ω) := (ENNReal.ofReal (disc q (τ ω)),U ω)
  let W (ω : Ω) (t : ℝ≥0) := M.X t ω
  let m := P.restrict S
  let K (z : (ℝ≥0∞ × A) × (ℝ≥0 → ℝ)) := z.1.1 * G (z.1.2,z.2)
  have hc := (Noba2021.Bridges.discountContinuous q hq).measurable
  have hZ : Measurable[hτ.measurableSpace] Z :=
    (hc.comp hτ.measurable).ennreal_ofReal.prodMk hU
  have hZm : Measurable Z := hZ.mono hτ.measurableSpace_le le_rfl
  have hW : Measurable W := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hK : Measurable K :=
    (measurable_fst.comp measurable_fst).mul
      (hG.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have ⟨hV,hLaw⟩ := Noba2021.Bridges.stoppedObservableFutureJoint M τ hτ Z hZ
  have hVm : AEMeasurable V m := hV.restrict
  have hJ : AEMeasurable (fun ω => (Z ω,V ω)) m := hZm.aemeasurable.prodMk hVm
  change (∫⁻ ω, K (Z ω,V ω) ∂m) =
    ∫⁻ ω, ENNReal.ofReal (disc q (τ ω))*(∫⁻ u, G (U ω,W u) ∂P) ∂m
  rw [← lintegral_map' hK.aemeasurable hJ,hLaw,lintegral_prod _ hK.aemeasurable,
    lintegral_map hK.lintegral_prod_right' hZm]
  apply lintegral_congr_ae
  refine Eventually.of_forall (fun ω => ?_)
  have hF : Measurable (fun p : (ℝ≥0 → ℝ) => K (Z ω,p)) :=
    hK.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p, K (Z ω,p) ∂(P.map W)) = _
  rw [lintegral_map hF hW]
  change (∫⁻ u, ENNReal.ofReal (disc q (τ ω))*G (U ω,W u) ∂P) = _
  have hgu : Measurable (fun u => G (U ω,W u)) := hG.comp (measurable_const.prodMk hW)
  exact lintegral_const_mul _ hgu
