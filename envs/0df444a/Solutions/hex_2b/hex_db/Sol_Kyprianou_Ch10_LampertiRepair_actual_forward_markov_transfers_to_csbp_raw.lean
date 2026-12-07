-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_markov_transfers_to_csbp_raw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:50:26.358301+00:00
-- url     : https://prove2.me/submissions/b1136f2a-e059-46be-9eaf-8fb966308a06

import Theorems.hex_c8.hex_47.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_markov_all_states_at_positive_start
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (Y : CSBPRaw Ω) (hLaw : ∀ x : Time, Y.law x = X.law (x : ℝ))
    (hPath : ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
      ∀ t : Time, Y.process t w = lampertiForward X kill w t)
    (hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) :
    HasPathMarkov Y := by
  intro s t x A B hA hB
  let Z := fun t w => lampertiForward X kill w t
  let K (z : Mass) := if z = ⊤ then Measure.dirac (⊤ : Mass)
    else if z = 0 then Measure.dirac (0 : Mass)
    else (X.law (z.toNNReal : ℝ)).map (Z t)
  have hK0 : transition Y t 0 = Measure.dirac (0 : Mass) := by
    change (Y.law 0).map (Y.process t) = _
    letI := Y.probability 0
    have H : Y.process t =ᵐ[Y.law 0] fun _ => 0 := hZero.mono fun w h => h t
    rw [Measure.map_congr H,Measure.map_const,measure_univ,one_smul]
  have hKK (z : Mass) : extendedTransition Y t z = K z := by
    by_cases hz : z = ⊤
    · simp [hz,K,extendedTransition]
    by_cases h0 : z = 0
    · simpa [h0,K,extendedTransition] using hK0
    have hp : 0 < z.toNNReal := ENNReal.toNNReal_pos h0 hz
    simp only [extendedTransition,K,hz,h0,if_false]
    change (Y.law z.toNNReal).map (Y.process t) =
       (X.law (z.toNNReal : ℝ)).map (Z t)
    rw [hLaw]
    exact Measure.map_congr ((hPath z.toNNReal hp).mono (fun w h => h t))
  by_cases hx : x = 0
  · subst x
    let P := Y.law 0
    have hAe : ∀ᵐ w ∂P.restrict A, ∀ r : Time, Y.process r w = 0 :=
      hZero.filter_mono ae_restrict_le
    change P (A ∩ (Y.process (s+t)) ⁻¹' B) =
      ∫⁻ w in A, extendedTransition Y t (Y.process s w) B ∂P
    rw [inter_comm A,← Measure.restrict_apply (Y.measurable_coordinate (s+t) hB)]
    change (P.restrict A) {w | Y.process (s+t) w ∈ B} =
      ∫⁻ w, extendedTransition Y t (Y.process s w) B ∂P.restrict A
    have hLeft := measure_congr (μ := P.restrict A)
      (show {w | Y.process (s+t) w ∈ B} =ᵐ[P.restrict A] {w : Ω | (0 : Mass) ∈ B} from
        hAe.mono fun w h => by change (Y.process (s+t) w ∈ B) = ((0 : Mass) ∈ B); rw [h (s+t)])
    rw [hLeft]
    have hInt : (∫⁻ w, extendedTransition Y t (Y.process s w) B ∂P.restrict A) =
        ∫⁻ w, Measure.dirac (0 : Mass) B ∂P.restrict A := by
      apply lintegral_congr_ae
      filter_upwards [hAe] with w hw
      rw [hw s,hKK]
      simp [K]
    rw [hInt,lintegral_const,Measure.dirac_apply' _ hB]
    by_cases h0 : (0 : Mass) ∈ B <;> simp [h0]
  have hp : 0 < x := pos_iff_ne_zero.mpr hx
  let P := X.law (x : ℝ)
  let Ypref := fun w (r : {a : Time // a ≤ s}) => Y.process r.1 w
  let Zpref := fun w (r : {a : Time // a ≤ s}) => Z r.1 w
  obtain ⟨A0,hA0,rfl⟩ :=
    MeasurableSpace.measurableSet_comap.1 (show MeasurableSet[MeasurableSpace.comap Ypref inferInstance] A from hA)
  let A' := Zpref ⁻¹' A0
  have ha' : MeasurableSet[MeasurableSpace.comap Zpref inferInstance] A' :=
    MeasurableSpace.measurableSet_comap.2 ⟨A0,hA0,rfl⟩
  have hrw := Kyprianou.Ch10.LampertiRepair.actual_forward_markov_all_states_at_positive_start X T kill F hF hX hM hI hE hK x hp s t A' B hB ha'
  have hPaths := hPath x hp
  have hAeA : Ypref ⁻¹' A0 =ᵐ[P] A' := by
    filter_upwards [hPaths] with w hw
    have he : Ypref w = Zpref w := funext (fun r => hw r.1)
    change (Ypref w ∈ A0) = (Zpref w ∈ A0)
    rw [he]
  have hAeL :
      (((Ypref ⁻¹' A0) ∩ {w | Y.process (s+t) w ∈ B}) : Set Ω) =ᵐ[P]
        ((A' ∩ {w | Z (s+t) w ∈ B}) : Set Ω) := by
    filter_upwards [hAeA,hPaths] with w ha hw
    change (w ∈ Ypref ⁻¹' A0 ∧ Y.process (s+t) w ∈ B) =
      (w ∈ A' ∧ Z (s+t) w ∈ B)
    change (w ∈ Ypref ⁻¹' A0) = (w ∈ A') at ha
    have he : Y.process (s+t) w = Z (s+t) w := hw (s+t)
    rw [ha,he]
  rw [hLaw x]
  change P ((Ypref ⁻¹' A0) ∩ {w | Y.process (s+t) w ∈ B}) =
    ∫⁻ w in Ypref ⁻¹' A0, extendedTransition Y t (Y.process s w) B ∂P
  rw [measure_congr hAeL,Measure.restrict_congr_set hAeA]
  refine hrw.trans (lintegral_congr_ae ?_)
  filter_upwards [hPaths.filter_mono (ae_restrict_le (s := A'))] with w hw
  change K (Z s w) B = extendedTransition Y t (Y.process s w) B
  rw [hw s,hKK]
