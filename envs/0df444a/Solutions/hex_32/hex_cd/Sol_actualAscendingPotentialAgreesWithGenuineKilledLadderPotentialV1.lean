-- Prove2me | solution 1 for actualAscendingPotentialAgreesWithGenuineKilledLadderPotentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:21:07.926951+00:00
-- url     : https://prove2.me/submissions/b9379180-95ec-4bf6-9ebd-9b6bf5cfd252

import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- The very same bivariate renewal measure in the original quintuple
law is the potential of the genuine ladder model with matched stopped
path law, after casting the chronological time coordinate. -/
theorem solution
    {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (P : Measure Ω) (Q : Measure Γ)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (Z : NNReal → Γ → NNReal × NNReal) (E : Γ → WithTop NNReal)
    (U : Measure (NNReal × ℝ))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (hM : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w)
    (hE : Measurable E) (hZ : ∀ t, Measurable (Z t)) :
    let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let A (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D w then
        (inverseLocalTime L s w, (runningMaximum X ((inverseLocalTime L s w).untopD 0) w).toNNReal)
      else (⊤,⊤)
    let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < E w then
        (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal))
      else (⊤,⊤)
    Measurable A →
    Measure.map A P = Measure.map B Q →
    IsBivariateKilledPotential Q (fun s w => ((Z s w).1:ℝ))
      (fun s w => ((Z s w).2:ℝ)) E (U.map (fun u => ((u.1:ℝ),u.2))) := by
  classical
  dsimp only
  intro hA hLaw
  let c (u : NNReal × ℝ) : ℝ × ℝ := ((u.1:ℝ),u.2)
  have hc : Measurable c :=
    (NNReal.continuous_coe.measurable.comp measurable_fst).prodMk measurable_snd
  intro W hW
  rw [Measure.map_apply hc hW,hU _ (hW.preimage hc)]
  apply lintegral_congr
  intro s
  let r := s.toNNReal
  let M (w : Ω) (t : NNReal) := runningMaximum X t w
  let τ (w : Ω) := inverseLocalTime L r w
  let D (w : Ω) := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
  let A (w : Ω) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < D w then
      (inverseLocalTime L s w, (M w ((inverseLocalTime L s w).untopD 0)).toNNReal)
    else (⊤,⊤)
  let B (w : Γ) (s : NNReal) : WithTop NNReal × WithTop NNReal :=
    if (s:WithTop NNReal) < E w then
      (((Z s w).1:WithTop NNReal),((Z s w).2:WithTop NNReal)) else (⊤,⊤)
  let test (p : NNReal → WithTop NNReal × WithTop NNReal) :=
    ((↑((p r).1.untopD 0 : NNReal):ℝ),(↑((p r).2.untopD 0 : NNReal):ℝ))
  let J : Set (NNReal → WithTop NNReal × WithTop NNReal) :=
    {p | (p r).1 ≠ ⊤ ∧ test p ∈ W}
  have hF : Measurable (fun u : WithTop NNReal => ((u.untopD 0:NNReal):ℝ)) :=
    NNReal.continuous_coe.measurable.comp (WithTop.measurable_untopD 0)
  have hEval : Measurable (fun p : NNReal → WithTop NNReal × WithTop NNReal => p r) :=
    measurable_pi_apply r
  have hJ : MeasurableSet J :=
    (hEval.fst (measurableSet_singleton ⊤).compl).inter
      (((hF.comp hEval.fst).prodMk (hF.comp hEval.snd)) hW)
  have hB : Measurable B := by
    apply measurable_pi_lambda
    intro u
    exact Measurable.ite (hE measurableSet_Ioi)
      ((WithTop.measurable_coe.comp (hZ u).fst).prodMk
        (WithTop.measurable_coe.comp (hZ u).snd)) measurable_const
  have h1 :
      {w | τ w ≠ ⊤ ∧ c ((τ w).untopD 0,M w ((τ w).untopD 0)) ∈ W}
      =ᵐ[P] A ⁻¹' J := by
    filter_upwards [hM] with w hw
    apply propext
    have he : (r:WithTop NNReal) < D w ↔ τ w ≠ ⊤ :=
      (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).2 r
    change (τ w ≠ ⊤ ∧ c ((τ w).untopD 0,M w ((τ w).untopD 0)) ∈ W) ↔
      (A w r).1 ≠ ⊤ ∧
      (↑((A w r).1.untopD 0 : NNReal),↑((A w r).2.untopD 0 : NNReal)) ∈ W
    by_cases ht : τ w = ⊤
    · have hn : ¬ (r:WithTop NNReal) < D w := fun h => he.mp h ht
      have ha' : A w r = (⊤,⊤) := if_neg hn
      rw [ha']
      simp only [ht,ne_eq,not_true_eq_false,false_and]
    · have hs := he.mpr ht
      have ha' : A w r = (τ w,((M w ((τ w).untopD 0)).toNNReal:WithTop NNReal)) :=
        if_pos hs
      have hm : 0 ≤ M w ((τ w).untopD 0) := hw _
      rw [ha']
      simp only [WithTop.untopD_coe,Real.coe_toNNReal _ hm,c]
  have h2 : {w | (r:WithTop NNReal) < E w ∧ c ((Z r w).1,((Z r w).2:ℝ)) ∈ W} =
      B ⁻¹' J := by
    ext w
    change ((r:WithTop NNReal) < E w ∧
      ((↑((Z r w).1:NNReal):ℝ),(↑((Z r w).2:NNReal):ℝ)) ∈ W) ↔
      (B w r).1 ≠ ⊤ ∧
      ((↑((B w r).1.untopD 0 : NNReal):ℝ),(↑((B w r).2.untopD 0 : NNReal):ℝ)) ∈ W
    by_cases ht : (r:WithTop NNReal) < E w
    · have hh : B w r = (((Z r w).1:WithTop NNReal),((Z r w).2:WithTop NNReal)) := if_pos ht
      have hf : ((Z r w).1:WithTop NNReal) ≠ ⊤ := ne_of_lt (WithTop.coe_lt_top _)
      rw [hh]
      simp only [ht,true_and,WithTop.untopD_coe]
      exact ⟨fun h => ⟨hf,h⟩,fun h => h.2⟩
    · have hh : B w r = (⊤,⊤) := if_neg ht
      rw [hh]
      simp only [ht,ne_eq,not_true_eq_false,false_and]
  calc
    _ = P (A ⁻¹' J) := measure_congr h1
    _ = (P.map A) J := (Measure.map_apply hA hJ).symm
    _ = (Q.map B) J := congrArg (fun μ => μ J) hLaw
    _ = Q (B ⁻¹' J) := Measure.map_apply hB hJ
    _ = _ := by rw [← h2]
