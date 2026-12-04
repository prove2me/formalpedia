-- Prove2me | solution 1 for closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:23:51.903862+00:00
-- url     : https://prove2.me/submissions/53ccc48a-f6be-46c1-bc59-b1d27b461ec8

import Theorems.hex_2e.hex_8e.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isOpen_of_rightCont
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.Pi
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
open Set Filter ProbabilityTheory MeasureTheory Kyprianou.Ch03
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- An almost sure coordinate-measurable path property of a Lévy
process holds for the shifted process at every finite stopping time.
The conclusion is conditional on finiteness, not on any stopped event
having strictly positive probability. -/
private theorem levyFullMeasureFutureTestAtEveryFiniteStoppingTimeV1
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : ProbabilityTheory.IsLevyProcess X P)
    (hXm : ∀ t, Measurable (X t)) (hF : IsCompletedNaturalFiltration P X F)
    (G : Set (NNReal → ℝ)) (hG : MeasurableSet G)
    (hAlmost : ∀ᵐ w ∂P, (fun t => X t w) ∈ G)
    (τ : Ω → WithTop NNReal) (hτ : IsStoppingTime F τ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ →
      (fun t => X ((τ w).untopD 0+t) w-X ((τ w).untopD 0) w) ∈ G := by
  let A : Set Ω := {w | τ w ≠ ⊤}
  let tr (w : Ω) := (τ w).untopD 0
  let x (w : Ω) (u : NNReal) := X u w
  let y (w : Ω) (u : NNReal) := X (tr w+u) w-X (tr w) w
  have hA : MeasurableSet A := hτ.measurableSet_eq_top.compl
  have hTr (w : Ω) (hw : τ w ≠ ⊤) : τ w = (tr w:WithTop NNReal) := by
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hw
    change τ w = (↑((τ w).untopD 0 : NNReal):WithTop NNReal)
    rw [← hv,WithTop.untopD_coe]
  have hDet := Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hF
  obtain ⟨hYm,hY⟩ := Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1
    P F X hX hF hDet τ hτ tr (fun w hw => hTr w (by simpa using hw))
  have hStopped (s : NNReal) :
      MeasurableSet[F s] (univ ∩ {w : Ω | τ w ≤ (s:WithTop NNReal)}) := by
    simpa only [univ_inter] using hτ s
  have hRaw : Measure.map y (P.restrict A) = P A • Measure.map x P := by
    simpa only [univ_inter,A,y,x] using hY univ hStopped
  have hx : AEMeasurable x P := (measurable_pi_lambda _ (fun t => hXm t)).aemeasurable
  have hN : (Measure.map x P) Gᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hx hG.compl]
    exact ae_iff.mp hAlmost
  have hYN : ∀ᵐ w ∂(P.restrict A), y w ∈ G := by
    apply ae_iff.mpr
    change P.restrict A (y ⁻¹' Gᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable hYm hG.compl,hRaw,
      Measure.smul_apply,hN,smul_zero]
  exact (ae_restrict_iff' hA).mp hYN
/-- Closed upward regularity implies fresh nonnegative increments
arbitrarily soon after every rational strict upcrossing. Countably many
levels may be fixed once and used simultaneously on one full-measure set. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hReg : Kyprianou.Ch06.IsRegularFor P X 0 (Ici 0)) :
    ∀ᵐ w ∂P, ∀ c : ℚ,
      let τ := Kyprianou.Ch03.firstHittingTime X (Ioi (c:ℝ)) w
      τ ≠ ⊤ → ∀ d : ℚ, 0 < d →
        ∃ q : ℚ, 0 < q ∧ q < d ∧
          X (τ.untopD 0 + (q:ℝ).toNNReal) w ≥ X (τ.untopD 0) w := by
  let Y (t : NNReal) (w : Ω) := if t = 0 then 0 else X t w
  have hXm (t : NNReal) : Measurable (Y t) := by
    by_cases ht : t = 0 <;> simp [Y,ht,hX.1 t]
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  have hEq := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hX.2.1
  obtain ⟨F,hF,hFrc,_⟩ := Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  let G : Set (NNReal → ℝ) :=
    {f | ∀ d : ℚ, 0 < d → ∃ q : ℚ, 0 < q ∧ q < d ∧ 0 ≤ f ((q:ℝ).toNNReal)}
  obtain ⟨hG,hGa⟩ := Kyprianou.Ch06.closedRegularRationalNonnegativeGerm P X hX hReg
  have hGY : ∀ᵐ w ∂P, (fun t => Y t w) ∈ G := by
    filter_upwards [hEq,hGa] with w he hg
    have he' : (fun t => Y t w) = (fun t => X t w) := funext he
    rwa [he']
  have hAll : ∀ᵐ w ∂P, ∀ c : ℚ,
      let τ := Kyprianou.Ch03.firstHittingTime Y (Ioi (c:ℝ)) w
      τ ≠ ⊤ → (fun t => Y (τ.untopD 0+t) w-Y (τ.untopD 0) w) ∈ G := by
    apply ae_all_iff.mpr
    intro c
    let τ := Kyprianou.Ch03.firstHittingTime Y (Ioi (c:ℝ))
    let σ := Kyprianou.Ch03.firstEntranceTime Y (Ioi (c:ℝ))
    have hσ (w : Ω) (hw : σ w ≠ ⊤) : σ w = (↑((σ w).untopD 0 : NNReal):WithTop NNReal) := by
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hw
      rw [← hv,WithTop.untopD_coe]
    have hτ (w : Ω) (hw : τ w ≠ ⊤) : τ w = (↑((τ w).untopD 0 : NNReal):WithTop NNReal) := by
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hw
      rw [← hv,WithTop.untopD_coe]
    have hStop := Kyprianou.Ch03.entranceHit_firstHittingIsStoppingTime_of_isOpen_of_rightCont
      P F Y hY hF (Ioi (c:ℝ)) isOpen_Ioi hFrc
      (fun w => (σ w).untopD 0) (fun w => (τ w).untopD 0)
      (fun w hw => hσ w (by simpa using hw)) (fun w hw => hτ w (by simpa using hw))
    exact levyFullMeasureFutureTestAtEveryFiniteStoppingTimeV1 P F Y hY hXm hF G hG hGY τ hStop
  filter_upwards [hEq,hAll] with w he ha
  intro c
  let τX := Kyprianou.Ch03.firstHittingTime X (Ioi (c:ℝ)) w
  let τY := Kyprianou.Ch03.firstHittingTime Y (Ioi (c:ℝ)) w
  have heY (t : NNReal) : Y t w = X t w := he t
  have hτsame : τY = τX := by
    unfold τY τX Kyprianou.Ch03.firstHittingTime
    congr 2
    ext t
    simp only [heY]
  change τX ≠ ⊤ → ∀ d : ℚ, 0 < d →
    ∃ q : ℚ, 0 < q ∧ q < d ∧
      X (τX.untopD 0+(q:ℝ).toNNReal) w ≥ X (τX.untopD 0) w
  intro hf d hd
  have hfY : τY ≠ ⊤ := by rw [hτsame]; exact hf
  obtain ⟨q,hq,hqd,hh⟩ := ha c hfY d hd
  refine ⟨q,hq,hqd,sub_nonneg.mp ?_⟩
  change 0 ≤ Y (τY.untopD 0 + (q:ℝ).toNNReal) w-Y (τY.untopD 0) w at hh
  simpa only [heY,hτsame] using hh
