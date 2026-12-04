-- Prove2me | solution 1 for Kyprianou.Ch07.integratedFriendlyBoundsForceFiniteJumpVariationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T08:05:16.090548+00:00
-- url     : https://prove2.me/submissions/771688d7-5882-48ec-ae96-c3c8fe0706b5

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Pi muUp muDown : Measure ℝ) (K : NNReal)
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) < ⊤)
    (hBounds : ∀ x : ℝ, 0 < x →
        (∫⁻ u : ℝ in Ioi 0, muUp (Ioi (x+u)) * muDown (Ioi u) ∂volume)
          ≤ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal) ∧
        (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
          ≤ (∫⁻ u : ℝ in Ioi 0, muUp (Ioi u) * muDown (Ioi (x+u)) ∂volume)) :
    (∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤ := by
  classical
  let M : ENNReal := (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)
  have hM : M < ⊤ := ENNReal.add_lt_top.mpr ⟨hPositive, by simp⟩
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have haPos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haAnti : Antitone a := by
    intro n m hnm
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add (Nat.cast_le.mpr hnm) le_rfl)
  have haSmall (x : ℝ) (hx : 0 < x) : ∃ n, a n < x := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
    exact ⟨n, hn⟩
  let F (u : ℝ) : ENNReal := muUp (Ioi u)
  let G (u : ℝ) : ENNReal := muDown (Ioi u)
  have hF : Antitone F := fun x y hxy => measure_mono (Ioi_subset_Ioi hxy)
  have hG : Antitone G := fun x y hxy => measure_mono (Ioi_subset_Ioi hxy)
  let q (n : ℕ) (u : ℝ) : ENNReal := F (a n + u) * G u
  have hqMono : Monotone q := by
    intro n m hnm u
    exact mul_le_mul' (hF (by linarith [haAnti hnm])) le_rfl
  have hqMeas (n : ℕ) : Measurable (q n) :=
    (hF.measurable.comp (measurable_const.add measurable_id)).mul hG.measurable
  have hFsup (u : ℝ) : (⨆ n, F (a n + u)) = F u := by
    have hsets : Monotone (fun n => Ioi (a n + u)) := by
      intro n m hnm
      exact Ioi_subset_Ioi (by linarith [haAnti hnm])
    have hUnion : (⋃ n, Ioi (a n + u)) = Ioi u := by
      ext x
      simp only [mem_iUnion, mem_Ioi]
      constructor
      · rintro ⟨n, hn⟩
        linarith [haPos n]
      · intro hx
        obtain ⟨n, hn⟩ := haSmall (x-u) (sub_pos.mpr hx)
        exact ⟨n, by linarith⟩
    change (⨆ n, muUp (Ioi (a n + u))) = muUp (Ioi u)
    rw [← hsets.measure_iUnion, hUnion]
  have hqSup (u : ℝ) : (⨆ n, q n u) = F u * G u := by
    change (⨆ n, F (a n + u) * G u) = _
    rw [← ENNReal.iSup_mul, hFsup]
  have hCommon : (∫⁻ u in Ioi 0, F u * G u ∂volume) ≤ M := calc
    _ = ∫⁻ u in Ioi 0, (⨆ n, q n u) ∂volume :=
      lintegral_congr (fun u => (hqSup u).symm)
    _ = ⨆ n, ∫⁻ u in Ioi 0, q n u ∂volume :=
      lintegral_iSup hqMeas hqMono
    _ ≤ M := iSup_le (fun n => (hBounds (a n) (haPos n)).1)
  have hNegShift (e : ℝ) (he : 0 < e) :
      (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z-e) ∂Pi) ≤ M := calc
    _ ≤ ∫⁻ u in Ioi 0, F u * G (e+u) ∂volume := (hBounds e he).2
    _ ≤ ∫⁻ u in Ioi 0, F u * G u ∂volume :=
      lintegral_mono (fun u => mul_le_mul' le_rfl (hG (by linarith)))
    _ ≤ M := hCommon
  let W : Measure ℝ := Pi.withDensity (fun z => ENNReal.ofReal (-z))
  let D (n : ℕ) : Set ℝ := Ioo (-1) (-2*a n)
  have hDmono : Monotone D := by
    intro n m hnm
    exact Ioo_subset_Ioo_right (by linarith [haAnti hnm])
  have hDunion : (⋃ n, D n) = Ioo (-1) 0 := by
    ext z
    simp only [D, mem_iUnion, mem_Ioo]
    constructor
    · rintro ⟨n, hz, hz'⟩
      exact ⟨hz, by linarith [haPos n]⟩
    · rintro ⟨hz, hz'⟩
      obtain ⟨n, hn⟩ := haSmall (-z/2) (by linarith)
      exact ⟨n, hz, by linarith⟩
  have hW (s : Set ℝ) (hs : MeasurableSet s) :
      W s = ∫⁻ z in s, ENNReal.ofReal (-z) ∂Pi := withDensity_apply _ hs
  have hD (n : ℕ) : W (D n) ≤ 2*M := by
    have hsubset : D n ⊆ Ioo (-1) 0 := fun z hz => ⟨hz.1, by linarith [hz.2, haPos n]⟩
    rw [hW _ measurableSet_Ioo]
    calc
      _ ≤ ∫⁻ z in D n, (2:ENNReal) * ENNReal.ofReal (-z-a n) ∂Pi := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro z hz
        have hz' : z < -2 * a n := hz.2
        rw [show (2:ENNReal) = ENNReal.ofReal (2:ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ∫⁻ z in Ioo (-1) 0, (2:ENNReal) * ENNReal.ofReal (-z-a n) ∂Pi :=
        by
        rw [← withDensity_apply _ (show MeasurableSet (D n) from measurableSet_Ioo),
          ← withDensity_apply _ measurableSet_Ioo]
        exact measure_mono hsubset
      _ = 2 * ∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z-a n) ∂Pi := by
        apply lintegral_const_mul
        exact ENNReal.measurable_ofReal.comp (measurable_neg.sub measurable_const)
      _ ≤ 2*M := mul_le_mul' le_rfl (hNegShift (a n) (haPos n))
  have hNeg : (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z) ∂Pi) < ⊤ := by
    rw [← hW _ measurableSet_Ioo, ← hDunion, hDmono.measure_iUnion]
    exact (iSup_le hD).trans_lt (ENNReal.mul_lt_top (by norm_num) hM)
  let V : Measure ℝ := Pi.withDensity (fun z => ENNReal.ofReal |z|)
  have hV (s : Set ℝ) (hs : MeasurableSet s) :
      V s = ∫⁻ z in s, ENNReal.ofReal |z| ∂Pi := withDensity_apply _ hs
  have hVN : V (Ioo (-1) 0) < ⊤ := by
    rw [hV _ measurableSet_Ioo]
    have he : (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal |z| ∂Pi) =
        ∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z) ∂Pi := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ Ioo (-1:ℝ) 0
      · simp [hz, abs_of_neg hz.2]
      · simp [hz]
    rwa [he]
  have hVP : V (Ioc 0 1) < ⊤ := by
    rw [hV _ measurableSet_Ioc]
    have he : (∫⁻ z in Ioc 0 1, ENNReal.ofReal |z| ∂Pi) =
        ∫⁻ z in Ioc 0 1, ENNReal.ofReal z ∂Pi := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ Ioc (0:ℝ) 1
      · simp [hz, abs_of_pos hz.1]
      · simp [hz]
    rwa [he]
  have hV0 : V {0} = 0 := by
    rw [hV _ (measurableSet_singleton 0), ← lintegral_indicator (measurableSet_singleton 0)]
    have he : (fun z : ℝ => ({0}:Set ℝ).indicator (fun z => ENNReal.ofReal |z|) z) = fun _ => 0 := by
      funext z
      by_cases hz : z = 0 <;> simp [hz]
    rw [he, lintegral_zero]
  have hSub : {x : ℝ | |x| < 1} ⊆ (Ioo (-1) 0 ∪ Ioc 0 1) ∪ {0} := by
    intro z hz
    have hz' : -1 < z ∧ z < 1 := abs_lt.mp hz
    by_cases hn : z < 0
    · exact Or.inl (Or.inl ⟨hz'.1, hn⟩)
    · by_cases hp : 0 < z
      · exact Or.inl (Or.inr ⟨hp, hz'.2.le⟩)
      · exact Or.inr (le_antisymm (le_of_not_gt hp) (le_of_not_gt hn))
  have hm : MeasurableSet {x : ℝ | |x| < 1} :=
    measurableSet_lt continuous_abs.measurable measurable_const
  rw [← hV _ hm]
  calc
    _ ≤ V ((Ioo (-1) 0 ∪ Ioc 0 1) ∪ {0}) := measure_mono hSub
    _ ≤ V (Ioo (-1) 0 ∪ Ioc 0 1) + V {0} := measure_union_le _ _
    _ = V (Ioo (-1) 0 ∪ Ioc 0 1) := by rw [hV0, add_zero]
    _ ≤ V (Ioo (-1) 0) + V (Ioc 0 1) := measure_union_le _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hVN,hVP⟩
