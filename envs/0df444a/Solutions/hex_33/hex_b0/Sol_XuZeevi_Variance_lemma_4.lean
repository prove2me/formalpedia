-- Prove2me | solution 1 for XuZeevi.Variance.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T22:33:26.601833+00:00
-- url     : https://prove2.me/submissions/58e419bb-6b3a-4d71-9f4f-dd5b2df855f4

import Definitions.hex_9d.hex_38.Def_XuZeevi_Variance_Surrogate

open MeasureTheory
noncomputable section
open XuZeevi.Variance FoundationsML.RademacherVC
open scoped ENNReal
namespace Obstruction
variable {H Z : Type*} [MeasurableSpace Z] {P : Measure Z} [IsProbabilityMeasure P]
  {loss : H → Z → ℝ} {hstar : H} {B : ℝ} {n : ℕ}

omit [IsProbabilityMeasure P] in
lemma lower (hmodel : IsLearningProblem P loss hstar B)
    (s : Fin n → Z) (r : ℝ) (hr : 0 < r) :
    0 ≤ EmpiricalRademacherComplexity
      {f ∈ excessClass loss hstar | empiricalMean s (fun z => f z ^ 2) ≤ 2 * r} s := by
  let G := {f ∈ excessClass loss hstar | empiricalMean s (fun z => f z ^ 2) ≤ 2 * r}
  have z : (0 : Z → ℝ) ∈ G := by
    refine ⟨⟨hstar,by ext; simp⟩,?_⟩
    simp [empiricalMean,NatureSLT.Consistency.empiricalRisk,hr.le]
  unfold EmpiricalRademacherComplexity
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro σ _
  let F := fun g : Z → ℝ => (1 / (n : ℝ)) * ∑ i : Fin n, (if σ i then (1 : ℝ) else -1) * g (s i)
  have b : BddAbove (F '' G) := by
    refine ⟨(1/(n:ℝ)) * ∑ _ : Fin n, 2*B,?_⟩
    rintro _ ⟨f,⟨⟨h,rfl⟩,_⟩,rfl⟩
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    have a := abs_le.mp (hmodel.2.2.1 h (s i))
    have c := abs_le.mp (hmodel.2.2.1 hstar (s i))
    split <;> linarith
  have p : (0:ℝ) ∈ F '' G := ⟨0,z,by simp [F]⟩
  exact le_csSup b p

lemma impossible (hn : 0 < n) (hmodel : IsLearningProblem P loss hstar B)
    {ψ : (Fin n → Z) → ℝ → ℝ → ℝ} (hψ : Strategy2Surrogate P loss hstar B ψ) : False := by
  let δ : ℝ := 1/2
  have hd : 0 < δ := by norm_num [δ]
  have hd' : δ < 1 := by norm_num [δ]
  have hl : 0 < Real.log (8/δ) := Real.log_pos (by norm_num [δ])
  let R := fun k : ℕ => ((k:ℝ)+1)^2*n/(2*Real.log (8/δ))
  have hr (k : ℕ) : 0 < R k := by unfold R; positivity
  let μ := sampleLaw P n
  let : IsProbabilityMeasure μ := by unfold μ sampleLaw;infer_instance
  let E (k : ℕ) := {s | (k:ℝ) ≤ ψ s (R k) δ}
  have prob (k : ℕ) : ENNReal.ofReal (1-δ) ≤ μ (E k) := by
    obtain ⟨A,_,ha,h⟩ := hψ.2.2.2 δ hd hd' (R k) (hr k)
    refine ha.trans (measure_mono ?_)
    intro s hs
    have e : 2*R k*Real.log (8/δ)/n = ((k:ℝ)+1)^2 := by unfold R;field_simp
    have v : strategyLower loss hstar B s (R k) δ ≤ ψ s (R k) δ := h s hs
    rw [strategyLower,e,Real.sqrt_sq (by positivity)] at v
    have p := lower hmodel s (R k) (hr k)
    have hb := hmodel.1
    change (k:ℝ) ≤ ψ s (R k) δ
    linarith only [v,p,show 0 ≤ 9*B*Real.log (8/δ)/n by positivity]
  let U := fun k : ℕ => ⋃ l ≥ k, E l
  have hm (k : ℕ) : MeasurableSet (U k) :=
    MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
      measurableSet_le measurable_const (hψ.2.1 (R l) δ (hr l).le hd hd')
  have anti : Antitone U := by
    intro i j hij s hs
    obtain ⟨l,hl,h⟩ := Set.mem_iUnion₂.mp hs
    exact Set.mem_iUnion₂.mpr ⟨l,hij.trans hl,h⟩
  have empty : (⋂ k, U k) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨b,hb⟩ := (hψ.1 s δ hd hd').2.2
    obtain ⟨k,hk⟩ := exists_nat_gt b
    obtain ⟨l,hl,h⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hs k)
    exact hk.not_ge ((Nat.cast_le.mpr hl).trans (le_trans h (hb (R l) (hr l).le)))
  have lb : ENNReal.ofReal (1-δ) ≤ μ (⋂ k, U k) := by
    rw [anti.measure_iInter (fun k => (hm k).nullMeasurableSet) ⟨0,measure_ne_top μ _⟩]
    exact le_iInf fun k => (prob k).trans (measure_mono (fun s hs => Set.mem_iUnion₂.mpr ⟨k,le_rfl,hs⟩))
  rw [empty,measure_empty] at lb
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hd')).not_ge lb

end Obstruction

theorem solution {H Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [IsProbabilityMeasure P] (loss : H → Z → ℝ)
    (hstar : H) (B : ℝ) (n : ℕ) (hn : 0 < n)
    (hmodel : IsLearningProblem P loss hstar B)
    (ψ : (Fin n → Z) → ℝ → ℝ → ℝ)
    (hψ : Strategy2Surrogate P loss hstar B ψ)
    (δ₁ : ℝ) (hδ : 0 < δ₁ ∧ δ₁ < 1)
    (hregular : ∀ t : (Fin n → Z) → ℝ, Measurable t →
      (∀ s, PrintedFixedPoint (fun r => 16 * B * ψ s r δ₁) (t s)) →
      MeasurableSet {s | ∀ f ∈ excessClass loss hstar,
        (∫ z, f z ^ 2 ∂P) ≤ t s ∨
        (∫ z, f z ∂P) - empiricalMean s f ≤
          ψ s (4 * empiricalMean s (fun z => f z ^ 2)) δ₁}) :
    ∃ rstar : (Fin n → Z) → ℝ, Measurable rstar ∧
      (∀ s, 0 < rstar s ∧ PrintedFixedPoint (fun r => 16 * B * ψ s r δ₁) (rstar s)) ∧
      ∃ E : Set (Fin n → Z), MeasurableSet E ∧
        (∀ s, ENNReal.ofReal (1 -
          (Real.log (max (8 * B ^ 2) (2 * rstar s) / rstar s) / Real.log 2 + 1 / 2) * δ₁)
            ≤ sampleLaw P n E) ∧
        ∀ s ∈ E, ∀ f ∈ excessClass loss hstar,
          (∫ z, f z ^ 2 ∂P) ≤ rstar s ∨
          (∫ z, f z ∂P) - empiricalMean s f ≤
            ψ s (4 * empiricalMean s (fun z => f z ^ 2)) δ₁ := by
  exact (Obstruction.impossible hn hmodel hψ).elim

end
