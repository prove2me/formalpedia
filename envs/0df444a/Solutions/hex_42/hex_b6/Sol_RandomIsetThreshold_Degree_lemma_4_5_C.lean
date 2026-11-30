-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_5_C
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:25:19.410507+00:00
-- url     : https://prove2.me/submissions/2c16cf58-273b-4d95-a9ca-52c2741a84a0

import Mathlib
import Definitions.hex_94.hex_58.Def_RandomIsetThreshold_Degree_ResamplingPath
import Theorems.hex_3b.hex_43.Thm_RandomIsetThreshold_Degree_claim_4_7
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45C
variable {n r : ℕ}
abbrev Pair (n r : ℕ) := Cube n r × Cube n r
lemma msc {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (s : Set α) : MeasurableSet s := s.to_countable.measurableSet
lemma mfun {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable α]
    [MeasurableSingletonClass α] (f : α → β) : Measurable f := measurable_of_countable f
def win (N : ℕ) (x : PathSample n r) : Fin (N+1) → Pair n r := fun i => (x.1 i, x.2 i)
lemma measurable_win (N : ℕ) : Measurable (win (n := n) (r := r) N) := by
  apply measurable_pi_lambda; intro i
  exact ((measurable_pi_apply (i:ℕ)).comp measurable_fst).prodMk
    ((measurable_pi_apply (i:ℕ)).comp measurable_snd)
noncomputable def winLaw (n r : ℕ) (p τ : unitInterval) (N : ℕ) : Measure (Fin (N+1) → Pair n r) :=
  Measure.pi (fun _ => (graphLaw n r p).prod (graphLaw n r τ))
instance winLaw_prob (p τ : unitInterval) (N : ℕ) : IsProbabilityMeasure (winLaw n r p τ N) := by
  unfold winLaw; infer_instance
def wa (N : ℕ) (w : Fin (N+1) → Pair n r) (i : ℕ) : Cube n r :=
  if h : i < N+1 then (w ⟨i, h⟩).1 else fun _ => false
def wb (N : ℕ) (w : Fin (N+1) → Pair n r) (i : ℕ) : Cube n r :=
  if h : i < N+1 then (w ⟨i, h⟩).2 else fun _ => false
lemma map_win (p τ : unitInterval) (N : ℕ) :
    (pathLaw n r p τ).map (win N) = winLaw n r p τ N := by
  classical
  apply Measure.ext_iff_singleton.mpr
  intro w
  rw [Measure.map_apply (measurable_win N) (measurableSet_singleton w)]
  have hpre : win N ⁻¹' {w} =
      (Set.pi (↑(Finset.range (N+1))) (fun i => {wa N w i})) ×ˢ
        (Set.pi ↑(Finset.range (N+1)) (fun i => {wb N w i})) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_pi,
      Finset.coe_range, Set.mem_Iio]
    constructor
    · rintro rfl
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩ <;> simp [wa, wb, win, hi]
    · rintro ⟨h1, h2⟩
      funext i
      have a1 := h1 i i.2
      have a2 := h2 i i.2
      simp only [wa, wb, i.2, dif_pos] at a1 a2
      simp [win, a1, a2]
  rw [hpre, pathLaw, Measure.prod_prod]
  erw [Measure.infinitePi_pi (μ := fun _ : ℕ => graphLaw n r p) (fun _ _ => msc _),
    Measure.infinitePi_pi (μ := fun _ : ℕ => graphLaw n r τ) (fun _ _ => msc _)]
  rw [winLaw, ← Set.univ_pi_singleton w, Measure.pi_pi]
  have hpt : ∀ i : Fin (N+1), ((graphLaw n r p).prod (graphLaw n r τ)) {w i} =
      graphLaw n r p {wa N w i} * graphLaw n r τ {wb N w i} := by
    intro i
    have : ({w i} : Set (Pair n r)) = {wa N w i} ×ˢ {wb N w i} := by
      simp [wa, wb, i.2]
    rw [this, Measure.prod_prod]
  simp_rw [hpt, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_eq_prod_range (fun i => graphLaw n r p {wa N w i}),
    Fin.prod_univ_eq_prod_range (fun i => graphLaw n r τ {wb N w i})]
lemma mp_win (p τ : unitInterval) (N : ℕ) :
    MeasurePreserving (win (n := n) (r := r) N) (pathLaw n r p τ) (winLaw n r p τ N) :=
  ⟨measurable_win N, map_win p τ N⟩
def pgW {N : ℕ} (w : Fin (N+1) → Pair n r) : ℕ → Cube n r
  | 0 => wa N w 0
  | i + 1 => resample (pgW w i) (wa N w (i+1)) (wb N w (i+1))
lemma pathGraph_eq (N : ℕ) (x : PathSample n r) :
    ∀ i, i ≤ N → pathGraph x i = pgW (win N x) i := by
  intro i
  induction i with
  | zero => intro _; simp [pathGraph, pgW, wa, win]
  | succ i ih =>
    intro hi
    rw [pathGraph, pgW, ← ih (by omega)]
    simp [wa, wb, win, show i + 1 < N + 1 by omega]
lemma measurable_pathGraph (i : ℕ) : Measurable (fun x : PathSample n r => pathGraph x i) := by
  have : (fun x : PathSample n r => pathGraph x i) = (fun w => pgW w i) ∘ win i := by
    funext x; exact pathGraph_eq i x i le_rfl
  rw [this]; exact (mfun _).comp (measurable_win i)
end L45C
end RandomIsetThreshold.Degree
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45C
variable {n r : ℕ}
lemma lintegral_bern (p : unitInterval) (φ : Bool → ℝ≥0∞) :
    ∫⁻ b, φ b ∂(bernoulliMeasure true false p) =
      ENNReal.ofReal p * φ true + ENNReal.ofReal (1 - (p : ℝ)) * φ false := by
  rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  congr 1
  · rw [ENNReal.smul_def, smul_eq_mul]; congr 1
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg p.2.1]; rfl
  · rw [ENNReal.smul_def, smul_eq_mul]; congr 1
    rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (by linarith [p.2.2])]; rfl
lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν] (s : Finset ι)
    (φ : ι → X → ℝ≥0∞) :
    ∫⁻ x, ∏ i ∈ s, φ i (x i) ∂(Measure.pi (fun _ : ι => ν)) = ∏ i ∈ s, ∫⁻ b, φ i b ∂ν := by
  have key := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi fun _ : ι => ν)
    s (fun i x => φ i (x i)) ?_ ?_
  · refine key.trans (Finset.prod_congr rfl (fun i _ => ?_))
    exact (measurePreserving_eval (fun _ => ν) i).lintegral_comp (mfun _)
  · exact iIndepFun_pi (X := fun i => φ i) (fun i => (mfun _).aemeasurable)
  · intro i; exact (mfun (φ i)).comp (measurable_pi_apply i)
noncomputable def Kop (p τ : unitInterval) (wt : Bool → ℝ≥0∞) (b : Bool) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - (τ : ℝ)) * wt b +
    ENNReal.ofReal τ * (ENNReal.ofReal p * wt true + ENNReal.ofReal (1 - (p : ℝ)) * wt false)
lemma ofReal_add_one_sub (p : unitInterval) :
    ENNReal.ofReal p + ENNReal.ofReal (1 - (p : ℝ)) = 1 := by
  rw [← ENNReal.ofReal_add p.2.1 (by linarith [p.2.2])]; simp
lemma step_prod (p τ : unitInterval) (g : Cube n r) (E : Finset (Edge n r))
    (wt : Bool → ℝ≥0∞) :
    ∫⁻ a, ∏ e ∈ E, wt (resample g a.1 a.2 e) ∂((graphLaw n r p).prod (graphLaw n r τ)) =
      ∏ e ∈ E, Kop p τ wt (g e) := by
  rw [lintegral_prod _ (mfun _).aemeasurable]
  have inner : ∀ H : Cube n r, ∫⁻ M, ∏ e ∈ E, wt (resample g H M e) ∂(graphLaw n r τ) =
      ∏ e ∈ E, (ENNReal.ofReal τ * wt (H e) + ENNReal.ofReal (1 - (τ:ℝ)) * wt (g e)) := by
    intro H
    have := lintegral_pi_prod (bernoulliMeasure true false τ) E
      (fun (e : Edge n r) (b : Bool) => wt (if b then H e else g e))
    refine this.trans (Finset.prod_congr rfl fun e _ => ?_)
    rw [lintegral_bern]; simp
  simp_rw [inner]
  have := lintegral_pi_prod (bernoulliMeasure true false p) E
      (fun (e : Edge n r) (b : Bool) => ENNReal.ofReal τ * wt b + ENNReal.ofReal (1 - (τ:ℝ)) * wt (g e))
  refine this.trans (Finset.prod_congr rfl fun e _ => ?_)
  rw [lintegral_bern]; unfold Kop
  have h1 := ofReal_add_one_sub p
  calc ENNReal.ofReal p * (ENNReal.ofReal τ * wt true + ENNReal.ofReal (1 - (τ:ℝ)) * wt (g e)) +
        ENNReal.ofReal (1 - (p:ℝ)) * (ENNReal.ofReal τ * wt false +
          ENNReal.ofReal (1 - (τ:ℝ)) * wt (g e))
      = ENNReal.ofReal τ * (ENNReal.ofReal p * wt true + ENNReal.ofReal (1 - (p:ℝ)) * wt false) +
        (ENNReal.ofReal p + ENNReal.ofReal (1 - (p:ℝ))) *
          (ENNReal.ofReal (1 - (τ:ℝ)) * wt (g e)) := by ring
    _ = _ := by rw [h1, one_mul, add_comm]
lemma onestep (p τ : unitInterval) (j : ℕ) (F : (Fin (j+1) → Pair n r) → ℝ≥0∞)
    (E : Finset (Edge n r)) (wt : Bool → ℝ≥0∞) :
    ∫⁻ x, F (win j x) * ∏ e ∈ E, wt (pathGraph x (j+1) e) ∂(pathLaw n r p τ) =
      ∫⁻ x, F (win j x) * ∏ e ∈ E, Kop p τ wt (pathGraph x j e) ∂(pathLaw n r p τ) := by
  let G : Pair n r × (Fin (j+1) → Pair n r) → ℝ≥0∞ := fun z =>
    F z.2 * ∏ e ∈ E, wt (resample (pgW z.2 j) z.1.1 z.1.2 e)
  have hL : ∀ x, F (win j x) * ∏ e ∈ E, wt (pathGraph x (j+1) e) =
      G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+2) => Pair n r) (Fin.last (j+1))
        (win (j+1) x)) := by
    intro x
    have h1 : (Fin.last (j+1)).removeNth (win (n := n) (r := r) (j+1) x) = win j x := by
      funext i; simp [Fin.removeNth, win, Fin.succAbove_last]
    simp only [G, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    rw [h1, ← pathGraph_eq j x j le_rfl]
    rfl
  simp_rw [hL]
  rw [(mp_win p τ (j+1)).lintegral_comp (f := fun w => G
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+2) => Pair n r) (Fin.last (j+1)) w))
      (mfun _), winLaw,
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (j+2) => (graphLaw n r p).prod (graphLaw n r τ)) (Fin.last (j+1))).lintegral_comp
      (mfun G),
    lintegral_prod_symm _ (mfun _).aemeasurable]
  have inner : ∀ h : Fin (j+1) → Pair n r,
      ∫⁻ a, G (a, h) ∂((graphLaw n r p).prod (graphLaw n r τ)) =
        F h * ∏ e ∈ E, Kop p τ wt (pgW h j e) := by
    intro h
    simp only [G]
    rw [lintegral_const_mul _ (mfun _), step_prod]
  simp_rw [inner]
  have := (mp_win (n := n) (r := r) p τ j).lintegral_comp
    (mfun (fun h : Fin (j+1) → Pair n r => F h * ∏ e ∈ E, Kop p τ wt (pgW h j e)))
  rw [winLaw] at this
  rw [← this]
  refine lintegral_congr fun x => ?_
  rw [← pathGraph_eq j x j le_rfl]
end L45C
end RandomIsetThreshold.Degree
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45C
variable {n r : ℕ}
lemma mstep (p τ : unitInterval) (t : ℕ) (F : (Fin (t+1) → Pair n r) → ℝ≥0∞)
    (E : Finset (Edge n r)) :
    ∀ (k : ℕ) (wt : Bool → ℝ≥0∞),
    ∫⁻ x, F (win t x) * ∏ e ∈ E, wt (pathGraph x (t+k) e) ∂(pathLaw n r p τ) =
      ∫⁻ x, F (win t x) * ∏ e ∈ E, (Kop p τ)^[k] wt (pathGraph x t e) ∂(pathLaw n r p τ) := by
  intro k
  induction k with
  | zero => intro wt; rfl
  | succ k ih =>
    intro wt
    have h := onestep p τ (t+k) (fun h => F (fun i : Fin (t+1) => h ⟨i, by have := i.2; omega⟩))
      E wt
    have hw : ∀ x : PathSample n r,
        (fun i : Fin (t+1) => win (t+k) x ⟨i, by have := i.2; omega⟩) = win t x := fun x => rfl
    simp only [hw] at h
    rw [show t + (k+1) = t + k + 1 by omega, h, ih, Function.iterate_succ_apply]
def w0 : Bool → ℝ≥0∞ := fun b => if b then 0 else 1
noncomputable def ck (p τ : unitInterval) (k : ℕ) (b : Bool) : ℝ :=
  (1 - (τ:ℝ))^k * (if b then 0 else 1) + (1 - (1 - (τ:ℝ))^k) * (1 - (p:ℝ))
lemma ck_nonneg (p τ : unitInterval) (k : ℕ) (b : Bool) : 0 ≤ ck p τ k b := by
  have h1 : 0 ≤ 1 - (τ:ℝ) := by linarith [τ.2.2]
  have h2 : (1 - (τ:ℝ))^k ≤ 1 := pow_le_one₀ h1 (by linarith [τ.2.1])
  have h3 : 0 ≤ (1 - (τ:ℝ))^k := pow_nonneg h1 k
  have h4 : 0 ≤ 1 - (p:ℝ) := by linarith [p.2.2]
  unfold ck
  cases b <;> simp <;> nlinarith
lemma Kop_ofReal (p τ : unitInterval) (c : Bool → ℝ) (hc : ∀ b, 0 ≤ c b) (b : Bool) :
    Kop p τ (fun b => ENNReal.ofReal (c b)) b =
      ENNReal.ofReal ((1 - (τ:ℝ)) * c b + τ * (p * c true + (1 - (p:ℝ)) * c false)) := by
  have h1 : 0 ≤ 1 - (τ:ℝ) := by linarith [τ.2.2]
  have hp1 : 0 ≤ 1 - (p:ℝ) := by linarith [p.2.2]
  unfold Kop
  rw [ENNReal.ofReal_add (mul_nonneg h1 (hc b))
      (mul_nonneg τ.2.1 (add_nonneg (mul_nonneg p.2.1 (hc true)) (mul_nonneg hp1 (hc false)))),
    ENNReal.ofReal_mul h1, ENNReal.ofReal_mul τ.2.1,
    ENNReal.ofReal_add (mul_nonneg p.2.1 (hc true)) (mul_nonneg hp1 (hc false)),
    ENNReal.ofReal_mul p.2.1, ENNReal.ofReal_mul hp1]
lemma iter_w0 (p τ : unitInterval) (k : ℕ) :
    (Kop p τ)^[k] w0 = fun b => ENNReal.ofReal (ck p τ k b) := by
  induction k with
  | zero => funext b; cases b <;> simp [w0, ck]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext b
    rw [Kop_ofReal p τ _ (ck_nonneg p τ k) b]
    congr 1
    cases b <;> simp [ck] <;> ring
lemma ck_le (p τ : unitInterval) (k : ℕ) (b : Bool) :
    ck p τ k b ≤ 1 - p + p * (1 - (τ:ℝ))^k := by
  have h1 : 0 ≤ 1 - (τ:ℝ) := by linarith [τ.2.2]
  have h3 : 0 ≤ (1 - (τ:ℝ))^k := pow_nonneg h1 k
  have hp := p.2.1
  have hp' := p.2.2
  unfold ck
  cases b <;> simp <;> nlinarith
lemma indep_bound (p τ : unitInterval) (t m : ℕ) (C : Set (Fin (t+1) → Pair n r))
    (E : Finset (Edge n r)) :
    pathLaw n r p τ ({x | win t x ∈ C} ∩ {x | ∀ e ∈ E, pathGraph x (t+m) e = false}) ≤
      ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ E.card * pathLaw n r p τ {x | win t x ∈ C} := by
  have hC : MeasurableSet {x : PathSample n r | win t x ∈ C} := (measurable_win t) (msc C)
  have hS : MeasurableSet ({x : PathSample n r | win t x ∈ C} ∩
      {x | ∀ e ∈ E, pathGraph x (t+m) e = false}) :=
    hC.inter ((measurable_pathGraph (t+m)) (msc {g : Cube n r | ∀ e ∈ E, g e = false}))
  rw [← lintegral_indicator_one hS]
  calc ∫⁻ x, ({x : PathSample n r | win t x ∈ C} ∩
          {x | ∀ e ∈ E, pathGraph x (t+m) e = false}).indicator 1 x ∂(pathLaw n r p τ)
      ≤ ∫⁻ x, C.indicator 1 (win t x) * ∏ e ∈ E, w0 (pathGraph x (t+m) e)
          ∂(pathLaw n r p τ) := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ ({x : PathSample n r | win t x ∈ C} ∩
          {x | ∀ e ∈ E, pathGraph x (t+m) e = false})
        · rw [Set.indicator_of_mem hx]
          obtain ⟨h1, h2⟩ := hx
          rw [Set.indicator_of_mem (show win t x ∈ C from h1)]
          have : ∏ e ∈ E, w0 (pathGraph x (t+m) e) = 1 :=
            Finset.prod_eq_one fun e he => by simp [w0, h2 e he]
          rw [this]; simp
        · rw [Set.indicator_of_notMem hx]; exact zero_le
    _ = ∫⁻ x, C.indicator 1 (win t x) * ∏ e ∈ E, (Kop p τ)^[m] w0 (pathGraph x t e)
          ∂(pathLaw n r p τ) := mstep p τ t (fun h => C.indicator 1 h) E m w0
    _ ≤ ∫⁻ x, C.indicator 1 (win t x) * ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ E.card
          ∂(pathLaw n r p τ) := by
        refine lintegral_mono fun x => ?_
        gcongr
        refine Finset.prod_le_pow_card _ _ _ fun e _ => ?_
        rw [iter_w0]
        exact ENNReal.ofReal_le_ofReal (ck_le p τ m _)
    _ = _ := by
        have hm : Measurable (fun x : PathSample n r =>
            C.indicator (1 : (Fin (t+1) → Pair n r) → ℝ≥0∞) (win t x)) :=
          (mfun (C.indicator (1 : (Fin (t+1) → Pair n r) → ℝ≥0∞))).comp (measurable_win t)
        rw [lintegral_mul_const _ hm, mul_comm]
        congr 1
        rw [← lintegral_indicator_one hC]
        rfl
end L45C
end RandomIsetThreshold.Degree
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45C
variable {n r : ℕ}
lemma lexFirst_spec (P : Finset (Fin n) → Prop) (h : ∃ I, P I) : P (lexFirst P) := by
  classical
  unfold lexFirst
  simp only
  split_ifs with hne
  · generalize_proofs h1 h2
    have := Classical.choose_spec h2
    exact (Finset.mem_filter.mp this.1).2
  · exfalso; apply hne; obtain ⟨I, hI⟩ := h; exact ⟨I, by simp [hI]⟩
noncomputable def foundO (p : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    (G : Cube n r) : Finset (Fin n) :=
  lexFirst (fun I => Independent G I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ) ∧ o G I = true)
def Bad (p : unitInterval) (ε : ℝ) (T m K : ℕ) (o : Cube n r → Finset (Fin n) → Bool)
    (g : ℕ → Cube n r) : Prop :=
  (∃ i < K, ∃ t : Fin (i+1) → ℕ, StrictMono t ∧ (∀ j, t j ≤ T - m) ∧
     ¬ (ε * scale n r p / 2 < ((foundO p ε o (g (t (Fin.last i) + m)) \
        (Finset.univ.biUnion (fun j => foundO p ε o (g (t j))))).card : ℝ))) ∧
  (∀ i ≤ T, ∃ I, Independent (g i) I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ) ∧ o (g i) I = true) ∧
  (∀ i ≤ T, ∀ I, Independent (g i) I → (I.card : ℝ) < 3 * scale n r p)
noncomputable def Uset (p : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    (g : ℕ → Cube n r) {i T : ℕ} (t : Fin (i+1) → Fin (T+1)) : Finset (Fin n) :=
  Finset.univ.biUnion (fun l => foundO p ε o (g (t l)))
lemma foundO_spec (p : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    (G : Cube n r)
    (h : ∃ I, Independent G I ∧ (1 + ε) * scale n r p ≤ (I.card : ℝ) ∧ o G I = true) :
    Independent G (foundO p ε o G) ∧ (1 + ε) * scale n r p ≤ ((foundO p ε o G).card : ℝ) ∧
      o G (foundO p ε o G) = true :=
  lexFirst_spec _ h
lemma comb_incl (p : unitInterval) (ε : ℝ) (T m K : ℕ) (hmT : m ≤ T)
    (o : Cube n r → Finset (Fin n) → Bool) (g : ℕ → Cube n r) (hB : Bad p ε T m K o g) :
    ∃ i < K, ∃ t : Fin (i+1) → Fin (T+1), (∀ l, t l ≤ t (Fin.last i)) ∧
      (t (Fin.last i) : ℕ) + m ≤ T ∧
      ∃ J : Finset (Fin n), J.card = ⌈(1 + ε / 2) * scale n r p⌉₊ ∧ J ⊆ Uset p ε o g t ∧
        (Uset p ε o g t).card ≤ K * ⌊3 * scale n r p⌋₊ ∧
        ∀ e : Edge n r, e.val ⊆ J → g ((t (Fin.last i) : ℕ) + m) e = false := by
  classical
  obtain ⟨⟨i, hiK, t, hmono, hle, hnot⟩, hE, hM⟩ := hB
  set L := scale n r p
  have htT : ∀ l, t l ≤ T := fun l => (hle l).trans (Nat.sub_le _ _)
  let t' : Fin (i+1) → Fin (T+1) := fun l => ⟨t l, by have := htT l; omega⟩
  refine ⟨i, hiK, t', fun l => hmono.monotone (Fin.le_last l), ?_, ?_⟩
  · have := hle (Fin.last i); simp only [t']; omega
  have hlast : t (Fin.last i) + m ≤ T := by have := hle (Fin.last i); omega
  set I := foundO p ε o (g (t (Fin.last i) + m)) with hIdef
  obtain ⟨hIind, hIsz, -⟩ := foundO_spec p ε o _ (hE _ hlast)
  set U := Uset p ε o g t' with hUdef
  have hUeq : U = Finset.univ.biUnion (fun j => foundO p ε o (g (t j))) := rfl
  rw [← hUeq] at hnot
  push Not at hnot
  have hcard := Finset.card_sdiff_add_card_inter I U
  have hinter : (1 + ε / 2) * L ≤ ((I ∩ U).card : ℝ) := by
    have : ((I \ U).card : ℝ) + ((I ∩ U).card : ℝ) = (I.card : ℝ) := by exact_mod_cast hcard
    linarith
  have ha : ⌈(1 + ε / 2) * L⌉₊ ≤ (I ∩ U).card := Nat.ceil_le.mpr hinter
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq ha
  refine ⟨J, hJcard, fun v hv => (Finset.mem_inter.mp (hJsub hv)).2, ?_, ?_⟩
  · calc U.card ≤ ∑ l, (foundO p ε o (g (t' l))).card := Finset.card_biUnion_le
      _ ≤ ∑ _l : Fin (i+1), ⌊3 * L⌋₊ := by
          refine Finset.sum_le_sum fun l _ => ?_
          obtain ⟨hind, -, -⟩ := foundO_spec p ε o _ (hE _ (htT l))
          exact Nat.le_floor (hM _ (htT l) _ hind).le
      _ = (i+1) * ⌊3 * L⌋₊ := by simp
      _ ≤ K * ⌊3 * L⌋₊ := Nat.mul_le_mul_right _ (by omega)
  · intro e he
    have hsub : e.val ⊆ I := fun v hv => (Finset.mem_inter.mp (hJsub (he hv))).1
    by_contra hc
    exact hIind e (by simpa using hc) hsub
lemma card_edges_sub (J : Finset (Fin n)) :
    (Finset.univ.filter (fun e : Edge n r => e.val ⊆ J)).card = J.card.choose r := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact Finset.mem_powersetCard.mpr ⟨he, e.2⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro s hs
    obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.mp hs
    exact ⟨⟨s, h2⟩, by simp [h1], rfl⟩
lemma count_sub (U : Finset (Fin n)) (a N : ℕ) (hU : U.card ≤ N) :
    ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
      (if J ⊆ U then (1 : ℝ≥0∞) else 0) ≤ (N.choose a : ℝ≥0∞) := by
  classical
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.powersetCard a Finset.univ).filter (fun J => J ⊆ U) = Finset.powersetCard a U := by
    ext J; simp [Finset.mem_powersetCard]; tauto
  rw [this, Finset.card_powersetCard]
  exact_mod_cast Nat.choose_le_choose a hU
end L45C
end RandomIsetThreshold.Degree
open scoped Nat
namespace RandomIsetThreshold.Degree
namespace L45C
lemma count_le (K T : ℕ) (hT : 3 ≤ T) : K * (T+1)^K ≤ T^(2*K) := by
  have h1 : 2 * (T+1) ≤ T^2 := by nlinarith
  have h2 : K ≤ 2^K := (Nat.lt_two_pow_self).le
  calc K * (T+1)^K ≤ 2^K * (T+1)^K := Nat.mul_le_mul_right _ h2
    _ = (2*(T+1))^K := by rw [mul_pow]
    _ ≤ (T^2)^K := Nat.pow_le_pow_left h1 K
    _ = T^(2*K) := by rw [← pow_mul]
lemma choose_mul_fact_ge (a r : ℕ) (hr : 1 ≤ r) (har : r ≤ a) :
    a * (a + 1 - r)^(r-1) ≤ r ! * a.choose r := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rw [Nat.succ_descFactorial_succ]
  have := Nat.pow_sub_le_descFactorial b s
  have e : b + 1 + 1 - (s + 1) = b + 1 - s := by omega
  rw [e, show s + 1 - 1 = s by omega]
  exact Nat.mul_le_mul_left _ this
lemma choose_ge_real (a r : ℕ) (hr : 1 ≤ r) (L : ℝ) (hL : 0 ≤ L) (haL : L + r ≤ a) :
    (a : ℝ) * L^(r-1) ≤ (r ! : ℝ) * (a.choose r : ℝ) := by
  have hra : r ≤ a := by
    have : (r : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hn := choose_mul_fact_ge a r hr hra
  have hn' : (a : ℝ) * ((a + 1 - r : ℕ) : ℝ)^(r-1) ≤ (r ! : ℝ) * (a.choose r : ℝ) := by
    exact_mod_cast hn
  have hc : ((a + 1 - r : ℕ) : ℝ) = (a : ℝ) + 1 - r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hc] at hn'
  refine le_trans ?_ hn'
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg a)
  exact pow_le_pow_left₀ hL (by linarith) _
lemma fact_eq (r : ℕ) (hr : 2 ≤ r) :
    ((r ! : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) * ((r - 2)! : ℝ) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  rw [show s + 2 - 2 = s by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring
lemma num_bound (r : ℕ) (hr : 2 ≤ r) (L ℓ lb q : ℝ) (K T N a : ℕ)
    (hL : 0 < L) (hℓ : 0 ≤ ℓ) (hlb : 0 < lb)
    (hF2 : L^(r-1) * lb = ((r-2)! : ℝ) * ℓ)
    (hq0 : 0 ≤ q) (hq : q ≤ Real.exp (-lb/2))
    (hN : (N:ℝ) ≤ 3 * K * L) (haL : L + r ≤ a)
    (hKℓ : Real.log (3 * K * Real.exp 1) ≤ ℓ / (4 * r * (r-1)))
    (hK : 1 ≤ K) (hT : 3 ≤ T) :
    (K:ℝ) * (T+1)^K * (q^(a.choose r) * N.choose a) ≤
      (T:ℝ)^(2*K) * Real.exp (-ℓ * L / (4 * (r:ℝ) * ((r:ℝ) - 1))) := by
  have hr1 : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  have hrr : 0 < (r:ℝ) * ((r:ℝ) - 1) := by nlinarith
  have hapos : (0:ℝ) < a := by linarith [show (0:ℝ) ≤ r from Nat.cast_nonneg r]
  have hfpos : (0:ℝ) < ((r-2)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [show 4 * (r:ℝ) * ((r:ℝ) - 1) = 4 * ((r:ℝ) * ((r:ℝ) - 1)) by ring] at hKℓ
  have hA : q^(a.choose r) ≤ Real.exp (-(a * ℓ) / (2 * ((r:ℝ) * ((r:ℝ) - 1)))) := by
    calc q^(a.choose r) ≤ (Real.exp (-lb/2))^(a.choose r) := pow_le_pow_left₀ hq0 hq _
      _ = Real.exp ((a.choose r : ℝ) * (-lb/2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hc := choose_ge_real a r (by omega) L hL.le haL
        rw [fact_eq r hr] at hc
        have key : (a : ℝ) * ℓ / (2 * ((r:ℝ) * ((r:ℝ) - 1))) ≤ (a.choose r : ℝ) * (lb / 2) := by
          have e1 : (a : ℝ) * ℓ = (a : ℝ) * (L^(r-1) * lb) / ((r-2)! : ℝ) := by
            rw [hF2]; field_simp
          rw [e1, div_div, ← sub_nonneg]
          have : (a.choose r : ℝ) * (lb / 2) - (a:ℝ) * (L^(r-1) * lb) /
              (((r-2)! : ℝ) * (2 * ((r:ℝ) * ((r:ℝ) - 1)))) =
              lb / (2 * ((r:ℝ) * ((r:ℝ) - 1) * ((r-2)! : ℝ))) *
                ((r:ℝ) * ((r:ℝ) - 1) * ((r-2)! : ℝ) * (a.choose r : ℝ) - (a:ℝ) * L^(r-1)) := by
            have hr1' : (r:ℝ) - 1 ≠ 0 := by linarith
            have hr0 : (r:ℝ) ≠ 0 := by linarith
            field_simp
          rw [this]
          apply mul_nonneg (div_nonneg hlb.le (by positivity)); linarith
        rw [neg_div, neg_div, mul_neg]
        linarith
  have hB : (N.choose a : ℝ) ≤ Real.exp ((a:ℝ) * ℓ / (4 * ((r:ℝ) * ((r:ℝ) - 1)))) := by
    have h1 : (N.choose a : ℝ) ≤ (N:ℝ)^a / (a ! : ℝ) := Nat.choose_le_pow_div a N
    have h2 : (a:ℝ)^a / (a ! : ℝ) ≤ Real.exp a := Real.pow_div_factorial_le_exp (a:ℝ) hapos.le a
    have h3 : (N:ℝ) ≤ 3 * K * a := by
      have : (3 * K * L : ℝ) ≤ 3 * K * a := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [show (0:ℝ) ≤ r from Nat.cast_nonneg r]
      linarith
    have h4 : (N:ℝ)^a / (a ! : ℝ) ≤ (3 * K)^a * ((a:ℝ)^a / (a ! : ℝ)) := by
      rw [← mul_div_assoc, ← mul_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    have h5 : ((3:ℝ) * K)^a * Real.exp a = Real.exp ((a:ℝ) * Real.log (3 * K * Real.exp 1)) := by
      have hK0 : (0:ℝ) < 3 * K := by
        have : (1:ℝ) ≤ K := by exact_mod_cast hK
        linarith
      rw [Real.log_mul hK0.ne' (Real.exp_pos 1).ne', Real.log_exp, mul_add, mul_one, Real.exp_add,
        Real.exp_nat_mul, Real.exp_log hK0]
    calc (N.choose a : ℝ) ≤ (3 * K)^a * ((a:ℝ)^a / (a ! : ℝ)) := h1.trans h4
      _ ≤ ((3:ℝ) * K)^a * Real.exp a := by gcongr
      _ = Real.exp ((a:ℝ) * Real.log (3 * K * Real.exp 1)) := h5
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hKℓ hapos.le
  have hC : q^(a.choose r) * (N.choose a : ℝ) ≤ Real.exp (-ℓ * L / (4 * (r:ℝ) * ((r:ℝ) - 1))) := by
    calc q^(a.choose r) * (N.choose a : ℝ)
        ≤ Real.exp (-(a * ℓ) / (2 * ((r:ℝ) * ((r:ℝ) - 1)))) *
            Real.exp ((a:ℝ) * ℓ / (4 * ((r:ℝ) * ((r:ℝ) - 1)))) :=
          mul_le_mul hA hB (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-((a:ℝ) * ℓ) / (4 * ((r:ℝ) * ((r:ℝ) - 1)))) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [show 4 * (r:ℝ) * ((r:ℝ) - 1) = 4 * ((r:ℝ) * ((r:ℝ) - 1)) by ring]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : L ≤ a := by linarith [show (0:ℝ) ≤ r from Nat.cast_nonneg r]
          nlinarith
  have hD : (K:ℝ) * (T+1)^K ≤ (T:ℝ)^(2*K) := by exact_mod_cast count_le K T hT
  calc (K:ℝ) * (T+1)^K * (q^(a.choose r) * N.choose a)
      ≤ (T:ℝ)^(2*K) * (q^(a.choose r) * N.choose a) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
end L45C
end RandomIsetThreshold.Degree
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45C
variable {n r : ℕ}
noncomputable def EJ (r : ℕ) (J : Finset (Fin n)) : Finset (Edge n r) :=
  Finset.univ.filter (fun e : Edge n r => e.val ⊆ J)
noncomputable def UW (p : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    {i T : ℕ} (t : Fin (i+1) → Fin (T+1)) (h : Fin ((t (Fin.last i) : ℕ) + 1) → Pair n r) :
    Finset (Fin n) :=
  Finset.univ.biUnion (fun l => foundO p ε o (pgW h (t l)))
def CW (p : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    {i T : ℕ} (t : Fin (i+1) → Fin (T+1)) (N : ℕ) (J : Finset (Fin n)) :
    Set (Fin ((t (Fin.last i) : ℕ) + 1) → Pair n r) :=
  {h | J ⊆ UW p ε o t h ∧ (UW p ε o t h).card ≤ N}
def SW (p : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    {i T : ℕ} (t : Fin (i+1) → Fin (T+1)) (m N : ℕ) (J : Finset (Fin n)) : Set (PathSample n r) :=
  {x | win (t (Fin.last i) : ℕ) x ∈ CW p ε o t N J} ∩
    {x | ∀ e ∈ EJ r J, pathGraph x ((t (Fin.last i) : ℕ) + m) e = false}
lemma bad_incl (p : unitInterval) (ε : ℝ) (T m K : ℕ) (hmT : m ≤ T)
    (o : Cube n r → Finset (Fin n) → Bool) (x : PathSample n r)
    (hB : Bad p ε T m K o (pathGraph x)) :
    x ∈ ⋃ i ∈ Finset.range K, ⋃ t : Fin (i+1) → Fin (T+1),
      ⋃ J ∈ Finset.powersetCard ⌈(1 + ε / 2) * scale n r p⌉₊ (Finset.univ : Finset (Fin n)),
        SW p ε o t m (K * ⌊3 * scale n r p⌋₊) J := by
  obtain ⟨i, hiK, t, htl, -, J, hJc, hJU, hUc, hE⟩ := comb_incl p ε T m K hmT o (pathGraph x) hB
  have hU : UW p ε o t (win (t (Fin.last i) : ℕ) x) = Uset p ε o (pathGraph x) t := by
    unfold UW Uset
    refine Finset.biUnion_congr rfl fun l _ => ?_
    rw [← pathGraph_eq _ x _ (htl l)]
  simp only [Set.mem_iUnion]
  refine ⟨i, Finset.mem_range.mpr hiK, t, J,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJc⟩, ?_, ?_⟩
  · show J ⊆ UW p ε o t _ ∧ (UW p ε o t _).card ≤ _
    rw [hU]; exact ⟨hJU, hUc⟩
  · intro e he
    simp only [EJ, Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact hE e he
lemma sum_SW (p τ : unitInterval) (ε : ℝ) (o : Cube n r → Finset (Fin n) → Bool)
    {i T : ℕ} (t : Fin (i+1) → Fin (T+1)) (m N a : ℕ) :
    ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)), pathLaw n r p τ (SW p ε o t m N J) ≤
      ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ (a.choose r) * (N.choose a : ℝ≥0∞) := by
  set s := (t (Fin.last i) : ℕ)
  calc ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)), pathLaw n r p τ (SW p ε o t m N J)
      ≤ ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
          ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ (a.choose r) *
            pathLaw n r p τ {x | win s x ∈ CW p ε o t N J} := by
        refine Finset.sum_le_sum fun J hJ => ?_
        have hc : (EJ r J).card = a.choose r := by
          rw [EJ, card_edges_sub, (Finset.mem_powersetCard.mp hJ).2]
        have := indep_bound p τ s m (CW p ε o t N J) (EJ r J)
        rw [hc] at this
        exact this
    _ = ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ (a.choose r) *
          ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
            pathLaw n r p τ {x | win s x ∈ CW p ε o t N J} := by rw [Finset.mul_sum]
    _ ≤ _ := by
        gcongr
        have hrw : ∀ J, pathLaw n r p τ {x | win s x ∈ CW p ε o t N J} =
            ∫⁻ x, (CW p ε o t N J).indicator 1 (win s x) ∂(pathLaw n r p τ) := by
          intro J
          have hm : MeasurableSet {x : PathSample n r | win s x ∈ CW p ε o t N J} :=
            (measurable_win s) (msc (CW p ε o t N J))
          rw [← lintegral_indicator_one hm]
          rfl
        simp_rw [hrw]
        have hmeas : ∀ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
            Measurable (fun x => (CW p ε o t N J).indicator
              (1 : (Fin (s + 1) → Pair n r) → ℝ≥0∞) (win s x)) :=
          fun J _ => (mfun ((CW p ε o t N J).indicator
            (1 : (Fin (s + 1) → Pair n r) → ℝ≥0∞))).comp (measurable_win s)
        rw [← lintegral_finsetSum _ hmeas]
        calc ∫⁻ x, ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)),
              (CW p ε o t N J).indicator 1 (win s x) ∂(pathLaw n r p τ)
            ≤ ∫⁻ _x, (N.choose a : ℝ≥0∞) ∂(pathLaw n r p τ) := by
              refine lintegral_mono fun x => ?_
              by_cases hUc : (UW p ε o t (win s x)).card ≤ N
              · have : ∀ J, (CW p ε o t N J).indicator (1 : (Fin (s + 1) → Pair n r) → ℝ≥0∞) (win s x) =
                    if J ⊆ UW p ε o t (win s x) then 1 else 0 := by
                  intro J
                  by_cases hJ : J ⊆ UW p ε o t (win s x)
                  · rw [Set.indicator_of_mem (show win s x ∈ CW p ε o t N J from ⟨hJ, hUc⟩), if_pos hJ]
                    rfl
                  · rw [Set.indicator_of_notMem (fun h => hJ h.1), if_neg hJ]
                simp_rw [this]
                exact count_sub _ a N hUc
              · have : ∀ J, (CW p ε o t N J).indicator (1 : (Fin (s + 1) → Pair n r) → ℝ≥0∞) (win s x) = 0 :=
                  fun J => Set.indicator_of_notMem (fun h => hUc h.2) _
                simp_rw [this]
                simp
          _ = _ := by simp
lemma oracle_bound (p τ : unitInterval) (ε : ℝ) (T m K : ℕ) (hmT : m ≤ T)
    (o : Cube n r → Finset (Fin n) → Bool) :
    pathLaw n r p τ {x | Bad p ε T m K o (pathGraph x)} ≤
      ((K * (T+1)^K : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ ((⌈(1 + ε / 2) * scale n r p⌉₊).choose r) *
          ((K * ⌊3 * scale n r p⌋₊).choose ⌈(1 + ε / 2) * scale n r p⌉₊ : ℝ≥0∞)) := by
  set a := ⌈(1 + ε / 2) * scale n r p⌉₊
  set N := K * ⌊3 * scale n r p⌋₊
  set c := ENNReal.ofReal (1 - p + p * (1 - (τ:ℝ))^m) ^ (a.choose r) * (N.choose a : ℝ≥0∞)
  calc pathLaw n r p τ {x | Bad p ε T m K o (pathGraph x)}
      ≤ pathLaw n r p τ (⋃ i ∈ Finset.range K, ⋃ t : Fin (i+1) → Fin (T+1),
          ⋃ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)), SW p ε o t m N J) :=
        measure_mono (fun x hx => bad_incl p ε T m K hmT o x hx)
    _ ≤ ∑ i ∈ Finset.range K, ∑ t : Fin (i+1) → Fin (T+1),
          ∑ J ∈ Finset.powersetCard a (Finset.univ : Finset (Fin n)), pathLaw n r p τ (SW p ε o t m N J) := by
        refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range K, ∑ _t : Fin (i+1) → Fin (T+1), c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => sum_SW p τ ε o t m N a
    _ = ∑ i ∈ Finset.range K, (((T+1)^(i+1) : ℕ) : ℝ≥0∞) * c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ ∑ _i ∈ Finset.range K, (((T+1)^K : ℕ) : ℝ≥0∞) * c := by
        refine Finset.sum_le_sum fun i hi => ?_
        have : (T+1)^(i+1) ≤ (T+1)^K :=
          Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.mp hi; omega)
        gcongr
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        push_cast; ring
end L45C
end RandomIsetThreshold.Degree
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree
namespace L45C
variable {n r : ℕ}
lemma Bad_congr (p : unitInterval) (ε : ℝ) (T m K : ℕ) (hmT : m ≤ T)
    (o : Cube n r → Finset (Fin n) → Bool) (g g' : ℕ → Cube n r) (hg : ∀ i ≤ T, g i = g' i)
    (hB : Bad p ε T m K o g) : Bad p ε T m K o g' := by
  obtain ⟨⟨i, hiK, t, hmono, hle, hnot⟩, hE, hM⟩ := hB
  refine ⟨⟨i, hiK, t, hmono, hle, ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
  · have h1 : g (t (Fin.last i) + m) = g' (t (Fin.last i) + m) :=
      hg _ (by have := hle (Fin.last i); omega)
    have h2 : ∀ j, g (t j) = g' (t j) := fun j => hg _ (by have := hle j; omega)
    rw [← h1]; simp only [← h2]; exact hnot
  · rw [← hg j hj]; exact hE j hj
  · rw [← hg j hj]; exact hM j hj
noncomputable def beta {Ω : Type*} (ε : ℝ) (f : Cube n r → Ω → Vector n) (s : Ω) :
    Cube n r → Finset (Fin n) → Bool := by
  classical
  exact fun G I => decide (Close (tolerance ε) (f G s) I)
lemma beta_iff {Ω : Type*} (ε : ℝ) (f : Cube n r → Ω → Vector n) (s : Ω) (G : Cube n r)
    (I : Finset (Fin n)) : beta ε f s G I = true ↔ Close (tolerance ε) (f G s) I := by
  unfold beta; simp
lemma measurable_beta {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (f : Cube n r → Ω → Vector n)
    (hf : SeedMeasurable f) : Measurable (beta ε f) := by
  rw [measurable_pi_iff]; intro G
  rw [measurable_pi_iff]; intro I
  apply measurable_to_bool
  have : (fun s => beta ε f s G I) ⁻¹' {true} =
      {s | sqDist (f G s) (indicator I) ≤ tolerance ε * I.card} := by
    ext s; simp only [Set.mem_preimage, Set.mem_singleton_iff, beta_iff, Close, Set.mem_ofPred_eq]
  rw [this]
  apply measurableSet_le _ measurable_const
  unfold sqDist
  refine Finset.measurable_sum _ fun v _ => ?_
  exact (((measurable_pi_apply v).comp (hf G)).sub measurable_const).pow_const 2
lemma foundSet_eq {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (ε : ℝ)
    (f : Cube n r → Ω → Vector n) (G : Cube n r) (s : Ω) :
    foundSet p ε f G s = foundO p ε (beta ε f s) G := by
  unfold foundSet foundO; congr 1; funext I; simp only [beta_iff]
lemma mem_bad {Ω : Type*} [MeasurableSpace Ω] (p : unitInterval) (ε κ : ℝ)
    (f : Cube n r → Ω → Vector n) (z : PathSample n r × Ω)
    (hz : z ∈ (eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) :
    Bad p ε (horizon n r p ε κ) (blockLength n r p κ) (blockCount ε) (beta ε f z.2)
      (pathGraph z.1) := by
  obtain ⟨⟨hC, hE⟩, hM⟩ := hz
  refine ⟨?_, ?_, hM⟩
  · rw [Set.mem_compl_iff] at hC
    unfold eventC at hC
    simp only [Set.mem_ofPred_eq] at hC
    push Not at hC
    obtain ⟨i, hi, t, hmono, hle, hcard⟩ := hC
    refine ⟨i, hi, t, hmono, hle, ?_⟩
    simp only [foundSet_eq] at hcard
    push Not
    convert hcard using 1
  · intro i hi
    obtain ⟨I, h1, h2, h3⟩ := hE i hi
    exact ⟨I, h1, h2, (beta_iff ε f z.2 _ I).mpr h3⟩
lemma q_bound (P τ : ℝ) (m : ℕ) (hp0 : 0 < P) (hp1 : P < 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hm : Real.log (Real.exp 1 / (1 - P)) ≤ τ * m) :
    1 - P + P * (1 - τ)^m ≤ Real.exp (-(-Real.log (1 - P)) / 2) := by
  have hP' : 0 < 1 - P := by linarith
  have h1 : (1 - τ)^m ≤ Real.exp (-τ * m) := by
    rw [show -τ * m = m * (-τ) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-τ)]) m
  have h2 : Real.exp (-τ * m) ≤ (1 - P) / Real.exp 1 := by
    have : Real.exp (-τ * m) ≤ Real.exp (-Real.log (Real.exp 1 / (1 - P))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (div_pos (Real.exp_pos 1) hP'), inv_div] at this
    exact this
  set s := Real.exp (-(-Real.log (1 - P)) / 2) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hs2 : s^2 = 1 - P := by
    rw [hs, ← Real.exp_nat_mul]
    rw [show ((2:ℕ):ℝ) * (-(-Real.log (1 - P)) / 2) = Real.log (1 - P) by push_cast; ring,
      Real.exp_log hP']
  have hs1 : s ≤ 1 := by nlinarith
  have he : 2 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hpow : (1 - τ)^m ≤ s^2 / Real.exp 1 := by rw [hs2]; linarith
  have key : (1 - s^2) * (s^2 / Real.exp 1) ≤ s - s^2 := by
    rw [mul_div_assoc', div_le_iff₀ (Real.exp_pos 1)]
    have : 0 ≤ Real.exp 1 - s - s^2 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hs0.le (sub_nonneg.2 hs1)) this]
  have hPeq : P = 1 - s^2 := by linarith
  calc 1 - P + P * (1 - τ)^m ≤ 1 - P + P * (s^2 / Real.exp 1) := by gcongr
    _ = s^2 + (1 - s^2) * (s^2 / Real.exp 1) := by rw [hPeq]; ring
    _ ≤ s := by linarith
lemma scale_pow (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval)
    (hℓ : 0 ≤ Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))) (hlb : 0 < -Real.log (1 - (p : ℝ))) :
    scale n r p ^ (r - 1) * (-Real.log (1 - (p : ℝ))) =
      ((r - 2).factorial : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ)) := by
  unfold scale
  set B := ((r - 2).factorial : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ)) /
    (-Real.log (1 - (p : ℝ))) with hB
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg (by positivity) hℓ) hlb.le
  rw [show Real.rpow B (1 / ((r:ℝ) - 1)) = B ^ (1 / ((r:ℝ) - 1)) from rfl, ← Real.rpow_natCast,
    ← Real.rpow_mul hB0]
  have hr1 : (r:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have : (1 / ((r:ℝ) - 1)) * ((r - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  rw [this, Real.rpow_one, hB, div_mul_cancel₀ _ hlb.ne']
end L45C
end RandomIsetThreshold.Degree
open MeasureTheory
open scoped ENNReal BigOperators
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.L45C
universe u_lemma_4_5_C
theorem solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5_C) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ ((eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) ≤
        (T : ℝ) ^ (2 * K) * Real.exp (-ell * L / (4 * (r : ℝ) * ((r : ℝ) - 1))) := by
  obtain ⟨d₁, hd₁, ξ₁, hξ₁, n₀, -, hcl⟩ := claim_4_7 r hr ε hε.1
  refine ⟨max d₁ (Real.exp (4 * r * (r - 1) * Real.log (3 * (blockCount ε : ℝ) * Real.exp 1))),
    le_trans hd₁ (le_max_left _ _), min ξ₁ (1/2), lt_min hξ₁ (by norm_num), min_le_right _ _,
    max n₀ 4, le_max_right _ _, ?_⟩
  intro d ξ hd hξ hξ' n hn p hreg κ hκ hτ Ω _ μ _ f hf
  intro T K L ell
  have hd1 : d₁ ≤ d := le_trans (le_max_left _ _) hd
  have hd2 : Real.exp (4 * r * (r - 1) * Real.log (3 * (K : ℝ) * Real.exp 1)) ≤ d :=
    le_trans (le_max_right _ _) hd
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hcl' := hcl d ξ hd1 hξ (le_trans hξ' (min_le_left _ _)) n hn0 p hreg
  have hr2 : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hn4' : (4:ℝ) ≤ n := by exact_mod_cast hn4
  have hnpos : (0:ℝ) < n := by linarith
  have hnr : (0:ℝ) < (n:ℝ)^(r-1) := pow_pos hnpos _
  have he1 : (1:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hdpos : 0 < d := by linarith
  have hp0 : 0 < (p:ℝ) := lt_of_lt_of_le (div_pos hdpos hnr) hreg.1
  have hp1 : (p:ℝ) < 1 := by
    have := Real.rpow_pos_of_pos hnpos (-ξ)
    have h2 := hreg.2
    change (p:ℝ) ≤ 1 - (n:ℝ) ^ (-ξ) at h2
    linarith
  have hdp : d ≤ (n:ℝ)^(r-1) * p := by
    have := hreg.1; rwa [div_le_iff₀ hnr, mul_comm] at this
  have hℓd : Real.log d ≤ ell := Real.log_le_log hdpos hdp
  have hld0 : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hℓ0 : 0 ≤ ell := le_trans hld0 hℓd
  have hrr : 0 < 4 * (r:ℝ) * ((r:ℝ) - 1) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hKℓ : Real.log (3 * (K:ℝ) * Real.exp 1) ≤ ell / (4 * (r:ℝ) * ((r:ℝ) - 1)) := by
    rw [le_div_iff₀ hrr]
    have := Real.log_le_log (Real.exp_pos _) hd2
    rw [Real.log_exp] at this
    linarith
  have hrp0 : 0 < Real.rpow (p:ℝ) (1 / ((r:ℝ) - 1)) := Real.rpow_pos_of_pos hp0 _
  have hrp1 : Real.rpow (p:ℝ) (1 / ((r:ℝ) - 1)) ≤ 1 :=
    Real.rpow_le_one hp0.le hp1.le (by apply div_nonneg <;> linarith)
  have h4er : 0 < 4 * Real.exp 1 * (r:ℝ) := by positivity
  have hbig : 4 * Real.exp 1 * (r:ℝ) ≤ 4 * Real.exp 1 * (r:ℝ) / Real.rpow (p:ℝ) (1 / ((r:ℝ) - 1)) :=
    le_div_self h4er.le hrp0 hrp1
  have hL : 0 < L := by
    have := le_trans hcl' (min_le_left _ _)
    have := div_pos h4er hrp0
    linarith
  have hεL : 4 * Real.exp 1 * (r:ℝ) ≤ ε * L := le_trans hbig (le_trans hcl' (min_le_right _ _))
  have hlb : 0 < -Real.log (1 - (p:ℝ)) := by
    have := Real.log_neg (by linarith : (0:ℝ) < 1 - p) (by linarith); linarith
  have hF2 : L^(r-1) * (-Real.log (1 - (p:ℝ))) = (((r-2).factorial : ℕ) : ℝ) * ell :=
    scale_pow n r hr p hℓ0 hlb
  have hκ1 : 1 < 1 / κ := by
    rw [lt_div_iff₀ hκ.1, one_mul]
    have : 1 / Real.exp 1 ≤ 1 := by rw [div_le_one (Real.exp_pos 1)]; exact he1
    linarith [hκ.2]
  have hτpos : 0 < noiseRate n r p κ := by
    unfold noiseRate
    exact div_pos (Real.log_pos hκ1) (mul_pos hp0 (pow_pos hL _))
  have hrate : ((rateParameter n r p κ : unitInterval) : ℝ) = noiseRate n r p κ := by
    show max 0 (min 1 (noiseRate n r p κ)) = noiseRate n r p κ
    rw [min_eq_right (by linarith), max_eq_right hτpos.le]
  set m := blockLength n r p κ with hmdef
  have hX : 0 < Real.log (Real.exp 1 / (1 - (p:ℝ))) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by linarith), one_mul]; linarith
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
    (Nat.ceil_pos.mpr (div_pos hX hτpos)))
  have hmX : Real.log (Real.exp 1 / (1 - (p:ℝ))) ≤ noiseRate n r p κ * m := by
    have := Nat.le_ceil (Real.log (Real.exp 1 / (1 - (p:ℝ))) / noiseRate n r p κ)
    rw [div_le_iff₀ hτpos] at this
    have e : (blockLength n r p κ : ℝ) = (⌈Real.log (Real.exp 1 / (1 - (p:ℝ))) /
      noiseRate n r p κ⌉₊ : ℕ) := rfl
    rw [hmdef, e]; linarith
  have hK192 : 192 ≤ K := by
    have h : (192:ℝ) ≤ 192 / ε^2 := by
      rw [le_div_iff₀ (pow_pos hε.1 2)]; nlinarith [hε.1, hε.2]
    have := le_trans h (Nat.le_ceil (192 / ε^2))
    have : (192:ℝ) ≤ (K:ℝ) := this
    exact_mod_cast this
  have hTdef : T = m * K := rfl
  have hT3 : 3 ≤ T := by
    have h1 : 3 ≤ m * K := le_trans (by omega : 3 ≤ 1 * K) (Nat.mul_le_mul_right K hm1)
    exact h1
  have hmT : m ≤ T := by
    have h1 : m ≤ m * K := Nat.le_mul_of_pos_right m (by omega)
    exact h1
  set τ := rateParameter n r p κ with hτdef
  set q : ℝ := 1 - p + p * (1 - (τ:ℝ))^m with hqdef
  have hq0 : 0 ≤ q := by
    have h1 : 0 ≤ 1 - (τ:ℝ) := by linarith [τ.2.2]
    exact add_nonneg (sub_nonneg.2 p.2.2) (mul_nonneg p.2.1 (pow_nonneg h1 m))
  have hq : q ≤ Real.exp (-(-Real.log (1 - (p:ℝ))) / 2) := by
    rw [hqdef, hrate]
    exact q_bound p (noiseRate n r p κ) m hp0 hp1 hτpos (by linarith) hmX
  set a := ⌈(1 + ε / 2) * L⌉₊ with hadef
  set N := K * ⌊3 * L⌋₊ with hNdef
  have haL : L + r ≤ a := by
    have h1 := Nat.le_ceil ((1 + ε / 2) * L)
    have h2 : (r:ℝ) ≤ Real.exp 1 * r := le_mul_of_one_le_left (by positivity) he1
    have h3 : (a:ℝ) = (⌈(1 + ε / 2) * L⌉₊ : ℕ) := rfl
    rw [h3]
    linarith
  have hN : (N:ℝ) ≤ 3 * K * L := by
    rw [hNdef]; push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ 3 * L by linarith)
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have := mul_le_mul_of_nonneg_left this hK0
    linarith
  have hens : IsProbabilityMeasure (ensembleLaw n r p κ) := by unfold ensembleLaw; infer_instance
  let ext : (Fin (T+1) → Cube n r) → ℕ → Cube n r :=
    fun h i => if hi : i < T + 1 then h ⟨i, hi⟩ else fun _ => false
  let Φ : PathSample n r × Ω → (Fin (T+1) → Cube n r) × (Cube n r → Finset (Fin n) → Bool) :=
    fun z => (fun i => pathGraph z.1 (i : ℕ), beta ε f z.2)
  have hΦ : Measurable Φ := by
    have h1 : Measurable (fun z : PathSample n r × Ω => fun i : Fin (T+1) => pathGraph z.1 (i : ℕ)) :=
      measurable_pi_lambda _ (fun i => (measurable_pathGraph (n := n) (r := r) (i : ℕ)).comp
        measurable_fst)
    exact h1.prodMk ((measurable_beta ε f hf).comp measurable_snd)
  let S : Set ((Fin (T+1) → Cube n r) × (Cube n r → Finset (Fin n) → Bool)) :=
    {w | Bad p ε T m K w.2 (ext w.1)}
  have hA' : MeasurableSet (Φ ⁻¹' S) := hΦ (msc S)
  have hext : ∀ x : PathSample n r, ∀ i ≤ T,
      pathGraph x i = ext (fun j : Fin (T+1) => pathGraph x (j : ℕ)) i := by
    intro x i hi
    simp only [ext, dif_pos (show i < T + 1 by omega)]
  set c : ℝ≥0∞ := ((K * (T+1)^K : ℕ) : ℝ≥0∞) *
    (ENNReal.ofReal q ^ (a.choose r) * (N.choose a : ℝ≥0∞)) with hcdef
  have hsub : (eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ ⊆ Φ ⁻¹' S := fun z hz =>
    Bad_congr p ε T m K hmT _ _ _ (hext z.1) (mem_bad p ε κ f z hz)
  have hslice : ∀ s : Ω, ensembleLaw n r p κ ((fun x => (x, s)) ⁻¹' (Φ ⁻¹' S)) ≤ c := by
    intro s
    refine le_trans (measure_mono (μ := pathLaw n r p τ) (s := (fun x => (x, s)) ⁻¹' (Φ ⁻¹' S))
      (t := {x | Bad p ε T m K (beta ε f s) (pathGraph x)}) fun x hx => ?_) ?_
    · exact Bad_congr p ε T m K hmT _ _ _ (fun i hi => (hext x i hi).symm) hx
    · exact oracle_bound p τ ε T m K hmT (beta ε f s)
  have hmain : ((ensembleLaw n r p κ).prod μ)
      ((eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) ≤ c := by
    calc _ ≤ ((ensembleLaw n r p κ).prod μ) (Φ ⁻¹' S) := measure_mono hsub
      _ = ∫⁻ s, ensembleLaw n r p κ ((fun x => (x, s)) ⁻¹' (Φ ⁻¹' S)) ∂μ :=
          Measure.prod_apply_symm hA'
      _ ≤ ∫⁻ _s, c ∂μ := lintegral_mono hslice
      _ = c := by simp
  have hc_ne : c ≠ ⊤ := by
    rw [hcdef]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _))
  have hcr : c.toReal = (K:ℝ) * ((T:ℝ)+1)^K * (q^(a.choose r) * (N.choose a : ℝ)) := by
    rw [hcdef, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hq0, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    push_cast; ring
  unfold sectionProbability
  rw [measureReal_def]
  refine (ENNReal.toReal_mono hc_ne hmain).trans ?_
  rw [hcr]
  exact num_bound r hr L ell (-Real.log (1 - (p:ℝ))) q K T N a hL hℓ0 hlb hF2 hq0 hq hN haL hKℓ
    (by omega) hT3
