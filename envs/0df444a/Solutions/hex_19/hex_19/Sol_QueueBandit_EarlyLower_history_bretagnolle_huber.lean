-- Prove2me | solution 1 for QueueBandit.EarlyLower.history_bretagnolle_huber
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:56:11.082691+00:00
-- url     : https://prove2.me/submissions/5599804c-1d9c-4319-9491-4879616e8160

import Mathlib
import Definitions.hex_38.hex_5d.Def_QueueBandit_LateLower_Dynamics

open MeasureTheory ProbabilityTheory Finset QueueBandit.LateLower
open scoped unitInterval

namespace QB3H

variable {U K : ℕ}

section FBH
open Real

lemma mul_exp_half_log (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a * exp ((log b - log a) / 2) = sqrt (a * b) := by
  have hx : 0 ≤ a * exp ((log b - log a) / 2) := by positivity
  rw [← Real.sqrt_sq hx]
  congr 1
  rw [mul_pow, ← Real.exp_nat_mul]
  have : ((2:ℕ):ℝ) * ((log b - log a) / 2) = log b - log a := by push_cast; ring
  rw [this, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  field_simp

theorem finite_bh {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1)
    (hpq : ∀ i, 0 < p i → 0 < q i) (A : Set ι) [DecidablePred (· ∈ A)] :
    (1 / 2 : ℝ) * exp (-(∑ i, p i * log (p i / q i))) ≤
      ∑ i, (if i ∈ A then p i else q i) := by
  classical
  set m := ∑ i, min (p i) (q i) with hm
  set M := ∑ i, max (p i) (q i) with hM
  have h1 : m ≤ ∑ i, (if i ∈ A then p i else q i) := by
    apply sum_le_sum; intro i _; split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hM2 : M ≤ 2 := by
    have : M ≤ ∑ i, (p i + q i) := by
      apply sum_le_sum; intro i _
      exact max_le (by linarith [hq i]) (by linarith [hp i])
    rw [sum_add_distrib, hp1, hq1] at this; linarith
  have hm0 : 0 ≤ m := sum_nonneg fun i _ => le_min (hp i) (hq i)
  have hcs : (∑ i, sqrt (p i * q i)) ^ 2 ≤ m * M := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => sqrt (min (p i) (q i)))
      (fun i => sqrt (max (p i) (q i)))
    have e1 : ∀ i, sqrt (min (p i) (q i)) * sqrt (max (p i) (q i)) = sqrt (p i * q i) := by
      intro i
      rw [← Real.sqrt_mul (le_min (hp i) (hq i)), min_mul_max]
    have e2 : ∀ i, sqrt (min (p i) (q i)) ^ 2 = min (p i) (q i) := fun i =>
      Real.sq_sqrt (le_min (hp i) (hq i))
    have e3 : ∀ i, sqrt (max (p i) (q i)) ^ 2 = max (p i) (q i) := fun i =>
      Real.sq_sqrt (le_trans (hp i) (le_max_left _ _))
    simp only [e1, e2, e3] at this
    exact this
  -- Jensen
  set s := univ.filter fun i => 0 < p i
  have hKL : ∑ i, p i * log (p i / q i) = ∑ i ∈ s, p i * log (p i / q i) := by
    rw [sum_filter]; apply sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · have : p i = 0 := le_antisymm (not_lt.mp h) (hp i)
      simp [this]
  have hs1 : ∑ i ∈ s, p i = 1 := by
    rw [← hp1, sum_filter]; apply sum_congr rfl; intro i _
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hp i)).symm
  have hJ : exp (-(∑ i, p i * log (p i / q i)) / 2) ≤ ∑ i, sqrt (p i * q i) := by
    have key : -(∑ i, p i * log (p i / q i)) / 2 =
        ∑ i ∈ s, p i • ((log (q i) - log (p i)) / 2) := by
      rw [hKL, neg_div, sum_div, ← sum_neg_distrib]
      apply sum_congr rfl; intro i hi
      have hpi : 0 < p i := (mem_filter.mp hi).2
      have hqi := hpq i hpi
      rw [log_div hpi.ne' hqi.ne', smul_eq_mul]; ring
    rw [key]
    calc exp (∑ i ∈ s, p i • ((log (q i) - log (p i)) / 2))
        ≤ ∑ i ∈ s, p i • exp ((log (q i) - log (p i)) / 2) :=
          convexOn_exp.map_sum_le (fun i _ => hp i) hs1 (fun _ _ => Set.mem_univ _)
      _ = ∑ i ∈ s, sqrt (p i * q i) := by
          apply sum_congr rfl; intro i hi
          have hpi : 0 < p i := (mem_filter.mp hi).2
          rw [smul_eq_mul, mul_exp_half_log _ _ hpi (hpq i hpi)]
      _ ≤ ∑ i, sqrt (p i * q i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Real.sqrt_nonneg _)
  have hexp : exp (-(∑ i, p i * log (p i / q i))) =
      exp (-(∑ i, p i * log (p i / q i)) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hJ2 : exp (-(∑ i, p i * log (p i / q i))) ≤ m * M := by
    rw [hexp]
    exact (pow_le_pow_left₀ (exp_pos _).le hJ 2).trans hcs
  nlinarith [mul_le_mul_of_nonneg_left hM2 hm0]


end FBH


lemma decide_offered (mu : Fin U → Fin K → ℝ) (ω : ℕ → Seed U K) (t : ℕ) (u : Fin U)
    (k : Fin K) : decide (offered mu ω t u k = 1) = decide ((((ω t).2.1 u k) : ℝ) ≤ mu u k) := by
  unfold offered; split_ifs with hc <;> simp [hc]

lemma hist_congr (π : Policy U K) (mu : Fin U → Fin K → ℝ) (ω ω' : ℕ → Seed U K) (n : ℕ)
    (h : ∀ i ≤ n, ω i = ω' i) : hist π mu ω n = hist π mu ω' n := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    have e2 := h (n + 1) le_rfl
    rw [hist, hist, e]
    simp only [decide_offered, e2]

/-- the set of slot seeds producing observation `o` after history `h` -/
def slotSet (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ) (h : History U K n)
    (o : Obs U K) : Set (Seed U K) :=
  {s | π.act n h s.2.2 = o.1 ∧ ∀ u, decide (((s.2.1 u (o.1 u)) : ℝ) ≤ mu u (o.1 u)) = o.2 u}

lemma hist_succ_eq_iff (π : Policy U K) (mu : Fin U → Fin K → ℝ) (ω : ℕ → Seed U K) (n : ℕ)
    (h : History U K n) (o : Obs U K) :
    hist π mu ω (n + 1) = Fin.snoc (α := fun _ => Obs U K) h o ↔
      hist π mu ω n = h ∧ ω (n + 1) ∈ slotSet π mu n h o := by
  rw [hist]
  simp only [Fin.snoc_inj, slotSet, Set.mem_ofPred_eq, decide_offered]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, fun u => rfl⟩
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨rfl, ?_⟩
    obtain ⟨κ, b⟩ := o
    simp only at h1 h2
    subst h1
    simp only [Prod.mk.injEq, true_and]
    funext u; exact h2 u

lemma measurableSet_decide {α : Type*} [MeasurableSpace α] {P : α → Prop} [DecidablePred P]
    (hP : MeasurableSet {a | P a}) (b : Bool) : MeasurableSet {a | decide (P a) = b} := by
  cases b
  · have : {a | decide (P a) = false} = {a | P a}ᶜ := by ext a; simp
    rw [this]; exact hP.compl
  · have : {a | decide (P a) = true} = {a | P a} := by ext a; simp
    rw [this]; exact hP

lemma measurableSet_slotSet (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ)
    (h : History U K n) (o : Obs U K) : MeasurableSet (slotSet π mu n h o) := by
  unfold slotSet
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · exact (π.measurableSet_act n h o.1).preimage measurable_snd.snd
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun u => measurableSet_decide ?_ _
    refine measurableSet_le ?_ measurable_const
    have : Measurable fun s : Seed U K => s.2.1 u (o.1 u) :=
      (measurable_pi_apply (o.1 u)).comp ((measurable_pi_apply u).comp measurable_snd.fst)
    exact measurable_subtype_coe.comp this

lemma measurableSet_hist (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ)
    (h : History U K n) : MeasurableSet {ω : ℕ → Seed U K | hist π mu ω n = h} := by
  induction n with
  | zero =>
    have : {ω : ℕ → Seed U K | hist π mu ω 0 = h} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; funext i; exact i.elim0
    rw [this]; exact MeasurableSet.univ
  | succ n ih =>
    rw [← Fin.snoc_init_self (α := fun _ => Obs U K) h]
    have : {ω : ℕ → Seed U K | hist π mu ω (n + 1) =
        Fin.snoc (α := fun _ => Obs U K) (Fin.init h) (h (Fin.last n))} =
        {ω | hist π mu ω n = Fin.init h} ∩
          (fun ω => ω (n + 1)) ⁻¹' slotSet π mu n (Fin.init h) (h (Fin.last n)) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      exact hist_succ_eq_iff π mu ω n _ _
    rw [this]
    exact (ih _).inter ((measurableSet_slotSet π mu n _ _).preimage (measurable_pi_apply _))

/-- Independence of the next slot from the past. -/
lemma measure_inter_slot (n : ℕ) (A : Set (ℕ → Seed U K)) (hA : MeasurableSet A)
    (hdep : ∀ ω ω' : ℕ → Seed U K, (∀ i ≤ n, ω i = ω' i) → ω ∈ A → ω' ∈ A)
    (B : Set (Seed U K)) (hB : MeasurableSet B) :
    seedMeasure U K (A ∩ (fun ω => ω (n + 1)) ⁻¹' B) = seedMeasure U K A * seedLaw U K B := by
  classical
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → Seed U K) => ω i) (seedMeasure U K) := by
    unfold seedMeasure
    exact iIndepFun_infinitePi (P := fun _ => seedLaw U K) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hST : Disjoint (range (n + 1)) {n + 1} := by simp
  have hI := hind.indepFun_finset _ _ hST (fun i => measurable_pi_apply i)
  -- extension map
  let ext : ((i : (range (n + 1) : Finset ℕ)) → Seed U K) → (ℕ → Seed U K) := fun x i =>
    if hi : i ∈ range (n + 1) then x ⟨i, hi⟩ else (0, 0, 0)
  have hext : Measurable ext := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hi : i ∈ range (n + 1)
    · simp only [ext, dif_pos hi]; exact measurable_pi_apply _
    · simp only [ext, dif_neg hi]; exact measurable_const
  have hA' : A = (fun ω (i : (range (n + 1) : Finset ℕ)) => ω i) ⁻¹' (ext ⁻¹' A) := by
    ext ω
    simp only [Set.mem_preimage]
    constructor
    · intro hω; refine hdep ω _ (fun i hi => ?_) hω
      simp [ext, Finset.mem_range]; omega
    · intro hω; refine hdep _ ω (fun i hi => ?_) hω
      simp [ext, Finset.mem_range]; omega
  let ev : ((i : ({n + 1} : Finset ℕ)) → Seed U K) → Seed U K := fun x => x ⟨n + 1, by simp⟩
  have hev : Measurable ev := measurable_pi_apply _
  have hB' : (fun ω : ℕ → Seed U K => ω (n + 1)) ⁻¹' B =
      (fun ω (i : ({n + 1} : Finset ℕ)) => ω i) ⁻¹' (ev ⁻¹' B) := rfl
  rw [hB', hA']
  rw [hI.measure_inter_preimage_eq_mul _ _ (hext hA) (hev hB)]
  congr 1
  have : seedMeasure U K ((fun ω : ℕ → Seed U K => ω (n + 1)) ⁻¹' B) = seedLaw U K B := by
    unfold seedMeasure
    exact (measurePreserving_eval_infinitePi (fun _ => seedLaw U K) (n + 1)).measure_preimage
      hB.nullMeasurableSet
  exact this


noncomputable def histProb (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ) (h : History U K n) :
    ℝ := (seedMeasure U K).real {ω | hist π mu ω n = h}

noncomputable def actProb (π : Policy U K) (n : ℕ) (h : History U K n) (κ : Matching U K) : ℝ :=
  (volume : Measure I).real {x | π.act n h x = κ}

def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def obsProb (mu : Fin U → Fin K → ℝ) (κ : Matching U K) (b : Fin U → Bool) : ℝ :=
  ∏ u, bern (mu u (κ u)) (b u)

lemma volume_decide_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (volume : Measure I) {x | decide ((x : ℝ) ≤ p) = b} = ENNReal.ofReal (bern p b) := by
  cases b
  · have : {x : I | decide ((x : ℝ) ≤ p) = false} = Set.Ioi ⟨p, hp0, hp1⟩ := by
      ext x; simp [Set.mem_Ioi, ← Subtype.coe_lt_coe]
    rw [this, unitInterval.volume_Ioi]; simp [bern]
  · have : {x : I | decide ((x : ℝ) ≤ p) = true} = Set.Iic ⟨p, hp0, hp1⟩ := by
      ext x; simp [Set.mem_Iic, ← Subtype.coe_le_coe]
    rw [this, unitInterval.volume_Iic]; simp [bern]

lemma measurableSet_decide_le (p : ℝ) (b : Bool) :
    MeasurableSet {x : I | decide ((x : ℝ) ≤ p) = b} :=
  measurableSet_decide (measurableSet_le measurable_subtype_coe measurable_const) b

lemma seedLaw_slotSet (π : Policy U K) (mu : Fin U → Fin K → ℝ)
    (hmu : ∀ u k, 0 ≤ mu u k ∧ mu u k ≤ 1) (n : ℕ) (h : History U K n) (o : Obs U K) :
    seedLaw U K (slotSet π mu n h o) =
      (volume : Measure I) {x | π.act n h x = o.1} *
        ∏ u, ENNReal.ofReal (bern (mu u (o.1 u)) (o.2 u)) := by
  set C : Set (Fin U → Fin K → I) := Set.pi Set.univ
    (fun u => (Function.eval (o.1 u)) ⁻¹' {x : I | decide ((x : ℝ) ≤ mu u (o.1 u)) = o.2 u})
  have hS : slotSet π mu n h o = Set.univ ×ˢ (C ×ˢ {x | π.act n h x = o.1}) := by
    ext s; simp [slotSet, C, and_comm]
  rw [hS]
  unfold seedLaw
  rw [show (volume : Measure (Seed U K)) = volume.prod (volume.prod volume) from rfl,
    Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul, mul_comm]
  congr 1
  rw [show (volume : Measure (Fin U → Fin K → I)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_pi]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [show (volume : Measure (Fin K → I)) = Measure.pi (fun _ => volume) from rfl,
    (measurePreserving_eval (fun _ : Fin K => (volume : Measure I)) (o.1 u)).measure_preimage
      (measurableSet_decide_le _ _).nullMeasurableSet]
  exact volume_decide_le _ (hmu u _).1 (hmu u _).2 _

lemma bern_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) : 0 ≤ bern p b := by
  cases b <;> simp [bern] <;> linarith

lemma histProb_succ (π : Policy U K) (mu : Fin U → Fin K → ℝ)
    (hmu : ∀ u k, 0 ≤ mu u k ∧ mu u k ≤ 1) (n : ℕ) (h : History U K n) (o : Obs U K) :
    histProb π mu (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o) =
      histProb π mu n h * (actProb π n h o.1 * obsProb mu o.1 o.2) := by
  have hset : {ω : ℕ → Seed U K | hist π mu ω (n + 1) = Fin.snoc (α := fun _ => Obs U K) h o} =
      {ω | hist π mu ω n = h} ∩ (fun ω => ω (n + 1)) ⁻¹' slotSet π mu n h o := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    exact hist_succ_eq_iff π mu ω n _ _
  unfold histProb
  rw [hset, measureReal_def, measure_inter_slot n _ (measurableSet_hist π mu n h)
    (fun ω ω' he hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; rw [← hω]; exact (hist_congr π mu ω ω' n he).symm)
    _ (measurableSet_slotSet π mu n h o), ENNReal.toReal_mul, ← measureReal_def,
    seedLaw_slotSet π mu hmu, ENNReal.toReal_mul, ENNReal.toReal_prod]
  congr 2
  unfold obsProb
  refine Finset.prod_congr rfl fun u _ => ?_
  exact ENNReal.toReal_ofReal (bern_nonneg _ (hmu u _).1 (hmu u _).2 _)


section Sums

lemma sum_history_succ {n : ℕ} (F : History U K (n + 1) → ℝ) :
    ∑ h', F h' = ∑ h : History U K n, ∑ o : Obs U K, F (Fin.snoc (α := fun _ => Obs U K) h o) := by
  rw [← (Fin.snocEquiv (fun _ => Obs U K)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma histProb_nonneg (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ) (h : History U K n) :
    0 ≤ histProb π mu n h := measureReal_nonneg

lemma sum_histProb (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ)
    (S : Finset (History U K n)) :
    ∑ h ∈ S, histProb π mu n h = (seedMeasure U K).real {ω | hist π mu ω n ∈ S} := by
  classical
  exact sum_measureReal_preimage_singleton (μ := seedMeasure U K) S
    (f := fun ω => hist π mu ω n) (fun y _ => measurableSet_hist π mu n y)

lemma sum_histProb_univ (π : Policy U K) (mu : Fin U → Fin K → ℝ) (n : ℕ) :
    ∑ h, histProb π mu n h = 1 := by
  rw [sum_histProb]; simp

lemma actProb_nonneg (π : Policy U K) (n : ℕ) (h : History U K n) (κ : Matching U K) :
    0 ≤ actProb π n h κ := measureReal_nonneg

lemma sum_actProb (π : Policy U K) (n : ℕ) (h : History U K n) :
    ∑ κ, actProb π n h κ = 1 := by
  classical
  have := sum_measureReal_preimage_singleton (μ := (volume : Measure I)) Finset.univ
    (f := fun x => π.act n h x) (fun y _ => π.measurableSet_act n h y)
  unfold actProb
  rw [show (∑ κ, (volume : Measure I).real {x | π.act n h x = κ}) =
    ∑ κ, (volume : Measure I).real ((fun x => π.act n h x) ⁻¹' {κ}) from rfl, this]
  simp

lemma sum_bern (p : ℝ) : ∑ x : Bool, bern p x = 1 := by simp [bern]

lemma obsProb_nonneg (mu : Fin U → Fin K → ℝ) (hmu : ∀ u k, 0 ≤ mu u k ∧ mu u k ≤ 1)
    (κ : Matching U K) (b : Fin U → Bool) : 0 ≤ obsProb mu κ b :=
  Finset.prod_nonneg fun u _ => bern_nonneg _ (hmu u _).1 (hmu u _).2 _

lemma sum_obsProb (mu : Fin U → Fin K → ℝ) (κ : Matching U K) :
    ∑ b, obsProb mu κ b = 1 := by
  unfold obsProb
  rw [← Fintype.prod_sum (fun u x => bern (mu u (κ u)) x)]
  simp [bern]

lemma sum_prod_mul_apply (f : Fin U → Bool → ℝ) (hf : ∀ w, ∑ x, f w x = 1) (u : Fin U)
    (g : Bool → ℝ) :
    ∑ b : Fin U → Bool, (∏ w, f w (b w)) * g (b u) = ∑ x, f u x * g x := by
  classical
  let F : Fin U → Bool → ℝ := fun w x => f w x * (if w = u then g x else 1)
  have e1 : ∀ b : Fin U → Bool, (∏ w, f w (b w)) * g (b u) = ∏ w, F w (b w) := by
    intro b
    simp only [F, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [e1]
  rw [← Fintype.prod_sum F]
  have e2 : ∀ w, ∑ x, F w x = if w = u then ∑ x, f u x * g x else 1 := by
    intro w
    by_cases hw : w = u
    · subst hw; simp [F]
    · simpa [F, hw] using hf w
  simp_rw [e2]
  simp

lemma bern_pos_of (p q : ℝ) (hpq : p ≠ q → 0 < q ∧ q < 1) (x : Bool) (hx : 0 < bern p x) :
    0 < bern q x := by
  by_cases h : p = q
  · rw [← h]; exact hx
  · obtain ⟨h0, h1⟩ := hpq h
    cases x <;> simp [bern] <;> linarith

lemma sum_obsProb_log (p q : Fin U → ℝ) (hp : ∀ u, 0 ≤ p u ∧ p u ≤ 1)
    (hd : ∀ u, p u ≠ q u → 0 < q u ∧ q u < 1) :
    ∑ b : Fin U → Bool, (∏ u, bern (p u) (b u)) *
        Real.log ((∏ u, bern (p u) (b u)) / (∏ u, bern (q u) (b u))) =
      ∑ u, RegretBandits.Stochastic.klBern (p u) (q u) := by
  have hpt : ∀ b : Fin U → Bool, (∏ u, bern (p u) (b u)) *
        Real.log ((∏ u, bern (p u) (b u)) / (∏ u, bern (q u) (b u))) =
      ∑ u, (∏ w, bern (p w) (b w)) * Real.log (bern (p u) (b u) / bern (q u) (b u)) := by
    intro b
    rw [← Finset.mul_sum]
    by_cases h0 : (∏ u, bern (p u) (b u)) = 0
    · rw [h0, zero_mul, zero_mul]
    · have hpos : ∀ u, 0 < bern (p u) (b u) := by
        intro u
        have hne := (Finset.prod_ne_zero_iff.mp h0) u (Finset.mem_univ _)
        exact lt_of_le_of_ne (bern_nonneg _ (hp u).1 (hp u).2 _) (Ne.symm hne)
      have hqpos : ∀ u, 0 < bern (q u) (b u) := fun u => bern_pos_of _ _ (hd u) _ (hpos u)
      congr 1
      rw [← Finset.prod_div_distrib, Real.log_prod]
      intro u _
      exact (div_pos (hpos u) (hqpos u)).ne'
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_prod_mul_apply (fun w x => bern (p w) x) (fun w => sum_bern _) u
    (fun x => Real.log (bern (p u) x / bern (q u) x))]
  simp [bern, RegretBandits.Stochastic.klBern]

end Sums


section Chain

/-- `Σ_{s ≤ n} Σ_u KL(μ_{u κ_u(s)}, μ̂_{u κ_u(s)})` along a history. -/
noncomputable def gFun (mu muh : Fin U → Fin K → ℝ) (n : ℕ) (h : History U K n) : ℝ :=
  ∑ i : Fin n, ∑ u, RegretBandits.Stochastic.klBern (mu u ((h i).1 u)) (muh u ((h i).1 u))

noncomputable def kFun (mu muh : Fin U → Fin K → ℝ) (κ : Matching U K) : ℝ :=
  ∑ u, RegretBandits.Stochastic.klBern (mu u (κ u)) (muh u (κ u))

lemma gFun_snoc (mu muh : Fin U → Fin K → ℝ) (n : ℕ) (h : History U K n) (o : Obs U K) :
    gFun mu muh (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o) = gFun mu muh n h + kFun mu muh o.1 := by
  unfold gFun kFun
  rw [Fin.sum_univ_castSucc]
  simp

lemma histProb_zero (π : Policy U K) (mu : Fin U → Fin K → ℝ) (h : History U K 0) :
    histProb π mu 0 h = 1 := by
  unfold histProb
  have : {ω : ℕ → Seed U K | hist π mu ω 0 = h} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; funext i; exact i.elim0
  rw [this]; simp

lemma obsProb_pos_of (mu muh : Fin U → Fin K → ℝ) (hmu : ∀ u k, 0 ≤ mu u k ∧ mu u k ≤ 1)
    (hdiff : ∀ v j, mu v j ≠ muh v j → 0 < muh v j ∧ muh v j < 1) (κ : Matching U K)
    (b : Fin U → Bool) (h : 0 < obsProb mu κ b) : 0 < obsProb muh κ b := by
  unfold obsProb at *
  have h0 := h.ne'
  refine Finset.prod_pos fun u _ => ?_
  have hne := (Finset.prod_ne_zero_iff.mp h0) u (Finset.mem_univ _)
  exact bern_pos_of _ _ (hdiff u _) _
    (lt_of_le_of_ne (bern_nonneg _ (hmu u _).1 (hmu u _).2 _) (Ne.symm hne))

lemma pos_of_mul3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : 0 < x * (y * z)) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  refine ⟨lt_of_le_of_ne hx ?_, lt_of_le_of_ne hy ?_, lt_of_le_of_ne hz ?_⟩ <;>
  · rintro rfl; simp at h

theorem chain_rule (π : Policy U K) (mu muh : Fin U → Fin K → ℝ)
    (hmu : ∀ v j, 0 ≤ mu v j ∧ mu v j ≤ 1) (hmuh : ∀ v j, 0 ≤ muh v j ∧ muh v j ≤ 1)
    (hdiff : ∀ v j, mu v j ≠ muh v j → 0 < muh v j ∧ muh v j < 1) (n : ℕ) :
    (∀ h, 0 < histProb π mu n h → 0 < histProb π muh n h) ∧
    ∑ h, histProb π mu n h * Real.log (histProb π mu n h / histProb π muh n h) =
      ∑ h, histProb π mu n h * gFun mu muh n h := by
  induction n with
  | zero =>
    refine ⟨fun h _ => by rw [histProb_zero]; exact one_pos, ?_⟩
    refine Finset.sum_congr rfl fun h _ => ?_
    simp [histProb_zero, gFun]
  | succ n ih =>
    obtain ⟨ihpos, ihsum⟩ := ih
    -- positivity
    have hpos : ∀ (h : History U K n) (o : Obs U K), 0 < histProb π mu n h * (actProb π n h o.1 * obsProb mu o.1 o.2) →
        0 < histProb π mu n h ∧ 0 < actProb π n h o.1 ∧ 0 < obsProb mu o.1 o.2 ∧
          0 < histProb π muh n h ∧ 0 < obsProb muh o.1 o.2 := by
      intro h o hp
      obtain ⟨h1, h2, h3⟩ := pos_of_mul3 (histProb_nonneg _ _ _ _) (actProb_nonneg _ _ _ _)
        (obsProb_nonneg mu hmu _ _) hp
      exact ⟨h1, h2, h3, ihpos h h1, obsProb_pos_of mu muh hmu hdiff _ _ h3⟩
    refine ⟨fun h' hp' => ?_, ?_⟩
    · rw [← Fin.snoc_init_self (α := fun _ => Obs U K) h'] at hp' ⊢
      rw [histProb_succ π mu hmu] at hp'
      rw [histProb_succ π muh hmuh]
      obtain ⟨-, h2, -, h4, h5⟩ := hpos _ _ hp'
      positivity
    · rw [sum_history_succ, sum_history_succ]
      -- termwise rewriting
      have hterm : ∀ (h : History U K n) (o : Obs U K),
          histProb π mu (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o) *
            Real.log (histProb π mu (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o) /
              histProb π muh (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o)) =
          histProb π mu n h * actProb π n h o.1 *
            (obsProb mu o.1 o.2 * Real.log (histProb π mu n h / histProb π muh n h) +
              obsProb mu o.1 o.2 * Real.log (obsProb mu o.1 o.2 / obsProb muh o.1 o.2)) := by
        intro h o
        rw [histProb_succ π mu hmu, histProb_succ π muh hmuh]
        by_cases hp : 0 < histProb π mu n h * (actProb π n h o.1 * obsProb mu o.1 o.2)
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hpos h o hp
          rw [show histProb π mu n h * (actProb π n h o.1 * obsProb mu o.1 o.2) /
              (histProb π muh n h * (actProb π n h o.1 * obsProb muh o.1 o.2)) =
              (histProb π mu n h / histProb π muh n h) * (obsProb mu o.1 o.2 / obsProb muh o.1 o.2)
              by field_simp,
            Real.log_mul (div_pos h1 h4).ne' (div_pos h3 h5).ne']
          ring
        · have h0 : histProb π mu n h * (actProb π n h o.1 * obsProb mu o.1 o.2) = 0 :=
            le_antisymm (not_lt.mp hp) (mul_nonneg (histProb_nonneg _ _ _ _)
              (mul_nonneg (actProb_nonneg _ _ _ _) (obsProb_nonneg mu hmu _ _)))
          rw [h0, zero_mul]
          rcases mul_eq_zero.mp h0 with h0 | h0
          · rw [h0]; ring
          · rcases mul_eq_zero.mp h0 with h0 | h0
            · rw [h0]; ring
            · rw [h0]; ring
      have hterm2 : ∀ (h : History U K n) (o : Obs U K),
          histProb π mu (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o) *
            gFun mu muh (n + 1) (Fin.snoc (α := fun _ => Obs U K) h o) =
          histProb π mu n h * actProb π n h o.1 *
            (obsProb mu o.1 o.2 * gFun mu muh n h + obsProb mu o.1 o.2 * kFun mu muh o.1) := by
        intro h o
        rw [histProb_succ π mu hmu, gFun_snoc]; ring
      simp_rw [hterm, hterm2]
      -- sum over o = (κ, b)
      have hobs : ∀ (h : History U K n) (c : ℝ),
          ∑ o : Obs U K, histProb π mu n h * actProb π n h o.1 *
            (obsProb mu o.1 o.2 * c + obsProb mu o.1 o.2 *
              Real.log (obsProb mu o.1 o.2 / obsProb muh o.1 o.2)) =
          histProb π mu n h * c + histProb π mu n h * ∑ κ, actProb π n h κ * kFun mu muh κ := by
        intro h c
        rw [Fintype.sum_prod_type]
        simp only
        have : ∀ κ : Matching U K, ∑ b : Fin U → Bool, histProb π mu n h * actProb π n h κ *
            (obsProb mu κ b * c + obsProb mu κ b * Real.log (obsProb mu κ b / obsProb muh κ b)) =
            histProb π mu n h * actProb π n h κ * (c + kFun mu muh κ) := by
          intro κ
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, sum_obsProb, one_mul]
          congr 2
          unfold obsProb kFun
          exact sum_obsProb_log (fun u => mu u (κ u)) (fun u => muh u (κ u)) (fun u => hmu u _)
            (fun u => hdiff u _)
        simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_actProb]
        ring_nf
        simp only [Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun κ _ => by ring
      have hobs2 : ∀ (h : History U K n) (c : ℝ),
          ∑ o : Obs U K, histProb π mu n h * actProb π n h o.1 *
            (obsProb mu o.1 o.2 * c + obsProb mu o.1 o.2 * kFun mu muh o.1) =
          histProb π mu n h * c + histProb π mu n h * ∑ κ, actProb π n h κ * kFun mu muh κ := by
        intro h c
        rw [Fintype.sum_prod_type]
        simp only
        have : ∀ κ : Matching U K, ∑ b : Fin U → Bool, histProb π mu n h * actProb π n h κ *
            (obsProb mu κ b * c + obsProb mu κ b * kFun mu muh κ) =
            histProb π mu n h * actProb π n h κ * (c + kFun mu muh κ) := by
          intro κ
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            sum_obsProb, one_mul, one_mul]
        simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          sum_actProb]
        ring_nf
        simp only [Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun κ _ => by ring
      simp_rw [hobs, hobs2, Finset.sum_add_distrib, ihsum]

end Chain


section Assemble

lemma hist_fst (π : Policy U K) (mu : Fin U → Fin K → ℝ) (ω : ℕ → Seed U K) (n : ℕ)
    (i : Fin n) : (hist π mu ω n i).1 = sched π mu ω (i + 1) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [hist]
    induction i using Fin.lastCases with
    | last => simp [sched]
    | cast j => simp [Fin.snoc_castSucc, ih]

def cnt (v : Fin U) (j : Fin K) {n : ℕ} (h : History U K n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => (h i).1 v = j).card

lemma count_eq (π : Policy U K) (mu : Fin U → Fin K → ℝ) (ω : ℕ → Seed U K) (v : Fin U)
    (j : Fin K) (t : ℕ) : count π mu ω v j t = cnt v j (hist π mu ω t) := by
  unfold count cnt
  symm
  refine Finset.card_bij (fun (a : Fin t) _ => (a : ℕ) + 1) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [← hist_fst π mu ω t a]; exact ha
  · intro a _ b _ hab; exact Fin.ext (by omega)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb
    refine ⟨⟨b - 1, by omega⟩, ?_, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hist_fst]
    have : b - 1 + 1 = b := by omega
    simp only [this]; exact hb.2

lemma expCount_eq (π : Policy U K) (mu : Fin U → Fin K → ℝ) (v : Fin U) (j : Fin K) (t : ℕ) :
    expCount π mu v j t = ∑ h, histProb π mu t h * (cnt v j h : ℝ) := by
  classical
  unfold expCount
  have hpt : ∀ ω, (count π mu ω v j t : ℝ) =
      ∑ h : History U K t, {ω' | hist π mu ω' t = h}.indicator (fun _ => (cnt v j h : ℝ)) ω := by
    intro ω
    rw [count_eq]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq]; simp
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_indicator_const _ (measurableSet_hist π mu t h), smul_eq_mul]
    rfl
  · intro h _
    exact (integrable_const _).indicator (measurableSet_hist π mu t h)

lemma gFun_eq (mu muh : Fin U → Fin K → ℝ) {n : ℕ} (h : History U K n) :
    gFun mu muh n h = ∑ v, ∑ j, RegretBandits.Stochastic.klBern (mu v j) (muh v j) *
      (cnt v j h : ℝ) := by
  classical
  unfold gFun cnt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_fiberwise Finset.univ (fun i : Fin n => (h i).1 v)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => RegretBandits.Stochastic.klBern (mu v j) (muh v j))
    (fun i hi => by rw [(Finset.mem_filter.mp hi).2]), Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem main (π : QueueBandit.LateLower.Policy U K)
    (mu muh : Fin U → Fin K → ℝ)
    (hmu : ∀ v j, 0 ≤ mu v j ∧ mu v j ≤ 1) (hmuh : ∀ v j, 0 ≤ muh v j ∧ muh v j ≤ 1)
    (hdiff : ∀ v j, mu v j ≠ muh v j → 0 < muh v j ∧ muh v j < 1)
    (t : ℕ) (S : Set (QueueBandit.LateLower.History U K t)) :
    (1 / 2 : ℝ) * Real.exp (-(∑ v : Fin U, ∑ j : Fin K,
        RegretBandits.Stochastic.klBern (mu v j) (muh v j) *
          QueueBandit.LateLower.expCount π mu v j t)) ≤
      (QueueBandit.LateLower.seedMeasure U K).real
          {ω | QueueBandit.LateLower.hist π mu ω t ∈ S} +
        (QueueBandit.LateLower.seedMeasure U K).real
          {ω | QueueBandit.LateLower.hist π muh ω t ∉ S} := by
  classical
  obtain ⟨hpos, hchain⟩ := chain_rule π mu muh hmu hmuh hdiff t
  have hKL : (∑ v : Fin U, ∑ j : Fin K, RegretBandits.Stochastic.klBern (mu v j) (muh v j) *
      expCount π mu v j t) =
      ∑ h, histProb π mu t h * Real.log (histProb π mu t h / histProb π muh t h) := by
    rw [hchain]
    calc (∑ v : Fin U, ∑ j : Fin K, RegretBandits.Stochastic.klBern (mu v j) (muh v j) *
          expCount π mu v j t)
        = ∑ v : Fin U, ∑ j : Fin K, ∑ h, histProb π mu t h *
            (RegretBandits.Stochastic.klBern (mu v j) (muh v j) * (cnt v j h : ℝ)) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun j _ => ?_
          rw [expCount_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ v : Fin U, ∑ h, ∑ j : Fin K, histProb π mu t h *
            (RegretBandits.Stochastic.klBern (mu v j) (muh v j) * (cnt v j h : ℝ)) :=
          Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ h, ∑ v : Fin U, ∑ j : Fin K, histProb π mu t h *
            (RegretBandits.Stochastic.klBern (mu v j) (muh v j) * (cnt v j h : ℝ)) :=
          Finset.sum_comm
      _ = ∑ h, histProb π mu t h * gFun mu muh t h := by
          simp_rw [gFun_eq, Finset.mul_sum]
  rw [hKL]
  have hbh := finite_bh (histProb π mu t) (histProb π muh t) (histProb_nonneg _ _ _)
    (histProb_nonneg _ _ _) (sum_histProb_univ _ _ _) (sum_histProb_univ _ _ _) hpos S
  refine hbh.trans (le_of_eq ?_)
  rw [Finset.sum_ite, sum_histProb, sum_histProb]
  congr 2
  · ext ω; simp
  · ext ω; simp

end Assemble

end QB3H

theorem solution {U K : ℕ} (π : QueueBandit.LateLower.Policy U K)
    (mu muh : Fin U → Fin K → ℝ)
    (hmu : ∀ v j, 0 ≤ mu v j ∧ mu v j ≤ 1) (hmuh : ∀ v j, 0 ≤ muh v j ∧ muh v j ≤ 1)
    (hdiff : ∀ v j, mu v j ≠ muh v j → 0 < muh v j ∧ muh v j < 1)
    (t : ℕ) (S : Set (QueueBandit.LateLower.History U K t)) :
    (1 / 2 : ℝ) * Real.exp (-(∑ v : Fin U, ∑ j : Fin K,
        RegretBandits.Stochastic.klBern (mu v j) (muh v j) *
          QueueBandit.LateLower.expCount π mu v j t)) ≤
      (QueueBandit.LateLower.seedMeasure U K).real
          {ω | QueueBandit.LateLower.hist π mu ω t ∈ S} +
        (QueueBandit.LateLower.seedMeasure U K).real
          {ω | QueueBandit.LateLower.hist π muh ω t ∉ S} :=
  QB3H.main π mu muh hmu hmuh hdiff t S

