-- Prove2me | solution 1 for InterviewSched.lemma_31
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:51:23.751241+00:00
-- url     : https://prove2.me/submissions/bba2c423-f0cc-4886-8e9f-de30cbbd9612

import Mathlib
import Definitions.hex_f6.hex_81.Def_InterviewSched_Happiness

open Classical MeasureTheory InterviewSched
open scoped ENNReal

variable {n m : ℕ} {I : Instance n m} {ω : ValueTable n m}

noncomputable section

private instance probLaw (I : Instance n m) : IsProbabilityMeasure I.law := by
  unfold Instance.law
  infer_instance

private theorem slicePi {d : ℕ} {X : Type} [MeasurableSpace X] (μ : Fin d → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin d) {A B : Set (Fin d → X)}
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : ∀ f : X → Fin d → X, Measurable f → (∀ x, f x i = x) →
        (∀ x y j, j ≠ i → f x j = f y j) →
        μ i (f ⁻¹' B) = (1 / 2 : ℝ≥0∞) * μ i (f ⁻¹' A)) :
    Measure.pi μ B = (1 / 2 : ℝ≥0∞) * Measure.pi μ A := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => X) i
    have mp := (measurePreserving_piFinSuccAbove (α := fun _ => X) μ i).symm
    rw [← mp.measure_preimage hb.nullMeasurableSet, ← mp.measure_preimage ha.nullMeasurableSet,
        Measure.prod_apply_symm (mp.measurable hb), Measure.prod_apply_symm (mp.measurable ha),
        ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_congr
    intro u
    apply h (fun x => e.symm (x, u)) (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
    · intro x; exact congrArg Prod.fst (e.apply_symm_apply (x, u))
    · intro x y j hj
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq hj
      exact (congrArg (fun v => v.2 b) (e.apply_symm_apply (x, u))).trans
        (congrArg (fun v => v.2 b) (e.apply_symm_apply (y, u))).symm

private def Observed (Z : InterviewSet n m) (A : Set (ValueTable n m)) : Prop :=
  MeasurableSet A ∧ ∀ w w' : ValueTable n m,
    (∀ i j, (i, j) ∈ Z → w.1 i j = w'.1 i j ∧ w.2 j i = w'.2 j i) → w ∈ A → w' ∈ A

private def high (I : Instance n m) (i : Fin n) (j : Fin m) : Set (ValueTable n m) :=
  {w | I.V i j < w.1 i j}

private theorem highMeas (I : Instance n m) (i : Fin n) (j : Fin m) :
    MeasurableSet (high I i j) := measurableSet_lt measurable_const (by fun_prop)

private theorem fair {Z : InterviewSet n m} {A : Set (ValueTable n m)} (ha : Observed Z A)
    {i : Fin n} {j : Fin m} (hz : (i, j) ∉ Z) :
    I.law.real (A ∩ high I i j) = (1 / 2 : ℝ) * I.law.real A := by
  have hb := ha.1.inter (highMeas I i j)
  suffices he : I.law (A ∩ high I i j) = (1 / 2 : ℝ≥0∞) * I.law A by
    simp [Measure.real, he]
  unfold Instance.law
  rw [Measure.prod_apply_symm hb, Measure.prod_apply_symm ha.1,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun x : Fin n → Fin m → ℝ => (x, v)) := by fun_prop
  apply slicePi _ i (hm ha.1) (hm hb)
  intro f hf hfi hfo
  apply slicePi _ j (hf (hm ha.1)) (hf (hm hb))
  intro g hg hgj hgo
  let w : ℝ → ValueTable n m := fun x => (f (g x), v)
  have hconst (x y : ℝ) : w x ∈ A → w y ∈ A := by
    apply ha.2
    intro a b hab
    refine ⟨?_, rfl⟩
    by_cases h : a = i
    · subst a
      have hbj : b ≠ j := by rintro rfl; contradiction
      simp [w, hfi, hgo x y b hbj]
    · simp [w, hfo (g x) (g y) a h]
  change (I.F i j : Measure ℝ) (w ⁻¹' (A ∩ high I i j)) =
    1 / 2 * (I.F i j : Measure ℝ) (w ⁻¹' A)
  by_cases h : w 0 ∈ A
  · have ha' : w ⁻¹' A = Set.univ := Set.eq_univ_of_forall fun x => hconst 0 x h
    rw [Set.preimage_inter, ha', Set.univ_inter, measure_univ, mul_one]
    have hhigh : w ⁻¹' high I i j = {x | I.V i j < x} := by ext; simp [w, high, hfi, hgj]
    rw [hhigh]; exact I.F_median i j
  · have ha' : w ⁻¹' A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (hconst x 0 hx)
    simp [ha']

private def Bound (I : Instance n m) (A E : Set (ValueTable n m)) (w : ℝ) : Prop :=
  MeasurableSet (A ∩ E) ∧ I.law.real A * w ≤ I.law.real (A ∩ E)

private theorem addParts {A D : Set (ValueTable n m)} (ha : MeasurableSet A) (hd : MeasurableSet D) :
    I.law.real A = I.law.real (A ∩ D) + I.law.real (A \ D) := by
  rw [← measureReal_union (by exact Set.disjoint_left.mpr fun _ h k => k.2 h.2) (ha.diff hd)]
  congr 1
  ext; simp

private theorem combine {A D E : Set (ValueTable n m)} {w x y : ℝ}
    (hx : Bound I (A ∩ D) E x) (hy : Bound I (A \ D) E y)
    (hw : I.law.real A * w ≤ I.law.real (A ∩ D) * x + I.law.real (A \ D) * y) :
    Bound I A E w := by
  have he : A ∩ E = (A ∩ D) ∩ E ∪ (A \ D) ∩ E := by ext; simp; tauto
  unfold Bound
  rw [he, measureReal_union (by exact Set.disjoint_left.mpr fun _ h k => k.1.2 h.1.2) hy.1]
  exact ⟨hx.1.union hy.1, hw.trans (add_le_add hx.2 hy.2)⟩

private theorem partition {A D E : Set (ValueTable n m)} {Z : InterviewSet n m} {w : ℝ}
    (ha : Observed Z A) (hd : Observed Z D)
    (hx : Bound I (A ∩ D) E w) (hy : Bound I (A \ D) E w) : Bound I A E w := by
  apply combine hx hy
  rw [addParts (I := I) ha.1 hd.1, add_mul]

private theorem obsInter {A B : Set (ValueTable n m)} {Z : InterviewSet n m}
    (ha : Observed Z A) (hb : Observed Z B) : Observed Z (A ∩ B) :=
  ⟨ha.1.inter hb.1, fun u v h hu => ⟨ha.2 u v h hu.1, hb.2 u v h hu.2⟩⟩

private theorem obsDiff {A B : Set (ValueTable n m)} {Z : InterviewSet n m}
    (ha : Observed Z A) (hb : Observed Z B) : Observed Z (A \ B) :=
  ⟨ha.1.diff hb.1, fun u v h hu => ⟨ha.2 u v h hu.1, fun hv => hu.2
    (hb.2 v u (fun i j hij => ⟨(h i j hij).1.symm, (h i j hij).2.symm⟩) hv)⟩⟩

private theorem obsUnion {A B : Set (ValueTable n m)} {Z : InterviewSet n m}
    (ha : Observed Z A) (hb : Observed Z B) : Observed Z (A ∪ B) :=
  ⟨ha.1.union hb.1, fun u v h hu => hu.imp (ha.2 u v h) (hb.2 u v h)⟩

private theorem obsConst (Z : InterviewSet n m) (p : Prop) : Observed Z { _x | p } := by
  by_cases h : p <;> simp [Observed, h]

private theorem vMeas (I : Instance n m) (s : State n m) (i : Fin n) (j : Fin m) :
    Measurable fun x => vZ I x s.Z i j := by
  by_cases h : (i, j) ∈ s.Z <;> simp only [vZ, h, ↓reduceIte] <;> fun_prop

private theorem uMeas (I : Instance n m) (s : State n m) (j : Fin m) (i : Fin n) :
    Measurable fun x => uZ I x s.Z j i := by
  by_cases h : (i, j) ∈ s.Z <;> simp only [uZ, h, ↓reduceIte] <;> fun_prop

private theorem obsPos (I : Instance n m) (s : State n m) (j b : Fin m) :
    Observed s.Z {x | posVal I x s.Z s.μ j < posVal I x s.Z s.μ b} := by
  cases ha : partner s.μ j <;> cases hb : partner s.μ b <;>
    simp only [posVal, ha, hb, not_lt_bot, WithBot.bot_lt_coe, WithBot.coe_lt_coe]
  all_goals try exact obsConst _ _
  refine ⟨measurableSet_lt (uMeas I s _ _) (uMeas I s _ _), ?_⟩
  intro u v h
  have hu (i : Fin n) (j : Fin m) : uZ I u s.Z j i = uZ I v s.Z j i := by
    unfold uZ; split; exact (h i j (by assumption)).2; rfl
  simp only [Set.mem_ofPred_eq, hu, imp_self]

private theorem obsCmp (I : Instance n m) (s : State n m) (i : Fin n) (j b : Fin m) :
    Observed s.Z {x | vZ I x s.Z i b < vZ I x s.Z i j ∨
      (vZ I x s.Z i j = vZ I x s.Z i b ∧ posVal I x s.Z s.μ j < posVal I x s.Z s.μ b)} := by
  have hv (u v : ValueTable n m) (h : ∀ a b, (a,b) ∈ s.Z →
      u.1 a b = v.1 a b ∧ u.2 b a = v.2 b a) (c : Fin m) :
      vZ I u s.Z i c = vZ I v s.Z i c := by
    unfold vZ; split; exact (h _ _ (by assumption)).1; rfl
  have hl : Observed s.Z {x | vZ I x s.Z i b < vZ I x s.Z i j} := by
    refine ⟨measurableSet_lt (vMeas I s _ _) (vMeas I s _ _), ?_⟩
    intro u v h; simp only [Set.mem_ofPred_eq, hv u v h, imp_self]
  have he : Observed s.Z {x | vZ I x s.Z i j = vZ I x s.Z i b} := by
    refine ⟨measurableSet_eq_fun (vMeas I s _ _) (vMeas I s _ _), ?_⟩
    intro u v h; simp only [Set.mem_ofPred_eq, hv u v h, imp_self]
  exact obsUnion hl (obsInter he (obsPos I s _ _))

private theorem obsWilling (I : Instance n m) (s : State n m) (i : Fin n) (j : Fin m) :
    Observed s.Z {x | posVal I x s.Z s.μ j < (uZ I x s.Z j i : WithBot ℝ)} := by
  cases ha : partner s.μ j <;> simp only [posVal, ha, WithBot.bot_lt_coe, WithBot.coe_lt_coe]
  · exact obsConst _ _
  refine ⟨measurableSet_lt (uMeas I s _ _) (uMeas I s _ _), ?_⟩
  intro u v h
  have hu (a : Fin n) : uZ I u s.Z j a = uZ I v s.Z j a := by
    unfold uZ; split; exact (h _ _ (by assumption)).2; rfl
  simp only [Set.mem_ofPred_eq, hu, imp_self]

private theorem byPick {A E : Set (ValueTable n m)} {s : State n m} {w : ℝ}
    (i : Fin n) (ha : Observed s.Z A)
    (h : ∀ B ⊆ A, Observed s.Z B → ∀ b, (∀ x ∈ B, pickPosition I x s i = b) →
      Bound I B E w) : Bound I A E w := by
  unfold pickPosition at h
  generalize List.finRange m = l at h
  induction l using List.reverseRecOn generalizing A with
  | nil => exact h A (Set.Subset.refl _) ha none fun _ _ => rfl
  | append_singleton l j ih =>
    apply ih ha
    intro B hba hb b hbest
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    by_cases hr : (i, j) ∈ s.rej
    · exact h B hba hb b fun x hx => by rw [if_pos hr, hbest x hx]
    cases b with
    | none => exact h B hba hb (some j) fun x hx => by rw [if_neg hr, hbest x hx]
    | some b =>
      have hd := obsCmp I s i j b
      apply partition hb hd
      · refine h _ (fun _ hx => hba hx.1) (obsInter hb hd) (some j) ?_
        intro x hx
        rw [if_neg hr, hbest x hx.1]
        exact if_pos hx.2
      · refine h _ (fun _ hx => hba hx.1) (obsDiff hb hd) (some b) ?_
        intro x hx
        rw [if_neg hr, hbest x hx.1]
        exact if_neg hx.2

private theorem byStep {A E : Set (ValueTable n m)} {s : State n m} {w : ℝ}
    (ha : Observed s.Z A)
    (h : ∀ B ⊆ A, Observed s.Z B → ∀ r, (∀ x ∈ B, step I x s = r) → Bound I B E w) :
    Bound I A E w := by
  cases hi : selectApplicant s with
  | none => exact h A (Set.Subset.refl _) ha none fun _ _ => by simp [step, hi]
  | some i =>
    apply byPick i ha
    intro B hba hb b hbest
    cases b with
    | none => exact h B hba hb none fun x hx => by simp [step, hi, hbest x hx]
    | some j =>
      have hd := obsWilling I s i j
      apply partition hb hd
      · by_cases hz : (i, j) ∈ s.Z
        · refine h _ (fun _ hx => hba hx.1) (obsInter hb hd)
            (some (⟨i,j,Act.proposalAccepted⟩, { s with
              μ := acceptInto s.μ i j
              rej := match partner s.μ j with | none => s.rej | some a => insert (a,j) s.rej })) ?_
          intro x hx
          have hp : posVal I x s.Z s.μ j < (uZ I x s.Z j i : WithBot ℝ) := hx.2
          cases he : partner s.μ j <;> simp [step, hi, hbest x hx.1, hz, hp.not_ge, he]
        · refine h _ (fun _ hx => hba hx.1) (obsInter hb hd)
            (some (⟨i,j,Act.interview⟩, {s with Z := insert (i,j) s.Z})) ?_
          intro x hx
          have hp : posVal I x s.Z s.μ j < (uZ I x s.Z j i : WithBot ℝ) := hx.2
          simp [step, hi, hbest x hx.1, hz, hp]
      · refine h _ (fun _ hx => hba hx.1) (obsDiff hb hd)
          (some (⟨i,j,if (i,j) ∈ s.Z then Act.proposalRejected else Act.rejectNoInterview⟩,
            {s with rej := insert (i,j) s.rej})) ?_
        intro x hx
        have hp : ¬ posVal I x s.Z s.μ j < (uZ I x s.Z j i : WithBot ℝ) := hx.2
        simp [step, hi, hbest x hx.1, hp, le_of_not_gt hp]

variable {d : ℕ}

private structure Test (I : Instance n m) (d : ℕ) where
  owner : Fin n × Fin m → Fin d
  win : Fin n × Fin m → Set (ValueTable n m)
  q : ℝ
  nonneg : 0 ≤ q
  le_one : q ≤ 1
  known : ∀ Z p, p ∈ Z → Observed Z (win p)
  chance : ∀ Z A p, Observed Z A → p ∉ Z →
    I.law.real (A ∩ win p) = (1 - q) * I.law.real A

private def count (T : Test I d) (Z : InterviewSet n m) (a : Fin d) :=
  (Z.filter fun p => T.owner p = a).card

private def hit (T : Test I d) (Z : InterviewSet n m) (a : Fin d) (x : ValueTable n m) :=
  ∃ p ∈ Z, T.owner p = a ∧ x ∈ T.win p

private def factor (T : Test I d) (k : ℕ) (Z : InterviewSet n m) (H : Finset (Fin d))
    (a : Fin d) := if a ∈ H then (1 : ℝ) else 1 - T.q ^ (k - count T Z a)

private def weight (T : Test I d) (k : ℕ) (Z : InterviewSet n m) (H : Finset (Fin d)) :=
  ∏ a, factor T k Z H a

private theorem weight_le (T : Test I d) (k : ℕ) (Z : InterviewSet n m) (H : Finset (Fin d)) :
    weight T k Z H ≤ 1 := by
  apply Finset.prod_le_one
  · intro a _
    unfold factor
    split
    · norm_num
    · exact sub_nonneg.mpr (pow_le_one₀ T.nonneg T.le_one)
  · intro a _
    unfold factor
    split
    · exact le_rfl
    · exact sub_le_self _ (pow_nonneg T.nonneg _)

private theorem recurrence (T : Test I d) (k : ℕ) (Z : InterviewSet n m) (H : Finset (Fin d))
    (p : Fin n × Fin m) (hp : p ∉ Z) (hk : ∀ a, k ≤ count T Z a → a ∈ H) :
    weight T k Z H = (1 - T.q) * weight T k (insert p Z) (insert (T.owner p) H) +
      T.q * weight T k (insert p Z) H := by
  let i := T.owner p
  have hc : count T (insert p Z) i = count T Z i + 1 := by
    simp only [count, Finset.filter_insert, i, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp [hp])]
  have h₁ : ∏ a ∈ Finset.univ.erase i, factor T k (insert p Z) (insert i H) a =
      ∏ a ∈ Finset.univ.erase i, factor T k Z H a := by
    apply Finset.prod_congr rfl
    intro a ha
    have hn := (Finset.mem_erase.mp ha).1
    simp [factor, count, Finset.filter_insert, hn, show T.owner p ≠ a from hn.symm]
  have h₂ : ∏ a ∈ Finset.univ.erase i, factor T k (insert p Z) H a =
      ∏ a ∈ Finset.univ.erase i, factor T k Z H a := by
    apply Finset.prod_congr rfl
    intro a ha
    have hn := (Finset.mem_erase.mp ha).1
    simp [factor, count, Finset.filter_insert, show T.owner p ≠ a from hn.symm]
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (factor T k (insert p Z) (insert i H)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (factor T k (insert p Z) H) (Finset.mem_univ i), h₁, h₂]
  by_cases hi : i ∈ H
  · simp only [factor, hi, Finset.mem_insert_self, ↓reduceIte]; ring
  · have hlt : count T Z i < k := lt_of_not_ge fun h => hi (hk i h)
    have he : T.q ^ (k - count T Z i) = T.q ^ (k - count T (insert p Z) i) * T.q := by
      rw [← pow_succ]; congr 1; omega
    simp only [factor, hi, Finset.mem_insert_self, ↓reduceIte, he]; ring

private def safe (T : Test I d) (k t : ℕ) (s : State n m) : Set (ValueTable n m) :=
  {x | ∀ r ≤ t, ∀ a, count T (stateAt I x s r).Z a = k → hit T (stateAt I x s r).Z a x}

private theorem nextState (I : Instance n m) (x : ValueTable n m) (s : State n m) (r : ℕ) :
    stateAt I x s (r + 1) = stateAt I x (stateAt I x s 1) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [stateAt, ih]
    conv_rhs => rw [stateAt]

private theorem changeBound {A E F : Set (ValueTable n m)} {w : ℝ}
    (he : ∀ x ∈ A, x ∈ E ↔ x ∈ F) (h : Bound I A F w) : Bound I A E w := by
  have hh : A ∩ E = A ∩ F := by
    ext x; exact and_congr_right (he x)
  unfold Bound; rw [hh]; exact h

private theorem grow {A : Set (ValueTable n m)} {Z : InterviewSet n m} (ha : Observed Z A)
    (p : Fin n × Fin m) : Observed (insert p Z) A :=
  ⟨ha.1, fun x y h => ha.2 x y fun i j hij => h i j (Finset.mem_insert_of_mem hij)⟩

private theorem exposure {T : Test I d} {k : ℕ} {A E : Set (ValueTable n m)}
    {Z : InterviewSet n m} {H : Finset (Fin d)}
    (ha : Observed Z A) (hm : ∀ x ∈ A, ∀ a, a ∈ H ↔ hit T Z a x)
    (hk : ∀ a, k ≤ count T Z a → a ∈ H) {p : Fin n × Fin m} (hp : p ∉ Z)
    (ih : ∀ B ⊆ A, Observed (insert p Z) B → ∀ H',
      (∀ x ∈ B, ∀ a, a ∈ H' ↔ hit T (insert p Z) a x) →
      (∀ a, k < count T (insert p Z) a → a ∈ H') → Bound I B E (weight T k (insert p Z) H')) :
    Bound I A E (weight T k Z H) := by
  have hd := T.known _ p (Finset.mem_insert_self p Z)
  have hcount (a : Fin d) (h : k < count T (insert p Z) a) : a ∈ H := by
    apply hk
    unfold count at *
    rw [Finset.filter_insert] at h
    split at h
    · have := Finset.card_insert_le p (Z.filter fun q => T.owner q = a)
      omega
    · omega
  have hb : ∀ x a, hit T (insert p Z) a x ↔ (T.owner p = a ∧ x ∈ T.win p) ∨ hit T Z a x := by
    intro x a; simp [hit]
  apply combine (D := T.win p) (x := weight T k (insert p Z) (insert (T.owner p) H))
    (y := weight T k (insert p Z) H)
  · refine ih _ Set.inter_subset_left (obsInter (grow ha p) hd) _ ?_ (fun a h =>
      Finset.mem_insert_of_mem (hcount a h))
    intro x hx a
    rw [hb, Finset.mem_insert, hm x hx.1]
    simp [hx.2, eq_comm]
  · refine ih _ Set.sdiff_subset (obsDiff (grow ha p) hd) _ ?_ hcount
    intro x hx a
    rw [hb, hm x hx.1]
    simp [hx.2]
  · have hw := T.chance Z A p ha hp
    have hq : I.law.real (A \ T.win p) = T.q * I.law.real A := by
      linarith [addParts (I := I) ha.1 hd.1]
    rw [hw, hq, recurrence T k Z H p hp hk]
    exact le_of_eq (by ring)

private theorem stageBound (T : Test I d) (k t : ℕ) (s : State n m) (A : Set (ValueTable n m))
    (ha : Observed s.Z A) (H : Finset (Fin d)) (hm : ∀ x ∈ A, ∀ a, a ∈ H ↔ hit T s.Z a x)
    (hc : ∀ a, k < count T s.Z a → a ∈ H) : Bound I A (safe T k t s) (weight T k s.Z H) := by
  induction t generalizing s A H
  all_goals
    by_cases hk : ∀ a, k ≤ count T s.Z a → a ∈ H
    case neg =>
      push Not at hk
      obtain ⟨a, hle, hn⟩ := hk
      have he := hle.eq_of_not_lt fun h => hn (hc _ h)
      have hz : weight T k s.Z H = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ a)
        simp [factor, hn, ← he]
      have hem : ∀ t, A ∩ safe T k t s = ∅ := by
        intro t
        exact Set.eq_empty_of_forall_notMem fun x hx => hn ((hm _ hx.1 a).mpr (hx.2 0 (Nat.zero_le _) a he.symm))
      simp [Bound, hz, hem]

  · have he : A ∩ safe T k 0 s = A := by
      refine Set.inter_eq_self_of_subset_left ?_
      intro x hx r hr a h
      obtain rfl := Nat.eq_zero_of_le_zero hr
      exact (hm x hx a).mp (hk _ h.ge)
    unfold Bound; rw [he]
    exact ⟨ha.1, mul_le_of_le_one_right measureReal_nonneg (weight_le _ _ _ _)⟩
  · rename_i t ih
    apply byStep ha
    intro B hba hb r hr
    let s' := match r with | none => s | some u => u.2
    have ht (x) (hx : x ∈ B) : stateAt I x s 1 = s' := by
      rw [stateAt, stateAt, hr x hx]
      cases r <;> rfl
    apply changeBound (F := safe T k t s')
    · intro x hx
      constructor
      · intro h u hu a he
        rw [← ht x hx, ← nextState] at he ⊢
        exact h (u + 1) (by omega) a he
      · intro h u hu a he
        cases u with
        | zero => exact (hm x (hba hx) a).mp (hk _ he.ge)
        | succ u =>
          rw [nextState, ht x hx] at he ⊢
          exact h u (by omega) a he
    by_cases hn : B.Nonempty
    case neg => simp [Set.not_nonempty_iff_eq_empty.mp hn, Bound]
    have hnew : s'.Z = s.Z ∨ ∃ p ∉ s.Z, s'.Z = insert p s.Z := by
      obtain ⟨x, hx⟩ := hn
      rw [← ht x hx, stateAt, stateAt]
      cases h : step I x s with
      | none => exact Or.inl rfl
      | some r =>
        unfold step at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        split at h
        · rename_i hcond; cases h; exact Or.inr ⟨_, hcond.1, rfl⟩
        · split at h <;> cases h <;> exact Or.inl rfl
    rcases hnew with he | ⟨p, hp, he⟩
    · have hb' : Observed s'.Z B := he.symm ▸ hb
      rw [← he] at hc hm ⊢
      exact ih s' B hb' H (fun x hx => hm x (hba hx)) hc
    · apply exposure hb (fun x hx => hm x (hba hx)) hk hp
      intro C _ hC H' hm' hc'
      rw [← he] at hC hm' hc' ⊢
      exact ih s' C hC H' hm' hc'

private theorem lower (T : Test I d) (k : ℕ) :
    MeasurableSet {x | ∀ t a, count T (alg1Trace I x t).Z a = k → hit T (alg1Trace I x t).Z a x} ∧
    ENNReal.ofReal ((1 - T.q ^ k) ^ d) ≤
      I.law {x | ∀ t a, count T (alg1Trace I x t).Z a = k → hit T (alg1Trace I x t).Z a x} := by
  let E (t : ℕ) := safe T k t State.empty
  have h (t : ℕ) : MeasurableSet (E t) ∧ ENNReal.ofReal ((1 - T.q ^ k) ^ d) ≤ I.law (E t) := by
    have hb := stageBound T k t State.empty Set.univ (by simp [Observed]) ∅
      (by simp [hit, State.empty]) (by simp [count, State.empty])
    unfold Bound at hb
    simp only [Set.univ_inter, probReal_univ, one_mul] at hb
    refine ⟨hb.1, ?_⟩
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    simpa [E, Measure.real, weight, factor, count, State.empty] using hb.2
  have he : {x | ∀ t a, count T (alg1Trace I x t).Z a = k → hit T (alg1Trace I x t).Z a x} =
      ⋂ t, E t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, E, safe, alg1Trace]
    exact ⟨fun h _ r _ => h r, fun h t => h t t le_rfl⟩
  rw [he]
  refine ⟨MeasurableSet.iInter fun t => (h t).1, ?_⟩
  have hm : Antitone E := fun _ _ h _ hx r hr => hx r (hr.trans h)
  rw [hm.measure_iInter (fun i => (h i).1.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun i => (h i).2

private def above (I : Instance n m) (i : Fin n) (j : Fin m) : Set (ValueTable n m) :=
  {w | I.U j i < w.2 j i}

private theorem aboveMeas (I : Instance n m) (i : Fin n) (j : Fin m) :
    MeasurableSet (above I i j) := measurableSet_lt measurable_const (by fun_prop)

private theorem both {Z : InterviewSet n m} {A : Set (ValueTable n m)} (ha : Observed Z A)
    {i : Fin n} {j : Fin m} (hz : (i, j) ∉ Z) :
    I.law.real (A ∩ (high I i j ∩ above I i j)) = (1 - 3 / 4 : ℝ) * I.law.real A := by
  let D := A ∩ high I i j
  have hd : MeasurableSet D := ha.1.inter (highMeas I i j)
  have hb := hd.inter (aboveMeas I i j)
  suffices he : I.law (D ∩ above I i j) = (1 / 2 : ℝ≥0∞) * I.law D by
    rw [← Set.inter_assoc]
    change I.law.real (D ∩ above I i j) = _
    have h : I.law.real (D ∩ above I i j) = (1 / 2 : ℝ) * I.law.real D := by simp [Measure.real, he]
    rw [h, show I.law.real D = _ from fair (I := I) ha hz]; ring
  unfold Instance.law
  rw [Measure.prod_apply hb, Measure.prod_apply hd, ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun y : Fin m → Fin n → ℝ => (v, y)) := by fun_prop
  apply slicePi _ j (hm hd) (hm hb)
  intro f hf hfj hfo
  apply slicePi _ i (hf (hm hd)) (hf (hm hb))
  intro g hg hgi hgo
  let w : ℝ → ValueTable n m := fun x => (v, f (g x))
  have hconst (x y : ℝ) : w x ∈ D → w y ∈ D := by
    intro hx
    refine ⟨ha.2 _ _ ?_ hx.1, hx.2⟩
    intro a b hab
    refine ⟨rfl, ?_⟩
    by_cases h : b = j
    · subst b
      have hai : a ≠ i := by rintro rfl; contradiction
      simp [w, hfj, hgo x y a hai]
    · simp [w, hfo (g x) (g y) b h]
  change (I.G j i : Measure ℝ) (w ⁻¹' (D ∩ above I i j)) =
    1 / 2 * (I.G j i : Measure ℝ) (w ⁻¹' D)
  by_cases h : w 0 ∈ D
  · have ha' : w ⁻¹' D = Set.univ := Set.eq_univ_of_forall fun x => hconst 0 x h
    rw [Set.preimage_inter, ha', Set.univ_inter, measure_univ, mul_one]
    have hhigh : w ⁻¹' above I i j = {x | I.U j i < x} := by ext; simp [w, above, hfj, hgi]
    rw [hhigh]; exact I.G_median j i
  · have ha' : w ⁻¹' D = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (hconst x 0 hx)
    simp [ha']

private def mutualTest (I : Instance n m) (owner : Fin n × Fin m → Fin d) : Test I d where
  owner := owner
  win := fun p => high I p.1 p.2 ∩ above I p.1 p.2
  q := 3 / 4
  nonneg := by norm_num
  le_one := by norm_num
  known := by
    intro Z p hp
    refine ⟨(highMeas _ _ _).inter (aboveMeas _ _ _), ?_⟩
    intro x y h hx
    change I.V p.1 p.2 < y.1 p.1 p.2 ∧ I.U p.2 p.1 < y.2 p.2 p.1
    rw [← (h p.1 p.2 hp).1, ← (h p.1 p.2 hp).2]
    exact hx
  chance := fun _ _ _ ha hp => both ha hp

private theorem ten (hn : 2 ≤ n) {k : ℕ} (hk : kLog n ≤ k) :
    (n : ℝ) ^ 10 ≤ 2 ^ k := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h : Real.logb 2 ((n : ℝ) ^ 10) ≤ k := by
    rw [Real.logb_pow]
    norm_num
    exact (Nat.le_ceil (10 * Real.logb 2 n)).trans (Nat.cast_le.mpr hk)
  simpa using (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity)).mp h

private theorem four (hn : 2 ≤ n) {k : ℕ} (hk : kLog n ≤ k) :
    (3 / 4 : ℝ) ^ k ≤ 1 / (n : ℝ) ^ 4 := by
  apply le_of_pow_le_pow_left₀ (show (5 : ℕ) ≠ 0 by decide) (by positivity)
  calc
    _ = ((3 / 4 : ℝ) ^ 5) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ ((1 / 2 : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = 1 / ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, Nat.mul_comm, pow_mul, div_pow, one_pow, div_pow, one_pow]
    _ ≤ 1 / ((n : ℝ) ^ 10) ^ 2 := by gcongr; exact ten hn hk
    _ = _ := by rw [div_pow, one_pow, ← pow_mul, ← pow_mul]

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : k = kLog n) (hmk : m + 1 < n + k) :
    MeasurableSet {ω | ∀ t (j : Fin m), posCount (alg1Trace I ω t).Z j = k →
        ∃ i, LikeEachOther I ω (alg1Trace I ω t).Z i j} ∧
      ENNReal.ofReal ((1 - 1 / (n : ℝ) ^ 4) ^ (n + k - 1)) ≤ I.law {ω | ∀ t (j : Fin m), posCount (alg1Trace I ω t).Z j = k →
        ∃ i, LikeEachOther I ω (alg1Trace I ω t).Z i j} := by
  have he : {x | ∀ t a, count (mutualTest I Prod.snd) (alg1Trace I x t).Z a = k →
      hit (mutualTest I Prod.snd) (alg1Trace I x t).Z a x} =
      {x | ∀ t (i : Fin m), posCount (alg1Trace I x t).Z i = k →
        ∃ j, LikeEachOther I x (alg1Trace I x t).Z j i} := by
    ext x
    simp only [Set.mem_ofPred_eq, count, posCount, hit, mutualTest, high, above, Set.mem_inter_iff,
      LikeEachOther, LikesApp, LikesPos, Prod.exists]
    constructor
    · intro h t a hc
      obtain ⟨i, j, hp, rfl, hl, hu⟩ := h t a hc
      exact ⟨i, ⟨hp, hl⟩, hp, hu⟩
    · intro h t a hc
      obtain ⟨j, ⟨hp, hl⟩, _, hu⟩ := h t a hc
      exact ⟨j, a, hp, rfl, hl, hu⟩
  have h := lower (mutualTest I Prod.snd) k
  rw [he] at h
  refine ⟨h.1, le_trans ?_ h.2⟩
  apply ENNReal.ofReal_le_ofReal
  have hn := I.two_le_n
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have h2 : 1 / (n : ℝ) ^ 4 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ h1)
  refine le_trans (pow_le_pow_of_le_one (sub_nonneg.mpr h2) (sub_le_self _ (by positivity))
    (show m ≤ n + k - 1 by omega)) ?_
  apply pow_le_pow_left₀ (sub_nonneg.mpr h2)
  exact sub_le_sub_left (four hn hk.ge) _
