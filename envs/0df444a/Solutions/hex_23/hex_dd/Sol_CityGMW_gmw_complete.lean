-- Prove2me | solution 1 for CityGMW.gmw_complete
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:25:09.038027+00:00
-- url     : https://prove2.me/submissions/071cb868-3acc-4ebe-9867-b12aac415c0d

import Mathlib
import Definitions.hex_eb.hex_cd.Def_CityGMW

-- ===== GMWLemmas =====

/-!
General lemmas about `CityGMW.prob` (uniform probability on finite types).
-/

namespace CityGMW

open Finset

theorem prob_def {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob
  congr

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ w, E w ↔ F w) :
    prob E = prob F := by
  have : E = F := funext fun w => propext (h w)
  rw [this]

theorem prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  classical
  rw [prob_def]; positivity

theorem prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  rw [prob_def]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (Finset.card_le_univ _)

/-- Invariance of `prob` under a bijection of the sample space. -/
theorem prob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (E : β → Prop) :
    prob (fun a => E (e a)) = prob E := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr (e.subtypeEquiv (p := fun a => E (e a)) (q := E) fun a => Iff.rfl)]

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter fun a => p (e a)).card = (Finset.univ.filter p).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr (e.subtypeEquiv (p := fun a => p (e a)) (q := p) fun a => Iff.rfl)]

/-- Probability of an event that does not depend on the sample. -/
theorem prob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) [Decidable P] :
    prob (fun _ : Ω => P) = if P then 1 else 0 := by
  classical
  rw [prob_def]
  by_cases hP : P
  · have : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [hP, this]
  · simp [hP]

theorem prob_of_forall {Ω : Type*} [Fintype Ω] [Nonempty Ω] {E : Ω → Prop} (h : ∀ w, E w) :
    prob E = 1 := by
  classical
  rw [prob_congr (F := fun _ => True) (fun w => iff_true_intro (h w)), prob_const]
  simp

theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (p : α × β → Prop)
    [DecidablePred p] :
    (Finset.univ.filter p).card = ∑ a, (Finset.univ.filter fun b => p (a, b)).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

/-- Probability over a product as the average over the first coordinate. -/
theorem prob_prod_avg {α β : Type*} [Fintype α] [Fintype β] (p : α × β → Prop) :
    prob p = (∑ a, prob (fun b => p (a, b))) / (Fintype.card α : ℝ) := by
  classical
  rw [prob_def]
  simp only [prob_def]
  rw [card_filter_prod, Fintype.card_prod, ← Finset.sum_div, div_div]
  push_cast
  rw [mul_comm (Fintype.card β : ℝ)]

/-- An event depending only on the first coordinate. -/
theorem prob_prod_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (E : α → Prop) :
    prob (fun w : α × β => E w.1) = prob E := by
  classical
  rw [prob_prod_avg]
  simp only [prob_const]
  rw [prob_def, Finset.card_filter]
  push_cast
  rfl

/-- An event depending only on the second coordinate. -/
theorem prob_prod_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (E : β → Prop) :
    prob (fun w : α × β => E w.2) = prob E := by
  rw [← prob_prod_fst (β := α) E, ← prob_equiv (Equiv.prodComm α β)]
  rfl

end CityGMW

-- ===== GMWBasic =====

namespace CityGMW

open Finset

/-! ## Completeness -/

theorem gmw_complete {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) (hE : E.Nonempty) :
    prob (fun w : Equiv.Perm (Fin 3) × (V → Cm.ρ) × Edge E =>
      Accepts Cm (honestCommit Cm φ w.1 w.2.1) w.2.2 (honestOpen Cm φ w.1 w.2.1 w.2.2)) = 1 := by
  have : Nonempty (Edge E) := ⟨⟨hE.choose, hE.choose_spec⟩⟩
  apply prob_of_forall
  rintro ⟨π, r, e⟩
  exact ⟨rfl, rfl, fun h => hφ e.1 e.2 (π.injective h)⟩

/-! ## One round catches a cheater -/

open Classical in
theorem gmw_catch {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (hE : ¬ Colorable E) (hb : Cm.Binding)
    (cm : V → Cm.C) (rev : Edge E → Opening Cm) :
    (Finset.univ.filter fun e : Edge E => Accepts Cm cm e (rev e)).card + 1 ≤ E.card := by
  let f : V → Fin 3 := fun v => if h : ∃ a r, Cm.com a r = cm v then h.choose else 0
  have hf : ∀ v a r, Cm.com a r = cm v → f v = a := by
    intro v a r h
    have hex : ∃ a r, Cm.com a r = cm v := ⟨a, r, h⟩
    simp only [f]
    rw [dif_pos hex]
    obtain ⟨r', hr'⟩ := hex.choose_spec
    exact hb _ _ _ _ (hr'.trans h.symm)
  obtain ⟨e, he, hfe⟩ : ∃ e ∈ E, f e.1 = f e.2 := by
    by_contra h
    push Not at h
    exact hE ⟨f, h⟩
  have hnot : ¬ Accepts Cm cm (⟨e, he⟩ : Edge E) (rev ⟨e, he⟩) := by
    rintro ⟨h1, h2, h3⟩
    exact h3 ((hf _ _ _ h1).symm.trans (hfe.trans (hf _ _ _ h2)))
  have hsub : (univ.filter fun e' : Edge E => Accepts Cm cm e' (rev e')) ⊆
      univ.erase ⟨e, he⟩ := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_erase, mem_univ, and_true]
    rintro rfl
    exact hnot hx
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe] at h1
  have hpos : 0 < E.card := card_pos.mpr ⟨e, he⟩
  omega

/-! ## Soundness -/

/-- The prover for the remaining rounds after challenge `e` in the first round. -/
def shiftP {V : Type} {Cm : Commit} {E : Finset (V × V)} (P : Prover Cm V E) (e : Edge E) :
    Prover Cm V E where
  Ω := P.Ω
  commit ω h := P.commit ω (e :: h)
  reveal ω h := P.reveal ω (e :: h)

theorem history_zero {V : Type} {E : Finset (V × V)} {k : ℕ} (ch : Fin (k + 1) → Edge E) :
    history ch 0 = [] := rfl

theorem history_succ {V : Type} {E : Finset (V × V)} {k : ℕ} (ch : Fin (k + 1) → Edge E)
    (i : Fin k) : history ch i.succ = ch 0 :: history (Fin.tail ch) i := by
  unfold history
  show List.ofFn (n := i.val + 1) _ = _
  rw [List.ofFn_succ]
  rfl

open Classical in
theorem count_accept {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (hE : ¬ Colorable E) (hb : Cm.Binding) :
    ∀ (k : ℕ) (P : Prover Cm V E) (ω : P.Ω),
      (univ.filter fun ch : Fin k → Edge E => AcceptsAll Cm P k ω ch).card ≤
        (E.card - 1) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro P ω
    exact (card_le_univ _).trans (by simp)
  | succ k ih =>
    intro P ω
    set A := univ.filter fun e : Edge E => Accepts Cm (P.commit ω []) e (P.reveal ω [] e)
    have hA : A.card + 1 ≤ E.card := by
      convert gmw_catch Cm E hE hb (P.commit ω []) (P.reveal ω [])
    let cE : Edge E × (Fin k → Edge E) ≃ (Fin (k + 1) → Edge E) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun ch => (ch 0, Fin.tail ch)
        left_inv := fun p => by simp
        right_inv := fun ch => Fin.cons_self_tail ch }
    rw [← card_filter_equiv cE, card_filter_prod]
    have step : ∀ e : Edge E,
        (univ.filter fun rest : Fin k → Edge E =>
          AcceptsAll Cm P (k + 1) ω (cE (e, rest))).card ≤
          if e ∈ A then (E.card - 1) ^ k else 0 := by
      intro e
      split_ifs with he
      · refine (card_le_card ?_).trans (ih (shiftP P e) ω)
        intro rest hr
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        intro i
        have := hr i.succ
        rw [history_succ] at this
        exact this
      · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
        intro rest _ h
        apply he
        have := h 0
        rw [history_zero] at this
        simpa [A, cE] using this
    calc _ ≤ ∑ e : Edge E, (if e ∈ A then (E.card - 1) ^ k else 0) := sum_le_sum fun e _ => step e
      _ = A.card * (E.card - 1) ^ k := by
          rw [sum_ite_mem, univ_inter, sum_const, smul_eq_mul]
      _ ≤ (E.card - 1) * (E.card - 1) ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (E.card - 1) ^ (k + 1) := by rw [pow_succ, mul_comm]

theorem gmw_sound {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (hE : ¬ Colorable E) (hne : E.Nonempty) (hb : Cm.Binding)
    (P : Prover Cm V E) (k : ℕ) :
    prob (fun w : P.Ω × (Fin k → Edge E) => AcceptsAll Cm P k w.1 w.2) ≤
      (1 - 1 / (E.card : ℝ)) ^ k := by
  classical
  have hm : 1 ≤ E.card := card_pos.mpr hne
  have key : (univ.filter fun w : P.Ω × (Fin k → Edge E) => AcceptsAll Cm P k w.1 w.2).card ≤
      Fintype.card P.Ω * (E.card - 1) ^ k := by
    rw [card_filter_prod]
    calc _ ≤ ∑ _ω : P.Ω, (E.card - 1) ^ k := sum_le_sum fun ω _ => count_accept Cm E hE hb k P ω
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  have hkey : ((univ.filter fun w : P.Ω × (Fin k → Edge E) => AcceptsAll Cm P k w.1 w.2).card
      : ℝ) ≤ Fintype.card P.Ω * ((E.card : ℝ) - 1) ^ k := by
    have := (Nat.cast_le (α := ℝ)).mpr key
    push_cast [Nat.cast_sub hm] at this
    exact this
  have hmR : (0 : ℝ) < E.card := by exact_mod_cast hm
  have hΩ : (0 : ℝ) < Fintype.card P.Ω := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (P.Ω × (Fin k → Edge E)) : ℝ) =
      Fintype.card P.Ω * (E.card : ℝ) ^ k := by
    simp [Fintype.card_prod]
  rw [prob_def, hcard, div_le_iff₀ (by positivity)]
  refine hkey.trans (le_of_eq ?_)
  rw [show ∀ x y z : ℝ, x ^ k * (y * z ^ k) = (x * z) ^ k * y from fun x y z => by ring,
    sub_mul, one_mul, one_div, inv_mul_cancel₀ hmR.ne', mul_comm]

/-! ## Hybrid lemma -/

/-- Replace the coin at position `i` and remember the old one: a bijection. -/
def updEquiv {V ρ : Type*} [DecidableEq V] (i : V) : (V → ρ) × ρ ≃ (V → ρ) × ρ where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

theorem prob_update {Ω V ρ : Type*} [Fintype Ω] [Fintype V] [DecidableEq V] [Fintype ρ]
    [Nonempty ρ] (F : Ω → (V → ρ) → Prop) (i : V) :
    prob (fun w : Ω × (V → ρ) × ρ => F w.1 (Function.update w.2.1 i w.2.2)) =
      prob (fun w : Ω × (V → ρ) => F w.1 w.2) := by
  calc _ = prob (fun w : Ω × (V → ρ) × ρ => F w.1 w.2.1) :=
        prob_equiv (Equiv.prodCongr (Equiv.refl Ω) (updEquiv i)) (fun w => F w.1 w.2.1)
    _ = prob (fun w : (Ω × (V → ρ)) × ρ => F w.1.1 w.1.2) :=
        (prob_equiv (Equiv.prodAssoc Ω (V → ρ) ρ) (fun w => F w.1 w.2.1)).symm
    _ = _ := prob_prod_fst (fun w : Ω × (V → ρ) => F w.1 w.2)

theorem hyb_vec_zero {V ρ C : Type*} [DecidableEq V] {n : ℕ} (eq : V ≃ Fin n)
    (com : Fin 3 → ρ → C) (m₀ m₁ : V → Fin 3) (rs : V → ρ) (r0 : ρ) (i : Fin n) (v : V) :
    (if eq v < i then com (m₁ v) (rs v)
      else if eq v = i then com (m₀ (eq.symm i)) r0 else com (m₀ v) (rs v)) =
    com (if (eq v : ℕ) < (i : ℕ) then m₁ v else m₀ v) (Function.update rs (eq.symm i) r0 v) := by
  by_cases h1 : eq v < i
  · have hv : v ≠ eq.symm i := by rintro rfl; simp at h1
    have h1' : (eq v : ℕ) < i := Fin.lt_def.mp h1
    simp [h1, hv, h1']
  · have h1' : ¬ (eq v : ℕ) < i := fun h => h1 (Fin.lt_def.mpr h)
    by_cases h2 : eq v = i
    · have hv : v = eq.symm i := by rw [← h2]; simp
      subst hv
      simp
    · have hv : v ≠ eq.symm i := by rintro rfl; simp at h2
      simp [h1, h2, hv, h1']

theorem hyb_vec_one {V ρ C : Type*} [DecidableEq V] {n : ℕ} (eq : V ≃ Fin n)
    (com : Fin 3 → ρ → C) (m₀ m₁ : V → Fin 3) (rs : V → ρ) (r0 : ρ) (i : Fin n) (v : V) :
    (if eq v < i then com (m₁ v) (rs v)
      else if eq v = i then com (m₁ (eq.symm i)) r0 else com (m₀ v) (rs v)) =
    com (if (eq v : ℕ) < (i : ℕ) + 1 then m₁ v else m₀ v)
      (Function.update rs (eq.symm i) r0 v) := by
  by_cases h1 : eq v < i
  · have hv : v ≠ eq.symm i := by rintro rfl; simp at h1
    have h1' : (eq v : ℕ) < i + 1 := by have := Fin.lt_def.mp h1; omega
    simp [h1, hv, h1']
  · by_cases h2 : eq v = i
    · have hv : v = eq.symm i := by rw [← h2]; simp
      subst hv
      simp
    · have hv : v ≠ eq.symm i := by rintro rfl; simp at h2
      have h1' : ¬ (eq v : ℕ) < i + 1 := by
        have a := Fin.lt_def.not.mp h1
        have b : (eq v : ℕ) ≠ i := fun h => h2 (Fin.ext h)
        omega
      simp [h1, h2, hv, h1']

theorem vhide_hybrid {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (Cm : Commit)
    (H : VHider Cm V) :
    advVHide Cm H ≤ (Fintype.card V : ℝ) * advHide Cm (hybRed Cm H) := by
  set n := Fintype.card V with hn
  set eq := Fintype.equivFin V with heq
  let hyb : ℕ → H.Ω × (V → Cm.ρ) → Prop := fun j w =>
    H.guess w.1 (fun v => Cm.com (if ((eq v : ℕ) < j) then (H.choose w.1).2 v
      else (H.choose w.1).1 v) (w.2 v)) = true
  let P : ℕ → ℝ := fun j => prob (hyb j)
  have hP0 : P 0 = prob (fun w : H.Ω × (V → Cm.ρ) =>
      H.guess w.1 (fun v => Cm.com ((H.choose w.1).1 v) (w.2 v)) = true) := by
    simp [P, hyb]
  have hPn : P n = prob (fun w : H.Ω × (V → Cm.ρ) =>
      H.guess w.1 (fun v => Cm.com ((H.choose w.1).2 v) (w.2 v)) = true) := by
    simp [P, hyb, n]
  let σ : (H.Ω × Fin n × (V → Cm.ρ)) × Cm.ρ ≃ Fin n × (H.Ω × (V → Cm.ρ) × Cm.ρ) :=
    { toFun := fun w => (w.1.2.1, (w.1.1, w.1.2.2, w.2))
      invFun := fun x => ((x.2.1, x.1, x.2.2.1), x.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA : prob (fun w : (hybRed Cm H).Ω × Cm.ρ =>
      (hybRed Cm H).guess w.1 (Cm.com ((hybRed Cm H).choose w.1).1 w.2) = true) =
      (∑ i : Fin n, P i) / n := by
    let E' : Fin n × (H.Ω × (V → Cm.ρ) × Cm.ρ) → Prop := fun x =>
      (hybRed Cm H).guess (x.2.1, x.1, x.2.2.1)
        (Cm.com ((hybRed Cm H).choose (x.2.1, x.1, x.2.2.1)).1 x.2.2.2) = true
    refine Eq.trans (prob_equiv σ E') ?_
    rw [prob_prod_avg, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (prob_update (fun ω rs => hyb i (ω, rs)) (eq.symm i))
    apply prob_congr
    rintro ⟨ω, rs, r0⟩
    simp only [E', hyb, hybRed]
    rw [iff_iff_eq]
    congr 2
    funext v
    exact hyb_vec_zero _ _ _ _ _ _ _ _
  have hB : prob (fun w : (hybRed Cm H).Ω × Cm.ρ =>
      (hybRed Cm H).guess w.1 (Cm.com ((hybRed Cm H).choose w.1).2 w.2) = true) =
      (∑ i : Fin n, P (i + 1)) / n := by
    let E' : Fin n × (H.Ω × (V → Cm.ρ) × Cm.ρ) → Prop := fun x =>
      (hybRed Cm H).guess (x.2.1, x.1, x.2.2.1)
        (Cm.com ((hybRed Cm H).choose (x.2.1, x.1, x.2.2.1)).2 x.2.2.2) = true
    refine Eq.trans (prob_equiv σ E') ?_
    rw [prob_prod_avg, Fintype.card_fin]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ (prob_update (fun ω rs => hyb (i + 1) (ω, rs)) (eq.symm i))
    apply prob_congr
    rintro ⟨ω, rs, r0⟩
    simp only [E', hyb, hybRed]
    rw [iff_iff_eq]
    congr 2
    funext v
    exact hyb_vec_one _ _ _ _ _ _ _ _
  have htel : ∑ i : Fin n, (P i - P (i + 1)) = P 0 - P n := by
    have := Fin.sum_univ_eq_sum_range (fun i => P i - P (i + 1)) n
    rw [this, Finset.sum_range_sub']
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  unfold advVHide advHide
  rw [hA, hB, ← hP0, ← hPn, ← sub_div, ← Finset.sum_sub_distrib, htel, abs_div,
    abs_of_pos hnpos]
  apply le_of_eq
  field_simp

end CityGMW

open CityGMW in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (Cm : Commit)
    (E : Finset (V × V)) (φ : V → Fin 3) (hφ : Proper E φ) (hE : E.Nonempty) :
    prob (fun w : Equiv.Perm (Fin 3) × (V → Cm.ρ) × Edge E =>
      Accepts Cm (honestCommit Cm φ w.1 w.2.1) w.2.2 (honestOpen Cm φ w.1 w.2.1 w.2.2)) = 1 := by
  apply CityGMW.gmw_complete <;> assumption
