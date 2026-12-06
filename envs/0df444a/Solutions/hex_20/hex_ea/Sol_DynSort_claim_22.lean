-- Prove2me | solution 1 for DynSort.claim_22
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:59:07.322755+00:00
-- url     : https://prove2.me/submissions/8318257b-8c31-4305-9ccd-b0e8a129a2fe

import Mathlib
import Definitions.hex_ce.hex_1e.Def_DynSort_cost
import Definitions.hex_98.hex_60.Def_DynSort_cross
import Definitions.hex_7a.hex_ff.Def_DynSort_Inv
import Definitions.hex_5f.hex_fb.Def_DynSort_ADST

set_option autoImplicit false

namespace DS5
open DynSort MeasureTheory

/-- The crossing indicator of one adjacent pair. -/
noncomputable def g (p : ℝ × ℝ) (z : ℝ) : ℝ :=
  Set.indicator (Set.Ico (min p.1 p.2) (max p.1 p.2)) (fun _ => (1 : ℝ)) z

lemma g_eq (p : ℝ × ℝ) (z : ℝ) :
    g p z = if (z < p.1) ≠ (z < p.2) then 1 else 0 := by
  unfold g
  rw [Set.indicator_apply]
  simp only [Set.mem_Ico, min_le_iff, lt_max_iff]
  by_cases h1 : z < p.1 <;> by_cases h2 : z < p.2
  · rw [if_neg (by intro h; rcases h with ⟨h3 | h3, _⟩ <;> linarith)]
    simp [h1, h2]
  · rw [if_pos ⟨Or.inr (by linarith), Or.inl h1⟩]
    simp [h1, h2]
  · rw [if_pos ⟨Or.inl (by linarith), Or.inr h2⟩]
    simp [h1, h2]
  · rw [if_neg (by intro h; rcases h with ⟨_, h3 | h3⟩ <;> linarith)]
    simp [h1, h2]

lemma len_filter (L : List (ℝ × ℝ)) (z : ℝ) :
    ((L.filter (fun p => decide ((z < p.1) ≠ (z < p.2)))).length : ℝ) =
      (L.map (fun p => g p z)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons, g_eq]
    by_cases h : (z < p.1) ≠ (z < p.2)
    · rw [if_pos (by simpa using h), if_pos h, List.length_cons]
      push_cast; rw [ih]; ring
    · rw [if_neg (by simpa using h), if_neg h, ih]; ring

lemma g_int (p : ℝ × ℝ) : Integrable (g p) ∧ ∫ z, g p z = |p.2 - p.1| := by
  refine ⟨?_, ?_⟩
  · unfold g
    exact (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))
  · unfold g
    rw [integral_indicator_const _ measurableSet_Ico]
    simp only [smul_eq_mul, mul_one]
    rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by
      have := min_le_max (a := p.1) (b := p.2); linarith), max_sub_min_eq_abs', abs_sub_comm]

lemma sum_int (L : List (ℝ × ℝ)) :
    Integrable (fun z => (L.map (fun p => g p z)).sum) ∧
      ∫ z, (L.map (fun p => g p z)).sum = (L.map (fun p => |p.2 - p.1|)).sum := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨hi, he⟩ := g_int p
    refine ⟨hi.add ih.1, ?_⟩
    rw [integral_add hi ih.1, he, ih.2]




theorem cost_eq (S : List ℝ) :
    MeasureTheory.Integrable (fun z : ℝ => (cross z S : ℝ)) ∧
      cost S = ∫ z : ℝ, (cross z S : ℝ) := by
  have hfun : (fun z : ℝ => (cross z S : ℝ)) =
      fun z => ((S.zip S.tail).map (fun p => g p z)).sum := by
    funext z
    exact len_filter _ z
  obtain ⟨hi, he⟩ := sum_int (S.zip S.tail)
  rw [hfun]
  exact ⟨hi, by rw [he]; rfl⟩

lemma cross_nil (z : ℝ) : cross z [] = 0 := by simp [cross]

lemma cross_one (z x : ℝ) : cross z [x] = 0 := by simp [cross]

lemma cross_cc (z x y : ℝ) (r : List ℝ) :
    cross z (x :: y :: r) = (if (z < x) ≠ (z < y) then 1 else 0) + cross z (y :: r) := by
  unfold cross
  simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons]
  by_cases h : (z < x) ≠ (z < y)
  · rw [if_pos (by simpa using h), if_pos h, List.length_cons]; omega
  · rw [if_neg (by simpa using h), if_neg h]; omega

lemma cross_le_cons (z x : ℝ) (l : List ℝ) : cross z l ≤ cross z (x :: l) := by
  cases l with
  | nil => simp [cross_nil]
  | cons y r => rw [cross_cc]; omega

lemma tri (z a x : ℝ) (l : List ℝ) :
    cross z (a :: l) ≤ (if (z < a) ≠ (z < x) then 1 else 0) + cross z (x :: l) := by
  cases l with
  | nil => rw [cross_one]; omega
  | cons y r =>
    rw [cross_cc, cross_cc]
    by_cases h1 : z < a <;> by_cases h2 : z < x <;> by_cases h3 : z < y <;> simp [h1, h2, h3] <;> omega

lemma sub_le (z : ℝ) {l₁ l₂ : List ℝ} (h : l₁.Sublist l₂) :
    (∀ a, cross z (a :: l₁) ≤ cross z (a :: l₂)) ∧ cross z l₁ ≤ cross z l₂ := by
  induction h with
  | slnil => exact ⟨fun _ => le_rfl, le_rfl⟩
  | cons x _ ih =>
    refine ⟨fun a => ?_, (ih.2).trans (cross_le_cons z x _)⟩
    calc cross z (a :: _) ≤ cross z (a :: _) := ih.1 a
      _ ≤ (if (z < a) ≠ (z < x) then 1 else 0) + cross z (x :: _) := tri z a x _
      _ = cross z (a :: x :: _) := (cross_cc z a x _).symm
  | cons_cons x _ ih =>
    refine ⟨fun a => ?_, ih.1 x⟩
    rw [cross_cc, cross_cc]
    have := ih.1 x
    omega

lemma cross_const (z : ℝ) (P : Prop) (l : List ℝ) (h : ∀ x ∈ l, (z < x ↔ P)) :
    cross z l = 0 := by
  induction l with
  | nil => exact cross_nil z
  | cons x r ih =>
    cases r with
    | nil => exact cross_one z x
    | cons y r' =>
      rw [cross_cc, ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      have hx := h x (by simp)
      have hy := h y (by simp)
      rw [if_neg (by rw [ne_eq, not_not]; exact propext (hx.trans hy.symm))]

end DS5

open DynSort in
theorem DS5_lemma5 (S S' : List ℝ) (h : S'.Sublist S) :
    (∀ z : ℝ, cross z S' ≤ cross z S) ∧
      ∀ C : ℝ, (∀ z : ℝ, (cross z S : ℝ) ≤ C) → cost S' ≤ C * opt S' := by
  refine ⟨fun z => (DS5.sub_le z h).2, ?_⟩
  intro C hC
  rcases hM : S'.max? with _ | M
  · rw [List.max?_eq_none_iff] at hM
    subst hM
    simp [cost, opt]
  rcases hm : S'.min? with _ | m
  · rw [List.min?_eq_none_iff] at hm
    subst hm
    simp at hM
  have hM' := List.max?_eq_some_iff.1 hM
  have hm' := List.min?_eq_some_iff.1 hm
  have hmM : m ≤ M := (hm'.2 M hM'.1)
  have hopt : opt S' = M - m := by simp [opt, hM, hm]
  rw [hopt]
  obtain ⟨hi, he⟩ := DS5.cost_eq S'
  rw [he]
  have hle : ∀ z, (cross z S' : ℝ) ≤ Set.indicator (Set.Icc m M) (fun _ => C) z := by
    intro z
    by_cases hz : z ∈ Set.Icc m M
    · rw [Set.indicator_of_mem hz]
      exact (Nat.cast_le.2 ((DS5.sub_le z h).2)).trans (hC z)
    · rw [Set.indicator_of_notMem hz]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · rw [DS5.cross_const z True S' (fun x hx => by
          simp only [iff_true]; exact lt_of_lt_of_le hz (hm'.2 x hx))]
        simp
      · rw [DS5.cross_const z False S' (fun x hx => by
          simp only [iff_false, not_lt]; exact (hM'.2 x hx).trans hz.le)]
        simp
  have hint : MeasureTheory.Integrable (Set.indicator (Set.Icc m M) (fun _ => C)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  calc ∫ z, (cross z S' : ℝ) ≤ ∫ z, Set.indicator (Set.Icc m M) (fun _ => C) z :=
        MeasureTheory.integral_mono hi hint hle
    _ = C * (M - m) := by
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
        MeasureTheory.Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring


namespace DS67
open DynSort

variable {α : Type}

lemma list_noholes (l : List (Option α)) (h : (l.filter Option.isNone).length = 0) :
    l = (l.filterMap id).map some := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases x with
    | none => simp at h
    | some a =>
      simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, if_false] at h
      simp only [List.filterMap_cons, List.map_cons]
      exact congrArg _ (ih h)

lemma list_size (l : List (Option α)) :
    l.length = (l.filterMap id).length + (l.filter Option.isNone).length := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    cases x <;> simp [List.filter_cons, List.filterMap_cons, ih] <;> omega

lemma flat_three (O1 T2 O2 O3 : Sec α) :
    (Sec.three O1 T2 O2 O3).flat = O1.flat ++ T2.flat ++ O2.flat ++ O3.flat := rfl

lemma stored_three (O1 T2 O2 O3 : Sec α) :
    (Sec.three O1 T2 O2 O3).stored = O1.stored ++ T2.stored ++ O2.stored ++ O3.stored := by
  simp [Sec.stored, flat_three, List.filterMap_append]

lemma holes_three (O1 T2 O2 O3 : Sec α) :
    (Sec.three O1 T2 O2 O3).holes = O1.holes + T2.holes + O2.holes + O3.holes := by
  simp [Sec.holes, flat_three, List.filter_append]; omega

lemma stored_single (O : Sec α) : (Sec.single O).stored = O.stored := rfl
lemma holes_single (O : Sec α) : (Sec.single O).holes = O.holes := rfl
lemma size_single (O : Sec α) : (Sec.single O).size = O.size := rfl

lemma size_eq (S : Sec α) : S.size = S.stored.length + S.holes := list_size S.flat

lemma ne_of_size {S : Sec α} (h0 : S.holes = 0) (h : 1 ≤ S.size) : S.stored ≠ [] := by
  intro he
  have := size_eq S
  rw [he, h0] at this
  simp at this
  omega

variable [LinearOrder α]

/-- Sizes of a `single` at any level. -/
lemma single_size (strict : Bool) (i : ℕ) (O : Sec α) (h : InvGen strict i (Sec.single O)) :
    ∃ L, i = L + 2 ∧ O.size ≤ 12 * 2 ^ (L + 1) := by
  match i, h with
  | L + 2, h => exact ⟨L, rfl, h.2⟩

end DS67

namespace DS8
open DynSort DS5 DS67

noncomputable def v (e : Elt) : ℝ := (ofLex e).1

lemma v_mono {e e' : Elt} (h : e < e') : v e ≤ v e' := Prod.Lex.monotone_fst_ofLex h.le

lemma vals_eq (S : Sec Elt) : S.vals = S.stored.map v := rfl

lemma cross_app (z : ℝ) (A B : List ℝ) : cross z (A ++ B) ≤ cross z A + cross z B + 1 := by
  induction A with
  | nil => simp [cross_nil]
  | cons x r ih =>
    cases r with
    | nil =>
      cases B with
      | nil => simp [cross_one]
      | cons y B' =>
        simp only [List.cons_append, List.nil_append]
        rw [cross_cc, cross_one]
        split_ifs <;> omega
    | cons y r' =>
      simp only [List.cons_append] at ih ⊢
      rw [cross_cc, cross_cc]
      omega

lemma pure_hi (z : ℝ) (l : List Elt) (h : ∀ e ∈ l, z < v e) : cross z (l.map v) = 0 :=
  cross_const z True _ (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    simp [h e he])

lemma pure_lo (z : ℝ) (l : List Elt) (h : ∀ e ∈ l, ¬ z < v e) : cross z (l.map v) = 0 :=
  cross_const z False _ (fun x hx => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    simp [h e he])

lemma hi_prop (z : ℝ) {A B : List Elt} (hAB : SecLt A B) (h : ∃ x ∈ A, z < v x) :
    ∀ y ∈ B, z < v y := by
  obtain ⟨x, hx, hz⟩ := h
  intro y hy
  exact lt_of_lt_of_le hz (v_mono (hAB x hx y hy))

lemma lo_prop (z : ℝ) {A B : List Elt} (hAB : SecLt A B) (h : ∃ y ∈ B, ¬ z < v y) :
    ∀ x ∈ A, ¬ z < v x := by
  obtain ⟨y, hy, hz⟩ := h
  intro x hx hx'
  exact hz (lt_of_lt_of_le hx' (v_mono (hAB x hx y hy)))

lemma sorted_cross (z : ℝ) (l : List ℝ) (h : l.Pairwise (· ≤ ·)) :
    cross z l ≤ 1 ∧ ∀ x, l.head? = some x → z < x → cross z l = 0 := by
  induction l with
  | nil => simp [cross_nil]
  | cons x r ih =>
    have hall : z < x → cross z (x :: r) = 0 := by
      intro hx
      apply cross_const z True
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · simp [hx]
      · simp [lt_of_lt_of_le hx (List.rel_of_pairwise_cons h hw)]
    have ih' := ih (List.Pairwise.of_cons h)
    refine ⟨?_, fun y hy hzy => by simp at hy; subst hy; exact hall hzy⟩
    by_cases hx : z < x
    · rw [hall hx]; omega
    cases r with
    | nil => rw [cross_one]; omega
    | cons y r' =>
      rw [cross_cc]
      by_cases hy : z < y
      · rw [ih'.2 y rfl hy]; split_ifs <;> omega
      · rw [if_neg (by simp [hx, hy])]; have := ih'.1; omega

lemma cr : ∀ (S : Sec Elt) (i : ℕ), Inv i S → ∀ z : ℝ, cross z S.vals ≤ 4 * i
  | .leaf c, i, hS, z => by
    match i, hS with
    | 1, hS =>
      have hP : (Sec.leaf c).stored.Pairwise (· < ·) := hS
      have hP' : ((Sec.leaf c).stored.map v).Pairwise (· ≤ ·) :=
        List.Pairwise.map v (fun a b h => v_mono h) hP
      have := (sorted_cross z _ hP').1
      rw [vals_eq]; omega
  | .single O, i, hS, z => by
    obtain ⟨L, rfl, _⟩ := single_size true i O hS
    have := cr O (L + 1) hS.1 z
    rw [vals_eq, stored_single, ← vals_eq]
    omega
  | .three O1 T2 O2 O3, i, hS, z => by
    match i, hS with
    | L + 2, hS =>
      have hS' := hS
      obtain ⟨h1, hT, h2, h3, hst, _, _, _, hs3, _, l12, l2T, l23, hterm⟩ := hS
      have c1 := cr O1 (L + 1) h1 z
      have cT := cr T2 (L + 1) hT z
      have c2 := cr O2 (L + 1) h2 z
      have c3 := cr O3 (L + 1) h3 z
      rw [vals_eq] at c1 cT c2 c3
      have ne2 : O2.stored ≠ [] := hst rfl
      obtain ⟨o2, ho2⟩ := List.exists_mem_of_ne_nil _ ne2
      rw [vals_eq, stored_three, List.map_append, List.map_append, List.map_append]
      have a1 := cross_app z (O1.stored.map v ++ T2.stored.map v ++ O2.stored.map v)
        (O3.stored.map v)
      have a2 := cross_app z (O1.stored.map v ++ T2.stored.map v) (O2.stored.map v)
      have a3 := cross_app z (O1.stored.map v) (T2.stored.map v)
      -- the sum of the four inner crossing counts is at most 4(L+1) + 1
      suffices hsum : cross z (O1.stored.map v) + cross z (T2.stored.map v) +
          cross z (O2.stored.map v) + cross z (O3.stored.map v) ≤ 4 * (L + 1) + 1 by
        omega
      by_cases H1 : ∃ x ∈ O1.stored, z < v x
      · have hO2 := hi_prop z l12 H1
        have hT2 := hi_prop z l2T ⟨o2, ho2, hO2 o2 ho2⟩
        have hO3 := hi_prop z l23 ⟨o2, ho2, hO2 o2 ho2⟩
        rw [pure_hi z _ hO2, pure_hi z _ hT2, pure_hi z _ hO3]
        omega
      have L1 : ∀ x ∈ O1.stored, ¬ z < v x := fun x hx hz => H1 ⟨x, hx, hz⟩
      rw [pure_lo z _ L1]
      by_cases H2 : ∃ x ∈ O2.stored, z < v x
      · rw [pure_hi z _ (hi_prop z l2T H2), pure_hi z _ (hi_prop z l23 H2)]
        omega
      have L2 : ∀ x ∈ O2.stored, ¬ z < v x := fun x hx hz => H2 ⟨x, hx, hz⟩
      rw [pure_lo z _ L2]
      by_cases HT : (∃ t ∈ T2.stored, z < v t) ∧ (∃ t ∈ T2.stored, ¬ z < v t)
      · obtain ⟨Hhi, Hlo⟩ := HT
        match O3, h3, hterm, hs3, c3 with
        | .leaf c, _, hterm, _, _ =>
          rw [pure_hi z _ (hi_prop z hterm Hhi)]
          omega
        | .single O, h3, _, hs3, _ =>
          obtain ⟨L', hL', hsz⟩ := single_size true (L + 1) O h3
          rw [size_single] at hs3
          have : L = L' + 1 := by omega
          subst this
          rw [pow_succ] at hs3 hsz
          omega
        | .three O1' T2' O2' O3', h3, hterm, _, _ =>
          match L, h3 with
          | L' + 1, h3 =>
            obtain ⟨-, -, -, -, hst', -, -, -, -, -, -, l2T', l23', -⟩ := h3
            have ne2' : O2'.stored ≠ [] := hst' rfl
            obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ ne2'
            have HO2' := hi_prop z hterm.2 Hhi
            have LO1' := lo_prop z hterm.1 Hlo
            have HT2' := hi_prop z l2T' ⟨o, ho, HO2' o ho⟩
            have HO3' := hi_prop z l23' ⟨o, ho, HO2' o ho⟩
            have hc3 : cross z ((Sec.three O1' T2' O2' O3').stored.map v) ≤ 1 := by
              rw [stored_three, List.map_append, List.map_append, List.map_append,
                List.append_assoc, List.append_assoc]
              have := cross_app z (O1'.stored.map v)
                (T2'.stored.map v ++ (O2'.stored.map v ++ O3'.stored.map v))
              rw [pure_lo z _ LO1', cross_const z True
                (T2'.stored.map v ++ (O2'.stored.map v ++ O3'.stored.map v)) (fun x hx => by
                  simp only [List.mem_append, List.mem_map] at hx
                  rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
                  · simp [HT2' e he]
                  · simp [HO2' e he]
                  · simp [HO3' e he])] at this
              omega
            omega
      · have hT0 : cross z (T2.stored.map v) = 0 := by
          by_cases hh : ∃ t ∈ T2.stored, z < v t
          · have : ∀ t ∈ T2.stored, z < v t := by
              by_contra hc
              push Not at hc
              obtain ⟨t, ht, hz⟩ := hc
              exact HT ⟨hh, t, ht, not_lt.2 hz⟩
            exact pure_hi z _ this
          · exact pure_lo z _ (fun t ht hz => hh ⟨t, ht, hz⟩)
        rw [hT0]
        omega

end DS8


namespace DS22
open DynSort DS5 DS8

lemma cross_flatMap (z : ℝ) {β : Type} (f : β → List ℝ) :
    ∀ L : List β, L ≠ [] →
      cross z (L.flatMap f) + 1 ≤ (L.map (fun j => cross z (f j) + 1)).sum
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: r, _ => by
    have ih := cross_flatMap z f (y :: r) (by simp)
    rw [List.flatMap_cons, List.map_cons, List.sum_cons]
    have := cross_app z (f x) ((y :: r).flatMap f)
    omega

lemma filterMap_flatMap {β γ : Type} (L : List β) (g : β → List (Option γ)) :
    (L.flatMap g).filterMap id = L.flatMap (fun j => (g j).filterMap id) := by
  induction L with
  | nil => rfl
  | cons x r ih => rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, ih]

lemma vals_flat (A : ADST Elt) : A.vals = A.levels.flatMap (fun j => (A.comp j).vals) := by
  unfold ADST.vals ADST.stored ADST.flat
  rw [filterMap_flatMap, List.map_flatMap]
  rfl

lemma sum_levels (d : ℕ) :
    (((List.range d).reverse.map (· + 1)).map (fun j => 4 * j + 1)).sum = 2 * d ^ 2 + 3 * d := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp
    ring

lemma cross_A (A : ADST Elt)
    (hA : ∀ j, 1 ≤ j → j ≤ A.d → Inv j (A.comp j) ∧ (A.comp j).holes = 0) (z : ℝ) :
    cross z A.vals ≤ 4 * A.d ^ 2 := by
  rw [vals_flat]
  rcases Nat.eq_zero_or_pos A.d with hd | hd
  · have : A.levels = [] := by simp [ADST.levels, hd]
    rw [this]; simp [cross_nil]
  have hne : A.levels ≠ [] := by
    simp [ADST.levels]; omega
  have h1 := cross_flatMap z (fun j => (A.comp j).vals) A.levels hne
  have h2 : (A.levels.map (fun j => cross z (A.comp j).vals + 1)).sum ≤
      (A.levels.map (fun j => 4 * j + 1)).sum := by
    apply List.sum_le_sum
    intro j hj
    simp only [ADST.levels, List.mem_map, List.mem_reverse, List.mem_range] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    have := cr (A.comp (k + 1)) (k + 1) (hA (k + 1) (by omega) (by omega)).1 z
    omega
  have h3 : (A.levels.map (fun j => 4 * j + 1)).sum = 2 * A.d ^ 2 + 3 * A.d := by
    unfold ADST.levels; exact sum_levels A.d
  rw [h3] at h2
  have : 2 * A.d ^ 2 + 3 * A.d ≤ 4 * A.d ^ 2 + 1 := by nlinarith
  omega

end DS22

open DynSort in
theorem solution (A : ADST Elt)
    (hA : ∀ j, 1 ≤ j → j ≤ A.d → Inv j (A.comp j) ∧ (A.comp j).holes = 0)
    (A' : List ℝ) (hsub : A'.Sublist A.vals) :
    (∀ z : ℝ, cross z A' ≤ 4 * A.d ^ 2) ∧
      ∀ a b : ℝ, a ≤ b → (∀ v ∈ A', a ≤ v ∧ v ≤ b) →
        cost A' ≤ 4 * (A.d : ℝ) ^ 2 * (b - a) := by
  have hcr : ∀ z : ℝ, cross z A.vals ≤ 4 * A.d ^ 2 := DS22.cross_A A hA
  refine ⟨fun z => ((DS5.sub_le z hsub).2).trans (hcr z), ?_⟩
  intro a b hab hv
  have h5 := (DS5_lemma5 A.vals A' hsub).2 (4 * (A.d : ℝ) ^ 2) (fun z => by
    exact_mod_cast hcr z)
  have hopt : opt A' ≤ b - a := by
    rcases hM : A'.max? with _ | M
    · rw [List.max?_eq_none_iff] at hM
      rw [hM]; simp [opt]; linarith
    rcases hm : A'.min? with _ | m
    · rw [List.min?_eq_none_iff] at hm
      rw [hm] at hM; simp at hM
    have hM' := List.max?_eq_some_iff.1 hM
    have hm' := List.min?_eq_some_iff.1 hm
    have : opt A' = M - m := by simp [opt, hM, hm]
    rw [this]
    have := (hv M hM'.1).2
    have := (hv m hm'.1).1
    linarith
  have hC : (0 : ℝ) ≤ 4 * (A.d : ℝ) ^ 2 := by positivity
  calc cost A' ≤ 4 * (A.d : ℝ) ^ 2 * opt A' := h5
    _ ≤ 4 * (A.d : ℝ) ^ 2 * (b - a) := mul_le_mul_of_nonneg_left hopt hC

#print axioms solution
