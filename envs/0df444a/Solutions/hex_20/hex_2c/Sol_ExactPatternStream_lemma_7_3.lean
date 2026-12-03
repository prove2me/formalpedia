-- Prove2me | solution 1 for ExactPatternStream.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @cecece
-- created : 2026-12-02T21:06:29.057155+00:00
-- url     : https://prove2.me/submissions/0ce646d6-03b5-4096-9f7e-545f6effa53b

import Mathlib
import Definitions.hex_37.hex_0d.Def_ExactPatternStream_Strings
import Definitions.hex_b5.hex_ec.Def_ExactPatternStream_LinearMaps
import Definitions.hex_d9.hex_68.Def_ExactPatternStream_HashFamily
import Theorems.hex_0e.hex_3b.Thm_ExactPatternStream_lemma_7_1

open ExactPatternStream
open scoped BigOperators

/- Keep the complete triples. The final one or two coordinates pass through
   mabD unaltered, so discarding them cannot conceal a newly created match. -/
private def triples {F : Type*} : List F → List (Fin 3 → F)
  | x :: y :: z :: xs => ![x,y,z] :: triples xs
  | _ => []

private theorem triples_length {F : Type*} (x : List F) : (triples x).length = x.length / 3 := by
  match x with
  | [] | [_] | [_, _] => norm_num [triples]
  | _ :: _ :: _ :: xs => simp only [triples, List.length_cons, triples_length xs]; omega

private theorem reduced_length {F : Type*} [Field F] (a b : F) (x : List F) :
    (mabD a b x).length = dNext x.length := by
  match x with
  | [] | [_] | [_, _] => norm_num [mabD, ExactPatternStream.dNext]
  | _ :: _ :: _ :: xs =>
    simp only [mabD, List.length_cons, reduced_length a b xs, ExactPatternStream.dNext]
    omega

private theorem short_symbol {F : Type*} [Field F] (a b : F) (x : List F) (h : x.length < 3) :
    triples x = [] ∧ mabD a b x = x := by
  match x with
  | [] | [_] | [_, _] => exact ⟨rfl, rfl⟩
  | _ :: _ :: _ :: _ => simp at h; omega

private theorem triple_compare {F : Type*} [Field F] (a b : F) (x y : List F)
    (hlen : x.length = y.length) (hred : mabD a b x = mabD a b y) :
    (triples x).map (mab a b) = (triples y).map (mab a b) ∧ (triples x = triples y → x = y) := by
  match x, y with
  | x₁ :: x₂ :: x₃ :: xs, y₁ :: y₂ :: y₃ :: ys =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [mabD, List.cons.injEq] at hred
    obtain ⟨ht, hi⟩ := triple_compare a b xs ys hlen hred.2.2
    refine ⟨?_, ?_⟩
    · simp only [triples, List.map_cons, List.cons.injEq]
      exact ⟨by funext i; fin_cases i <;> simp [mab, hred.1, hred.2.1], ht⟩
    · simp only [triples, List.cons.injEq]
      rintro ⟨hh, hd⟩
      exact ⟨congrFun hh 0, congrFun hh 1, congrFun hh 2, hi hd⟩
  | [], y | [_], y | [_,_], y =>
    have hx : _ := short_symbol a b y (by simp at hlen; omega)
    simp only [mabD, triples, hx.1, hx.2, List.map_nil] at hred ⊢
    exact ⟨True.intro, fun _ => hred⟩
  | _ :: _ :: _ :: _, [] => simp at hlen
  | _ :: _ :: _ :: _, [_] => simp at hlen
  | _ :: _ :: _ :: _, [_,_] => simp at hlen
termination_by x.length

private theorem flat_length {A B : Type*} (f : A → List B) (xs : List A) (q : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) : (xs.flatMap f).length = xs.length*q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun a ha => h a (by simp [ha])), Nat.add_mul, Nat.add_comm]

private theorem flat_take_drop {A B : Type*} (f : A → List B) (xs : List A) (q k : ℕ)
    (h : ∀ x ∈ xs, (f x).length = q) :
    (xs.flatMap f).take (k*q) = (xs.take k).flatMap f ∧
    (xs.flatMap f).drop (k*q) = (xs.drop k).flatMap f := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨ht, hd⟩ := ih k (fun a ha => h a (by simp [ha]))
      have hx := h x (by simp)
      simp [Nat.succ_mul, List.take_append, List.drop_append, hx, ht, hd]

private theorem flat_slice {A B : Type*} (f : A → List B) (T : List A) (q v m : ℕ)
    (h : ∀ x ∈ T, (f x).length = q) :
    slice (T.flatMap f) (v*q) (v*q + m*q) = (slice T v (v+m)).flatMap f := by
  simp only [slice, Nat.add_sub_cancel_left]
  rw [(flat_take_drop f T q v h).2]
  exact (flat_take_drop f (T.drop v) q m (fun x hx => h x (List.mem_of_mem_drop hx))).1

private theorem slice_map {A B : Type*} (f : A → B) (xs : List A) (v k : ℕ) :
    slice (xs.map f) v (v+k) = (slice xs v (v+k)).map f := by simp [slice]

private theorem occ_map_mono {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (P T : List A) : occ P T ⊆ occ (P.map f) (T.map f) := by
  intro v hv
  simp only [occ, Finset.mem_filter, Finset.mem_range, List.length_map, slice_map] at *
  exact ⟨hv.1, congrArg _ hv.2⟩

private theorem flat_compare {F : Type*} [Field F] (a b : F) (q : ℕ) (X Y : List (List F))
    (hx : ∀ x ∈ X, (triples x).length = q) (hy : ∀ y ∈ Y, (triples y).length = q)
    (hxy : X.map List.length = Y.map List.length)
    (he : X.map (mabD a b) = Y.map (mabD a b)) :
    (X.flatMap triples).map (mab a b) = (Y.flatMap triples).map (mab a b) ∧
      (X.flatMap triples = Y.flatMap triples → X = Y) := by
  induction X generalizing Y with
  | nil => cases Y <;> simp_all
  | cons x xs ih =>
    cases Y with
    | nil => simp at he
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at he hxy
      obtain ⟨h₁, h₂⟩ := triple_compare a b x y hxy.1 he.1
      obtain ⟨ht, hi⟩ := ih ys (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hxy.2 he.2
      refine ⟨by simp [h₁, ht], ?_⟩
      intro eq
      have hlenx := hx x (by simp)
      have hleny := hy y (by simp)
      have hhead := congrArg (List.take q) eq
      have htail := congrArg (List.drop q) eq
      have head_eq (z : List F) (zs : List (List F)) (hz : (triples z).length = q) :
          ((z :: zs).flatMap triples).take q = triples z := by
        simp only [List.flatMap_cons, List.take_append, hz, Nat.sub_self, List.take_zero, List.append_nil]
        exact List.take_of_length_le (by omega)
      rw [head_eq x xs hlenx, head_eq y ys hleny] at hhead
      have htail' : xs.flatMap triples = ys.flatMap triples := by
        simpa [List.drop_append, hlenx, hleny] using htail
      exact congrArg₂ List.cons (h₂ hhead) (hi htail')

private def Bad {A B : Type*} [DecidableEq A] [DecidableEq B] (P T : List A) (f : A → B) :=
  occ P T ≠ occ (P.map f) (T.map f)

private theorem flatten_bad {F : Type*} [Field F] [DecidableEq F]
    (d : ℕ) (P T : List (List F)) (hP : ∀ x ∈ P, x.length = d) (hT : ∀ x ∈ T, x.length = d)
    (hmn : P.length ≤ T.length) (s : F × F) (h : Bad P T (mabD s.1 s.2)) :
    Bad (P.flatMap triples) (T.flatMap triples) (mab s.1 s.2) := by
  classical
  let q := d/3
  have hp : ∀ x ∈ P, (triples x).length = q := fun x hx => by rw [triples_length, hP x hx]
  have ht : ∀ x ∈ T, (triples x).length = q := fun x hx => by rw [triples_length, hT x hx]
  obtain ⟨v, hv, hno⟩ := Finset.not_subset.mp (show ¬ _ ⊆ occ P T from
    fun hback => h (Finset.Subset.antisymm (occ_map_mono _ _ _) hback))
  simp only [occ, Finset.mem_filter, Finset.mem_range, List.length_map, slice_map] at hv hno
  let S := slice T v (v+P.length)
  have hsub : ∀ x ∈ S, x ∈ T := fun x hx => List.mem_of_mem_drop (List.mem_of_mem_take hx)
  have hslen : S.length = P.length := by simp [S, slice]; omega
  have hwidth (U : List (List F)) (hU : ∀ x ∈ U, x.length = d) :
      U.map List.length = List.replicate U.length d := by
    induction U with
    | nil => simp
    | cons x xs ih => simp [hU x (by simp), ih (fun z hz => hU z (by simp [hz])), List.replicate_succ]
  obtain ⟨hmapped, horig⟩ := flat_compare s.1 s.2 q S P
    (fun x hx => ht x (hsub _ hx)) hp
    (by rw [hwidth S (fun x hx => hT x (hsub _ hx)), hwidth P hP, hslen]) hv.2
  intro he
  have hvn : v + P.length ≤ T.length := by omega
  have hpos : v*q < (T.flatMap triples).length - (P.flatMap triples).length + 1 := by
    rw [flat_length _ _ _ hp, flat_length _ _ _ ht]
    have := Nat.mul_le_mul_right q hvn
    rw [Nat.add_mul] at this
    omega
  have hs : slice (T.flatMap triples) (v*q) (v*q + (P.flatMap triples).length) = S.flatMap triples := by
    rw [flat_length _ _ _ hp]; exact flat_slice triples T q v P.length ht
  have hv' : v*q ∈ occ ((P.flatMap triples).map (mab s.1 s.2)) ((T.flatMap triples).map (mab s.1 s.2)) := by
    simp only [occ, Finset.mem_filter, Finset.mem_range, List.length_map, slice_map, hs]
    exact ⟨hpos, hmapped⟩
  rw [← he] at hv'
  exact hno ⟨hv.1, horig (hs ▸ (Finset.mem_filter.mp hv').2)⟩

private theorem prob_mono {Ω : Type*} [Fintype Ω] {E G : Ω → Prop} (h : ∀ s, E s → G s) :
    unifProb E ≤ unifProb G := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun s _ => h s))

private theorem prob_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) : unifProb E ≤ 1 := by
  classical
  unfold unifProb
  apply (div_le_one (by exact_mod_cast Fintype.card_pos)).2
  exact_mod_cast (Finset.card_le_univ _)

private theorem prob_succ {Ω : Type*} [Fintype Ω] (t : ℕ) (E : (Fin (t+1) → Ω) → Prop) :
    unifProb E = (∑ a : Ω, unifProb (fun s : Fin t → Ω => E (Fin.cons a s))) / (Fintype.card Ω : ℝ) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (t+1) => Ω)
  let val (s : Fin (t+1) → Ω) : ℝ := if E s then 1 else 0
  have hsum : (∑ s, val s) = ∑ a : Ω, ∑ s : Fin t → Ω, val (Fin.cons a s) := by
    rw [← e.sum_comp val, Fintype.sum_prod_type]; rfl
  have hcard : (Fintype.card (Fin (t+1) → Ω) : ℝ) =
      (Fintype.card Ω : ℝ) * (Fintype.card (Fin t → Ω) : ℝ) := by
    exact_mod_cast ((Fintype.card_congr e).symm.trans (Fintype.card_prod _ _))
  unfold unifProb
  simp_rw [Finset.natCast_card_filter]
  change (∑ s, val s) / _ = (∑ a : Ω, (∑ s : Fin t → Ω, val (Fin.cons a s)) / _) / _
  rw [hsum, hcard, ← Finset.sum_div]
  ring

private theorem prob_step {Ω : Type*} [Fintype Ω] [Nonempty Ω] (t : ℕ)
    (E : (Fin (t+1) → Ω) → Prop) (A : Ω → Prop) (B : Ω → (Fin t → Ω) → Prop)
    (u v : ℝ) (hv : 0 ≤ v) (ha : unifProb A ≤ u) (hb : ∀ a, unifProb (B a) ≤ v)
    (split : ∀ a s, E (Fin.cons a s) → A a ∨ B a s) : unifProb E ≤ u + v := by
  classical
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [prob_succ t E]
  calc
    _ ≤ (∑ a : Ω, ((if A a then 1 else 0 : ℝ) + v)) / (Fintype.card Ω : ℝ) := by
      apply div_le_div_of_nonneg_right _ hc.le
      apply Finset.sum_le_sum
      intro a _
      by_cases haa : A a
      · simp only [if_pos haa]
        exact (prob_le_one _).trans (by linarith)
      · simp only [if_neg haa, zero_add]
        exact (prob_mono (fun s hs => (split a s hs).resolve_left haa)).trans (hb a)
    _ = unifProb A + v := by
      simp [Finset.sum_add_distrib, add_div, unifProb, hc.ne', mul_div_cancel_left₀]
    _ ≤ _ := by linarith

private theorem rounds_log {d : ℕ} (hd : 3 ≤ d) :
    (roundsD d : ℝ) ≤ 4 * Real.logb 2 d := by
  let next := ExactPatternStream.dNext
  have step (x : ℕ) (hx : 2 ≤ x) : 2 ≤ next x := by dsimp [next, ExactPatternStream.dNext]; omega
  have half (x : ℕ) (hx : 2 ≤ x) : 2 * (next (next x) - 2) ≤ x - 2 := by
    dsimp [next, ExactPatternStream.dNext]; omega
  have iter (t : ℕ) : 2 ≤ next^[2*t] d ∧ 2^t * (next^[2*t] d - 2) ≤ d - 2 := by
    induction t with
    | zero => simp [show 2 ≤ d by omega]
    | succ t ih =>
      rw [show 2 * (t+1) = 2 + 2*t by omega, Function.iterate_add_apply]
      change 2 ≤ next (next (next^[2*t] d)) ∧ _
      refine ⟨step _ (step _ ih.1), ?_⟩
      rw [pow_succ, Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (half _ ih.1)).trans ih.2
  let t := Nat.log 2 d + 1
  have hlt : d < 2^t := Nat.lt_pow_succ_log_self (by decide) d
  obtain ⟨hmin, hprod⟩ := iter t
  have hlast : next^[2*t] d = 2 := by
    by_contra hh
    have hn : 0 < next^[2*t] d - 2 := by omega
    have := Nat.le_mul_of_pos_right (2^t) hn
    omega
  have hrounds : roundsD d ≤ 2*t := Nat.sInf_le hlast
  have hcast : (roundsD d : ℝ) ≤ 2*((Nat.log 2 d : ℕ) + 1 : ℝ) := by exact_mod_cast hrounds
  have hn := Real.natLog_le_logb d 2
  have hlo : 1 ≤ Real.logb 2 d := by
    calc
      1 = Real.logb 2 2 := by norm_num [Real.logb]
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast (show 2 ≤ d by omega))
  push_cast at hn
  linarith

private noncomputable def oneBound (K : ℝ) (n m d c : ℕ) : ℝ :=
  K * ((n : ℝ) / m) * Real.logb 2 ((m : ℝ) * d) / c

private theorem one_nonneg (K : ℝ) (n m d c : ℕ) (hK : 0 ≤ K) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    0 ≤ oneBound K n m d c := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog := Real.logb_nonneg (b := 2) (by norm_num) (one_le_mul_of_one_le_of_one_le hm' hd')
  unfold oneBound
  positivity

private theorem single_round {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (K : ℝ) (d : ℕ) (hd : 3 ≤ d)
    (hbound : ∀ (P T : List (Fin 3 → F)), 1 ≤ P.length → P.length ≤ T.length →
      unifProb (fun s : F × F => Bad P T (mab s.1 s.2)) ≤
        K * ((T.length : ℝ) / P.length) * Real.logb 2 (2 * P.length) / (Fintype.card F : ℝ))
    (k : ℕ) (P T : List (List F)) (hk : k ≤ d) (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length)
    (hP : ∀ x ∈ P, x.length = k) (hT : ∀ x ∈ T, x.length = k) :
    unifProb (fun s : F × F => Bad P T (mabD s.1 s.2)) ≤
      oneBound (max K 0) T.length P.length d (Fintype.card F) := by
  classical
  by_cases hsmall : k < 3
  · have pass (U : List (List F)) (hU : ∀ x ∈ U, x.length = k) (a b : F) :
        U.map (mabD a b) = U := by
      calc
        _ = U.map id := List.map_congr_left (fun x hx => (short_symbol a b x (hU x hx ▸ hsmall)).2)
        _ = U := List.map_id U
    have hnone (s : F × F) : ¬ Bad P T (mabD s.1 s.2) := by simp [Bad, pass P hP, pass T hT]
    simpa [unifProb, hnone] using (one_nonneg (max K 0) T.length P.length d (Fintype.card F)
      (le_max_right _ _) hm (by omega))
  let q := k/3
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hp : ∀ x ∈ P, (triples x).length = q := fun x hx => by rw [triples_length, hP x hx]
  have ht : ∀ x ∈ T, (triples x).length = q := fun x hx => by rw [triples_length, hT x hx]
  have hpq := flat_length triples P q hp
  have htq := flat_length triples T q ht
  have h₁ : 1 ≤ (P.flatMap triples).length := by rw [hpq]; exact Nat.mul_pos hm hq
  have h₂ : (P.flatMap triples).length ≤ (T.flatMap triples).length := by
    rw [hpq, htq]; exact Nat.mul_le_mul_right _ hmn
  have hh := hbound _ _ h₁ h₂
  rw [hpq, htq] at hh
  push_cast at hh
  have hqr : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [mul_div_mul_right _ _ hqr] at hh
  have hmpos : (0 : ℝ) < P.length := by exact_mod_cast hm
  have hlog : 0 ≤ Real.logb 2 (2 * (↑P.length * (q : ℝ))) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ 2*(P.length*q) by nlinarith))
  have hlog' : Real.logb 2 (2 * (↑P.length * (q : ℝ))) ≤ Real.logb 2 (↑P.length * (d : ℝ)) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    rw [show 2 * (↑P.length * (q : ℝ)) = (P.length : ℝ) * (2*q) by ring]
    apply mul_le_mul_of_nonneg_left _ hmpos.le
    exact_mod_cast (show 2*q ≤ d by dsimp [q]; omega)
  apply (prob_mono (flatten_bad k P T hP hT hmn)).trans
  apply hh.trans
  unfold oneBound
  calc
    _ ≤ max K 0 * ((T.length : ℝ) / P.length) * Real.logb 2 (2 * (↑P.length * (q : ℝ))) /
        (Fintype.card F : ℝ) := by gcongr; exact le_max_left _ _
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_left hlog' (mul_nonneg (le_max_right _ _) (by positivity))

/- Condition on the first seed. Every resulting pair of strings has the same
   lengths and a common new dimension, so the induction bound is uniform in it. -/
private theorem many_rounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (K : ℝ) (hK : 0 ≤ K) (hd : 3 ≤ d)
    (single : ∀ (k : ℕ) (P T : List (List F)), k ≤ d → 1 ≤ P.length → P.length ≤ T.length →
      (∀ x ∈ P, x.length = k) → (∀ x ∈ T, x.length = k) →
      unifProb (fun s : F × F => Bad P T (mabD s.1 s.2)) ≤ oneBound K T.length P.length d (Fintype.card F))
    (t k : ℕ) (P T : List (List F)) (hk : k ≤ d) (hm : 1 ≤ P.length) (hmn : P.length ≤ T.length)
    (hP : ∀ x ∈ P, x.length = k) (hT : ∀ x ∈ T, x.length = k) :
    unifProb (fun s : Fin t → F × F => Bad P T (applyRounds (List.ofFn s))) ≤
      t * oneBound K T.length P.length d (Fintype.card F) := by
  classical
  induction t generalizing k P T with
  | zero =>
    have hnil : @applyRounds F _ [] = id := by funext x; rfl
    simp [Bad, List.ofFn_zero, hnil, unifProb]
  | succ t ih =>
    let f (a : F × F) := mabD a.1 a.2
    let C := oneBound K T.length P.length d (Fintype.card F)
    have hC : 0 ≤ C := one_nonneg K _ _ _ _ hK hm (by omega)
    have hk' : ExactPatternStream.dNext k ≤ d := by unfold ExactPatternStream.dNext; omega
    have width (U : List (List F)) (a : F × F) (h : ∀ x ∈ U, x.length = k) :
        ∀ y ∈ U.map (f a), y.length = ExactPatternStream.dNext k := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      rw [show (f a x).length = ExactPatternStream.dNext x.length from reduced_length _ _ _, h x hx]
    have tail (a : F × F) :
        unifProb (fun s : Fin t → F × F => Bad (P.map (f a)) (T.map (f a)) (applyRounds (List.ofFn s))) ≤ t*C := by
      simpa [C] using ih _ (P.map (f a)) (T.map (f a)) hk' (by simpa) (by simpa) (width _ _ hP) (width _ _ hT)
    have h := prob_step (Ω := F × F) t (fun s => Bad P T (applyRounds (List.ofFn s)))
      (fun a => Bad P T (f a)) _ C (t*C) (by positivity) (single k P T hk hm hmn hP hT) tail (by
        intro a s hbad
        by_contra! hh
        obtain ⟨hh₁, hh₂⟩ := hh
        apply hbad
        unfold Bad at hh₁ hh₂
        push Not at hh₁ hh₂
        have hcomp : applyRounds (List.ofFn (Fin.cons a s)) = (applyRounds (List.ofFn s)) ∘ f a := by
          rw [List.ofFn_cons]
          rfl
        exact hh₁.trans (by simpa only [List.map_map, hcomp] using hh₂))
    push_cast
    calc
      _ ≤ C + t*C := h
      _ = _ := by dsimp [C]; ring

private theorem occ_injective {A B : Type*} [DecidableEq A] [DecidableEq B] (f : A → B)
    (hf : Function.Injective f) (P T : List A) : occ (P.map f) (T.map f) = occ P T := by
  ext v
  simp only [occ, Finset.mem_filter, Finset.mem_range, List.length_map, slice_map]
  exact and_congr_right (fun _ => (List.map_injective_iff.mpr hf).eq_iff)

theorem solution : ∃ K : ℝ, ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ)
    (P T : List (Fin d → F)), 3 ≤ d → 1 ≤ P.length → P.length ≤ T.length →
    unifProb (fun s : Fin (roundsD d) → F × F => occ P T ≠ occ (P.map (rs s)) (T.map (rs s))) ≤
      K * ((T.length : ℝ) / P.length) * Real.logb 2 d * Real.logb 2 ((P.length : ℝ) * d) /
        (Fintype.card F : ℝ) := by
  classical
  obtain ⟨K, hK⟩ := ExactPatternStream.lemma_7_1
  refine ⟨4 * max K 0, ?_⟩
  intro F _ _ _ d P T hd hm hmn
  let toList : (Fin d → F) → List F := List.ofFn
  have width (U : List (Fin d → F)) : ∀ x ∈ U.map toList, x.length = d := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact List.length_ofFn
  have h := many_rounds d (max K 0) (le_max_right _ _) hd
    (single_round K d hd (hK F)) (roundsD d) d (P.map toList) (T.map toList) le_rfl
    (by simpa) (by simpa) (width P) (width T)
  have ho := occ_injective toList List.ofFn_injective P T
  simp only [Bad, ho, List.map_map, List.length_map] at h
  change unifProb (fun s : Fin (roundsD d) → F × F =>
    occ P T ≠ occ (P.map (rs s)) (T.map (rs s))) ≤ _ at h
  apply h.trans
  calc
    _ ≤ (4 * Real.logb 2 d) * oneBound (max K 0) T.length P.length d (Fintype.card F) :=
      mul_le_mul_of_nonneg_right (rounds_log hd) (one_nonneg _ _ _ _ _ (le_max_right _ _) hm (by omega))
    _ = _ := by unfold oneBound; ring
