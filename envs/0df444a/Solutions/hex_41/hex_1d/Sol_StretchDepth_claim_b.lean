-- Prove2me | solution 1 for StretchDepth.claim_b
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:13:33.658485+00:00
-- url     : https://prove2.me/submissions/fd4e34db-f811-4db7-8b4b-9dbdcd75cb00

import Mathlib
import Definitions.hex_18.hex_61.Def_StretchDepth_Qset

set_option autoImplicit false


namespace SDP
open StretchDepth

theorem card_bits (k : ℕ) : (Fintype.card (Bits k) : ℝ) = 2 ^ k := by
  simp [Bits, Fintype.card_fun]

theorem swap_update {n N : ℕ} (w : Bits n) (f : (Bits n → Bits N) → Bits N → ℝ) :
    ∑ G : Bits n → Bits N, ∑ z : Bits N, f (Function.update G w z) z =
      ∑ G : Bits n → Bits N, ∑ _u : Bits N, f G (G w) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : (Bits n → Bits N) × Bits N ≃ (Bits n → Bits N) × Bits N :=
    { toFun := fun p => (Function.update p.1 w p.2, p.1 w)
      invFun := fun p => (Function.update p.1 w p.2, p.1 w)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact Fintype.sum_equiv e _ _ (fun p => by simp [e])

theorem rot3 {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem rot3' {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c :=
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ a, ∑ c, f a b c := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, f a b c := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

end SDP

open StretchDepth in
theorem SDP_sol {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : (Bits n → Bits N) → Finset (Bits n) → Bits N → ℝ) :
    avgPlanted p (fun G S _ z => F G S z) =
        (∑ z : Bits N, avgGS p fun G S => F G S z) / 2 ^ N ∧
      avgPlanted p (fun G S w z => F (Function.update G w z) S z) =
        (∑ w : Bits n, avgGS p fun G S => F G S (G w)) / 2 ^ n := by
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  unfold avgPlanted avgGS
  simp only [Finset.mul_sum, Finset.sum_div]
  constructor
  · calc _ = ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), ∑ z : Bits N,
            (2 : ℝ) ^ n * (setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, SDP.card_bits, Finset.mul_sum]
      _ = ∑ z : Bits N, ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
            (2 : ℝ) ^ n * (setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          exact SDP.rot3 _
      _ = _ := by
          apply Finset.sum_congr rfl; intro z _
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          field_simp
  · calc _ = ∑ S : Finset (Bits n), ∑ w : Bits n, ∑ G : Bits n → Bits N, ∑ z : Bits N,
            setWeight p S * (F (Function.update G w z) S z / (2 ^ n * 2 ^ N)) /
              2 ^ (N * 2 ^ n) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          exact Finset.sum_comm
      _ = ∑ S : Finset (Bits n), ∑ w : Bits n, ∑ G : Bits n → Bits N,
            (2 : ℝ) ^ N * (setWeight p S * (F G S (G w) / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) := by
          apply Finset.sum_congr rfl; intro S _
          apply Finset.sum_congr rfl; intro w _
          rw [SDP.swap_update w (fun G z => setWeight p S * (F G S z / (2 ^ n * 2 ^ N)) /
            2 ^ (N * 2 ^ n))]
          apply Finset.sum_congr rfl; intro G _
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, SDP.card_bits]
      _ = ∑ w : Bits n, ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n),
            (2 : ℝ) ^ N * (setWeight p S * (F G S (G w) / (2 ^ n * 2 ^ N)) / 2 ^ (N * 2 ^ n)) :=
          SDP.rot3' _
      _ = _ := by
          apply Finset.sum_congr rfl; intro w _
          apply Finset.sum_congr rfl; intro G _
          apply Finset.sum_congr rfl; intro S _
          field_simp



namespace SDQ
open StretchDepth QAlgorithms

variable {n N m M : ℕ}

theorem run_update (F : Bits n → Bits N) (w : Bits n) (z : Bits N) (t : RoundTree n N M)
    (hw : w ∉ (queriesOf F t).flatten) : run (Function.update F w z) t = run F t := by
  induction t with
  | output y => rfl
  | round ws k ih =>
    simp only [queriesOf, List.flatten_cons, List.mem_append, not_or] at hw
    have hans : (fun i : Fin ws.length => Function.update F w z (ws.get i)) =
        fun i => F (ws.get i) := by
      funext i
      have : ws.get i ≠ w := fun h => hw.1 (h ▸ List.get_mem ws i)
      rw [Function.update_of_ne this]
    simp only [run]
    rw [hans]
    exact ih _ hw.2

theorem eval_congr {ι κ α : Type*} (t : DecisionTree ι κ α) (x x' : ι → κ)
    (h : ∀ i ∈ pathQueries t x, x' i = x i) : t.eval x' = t.eval x := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    simp only [pathQueries, List.mem_cons] at h
    simp only [DecisionTree.eval]
    rw [h i (Or.inl rfl)]
    exact ih _ (fun j hj => h j (Or.inr hj))

theorem part_a (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (t : QProc n N M) (G : Bits n → Bits N) (S : Finset (Bits n)) (w : Bits n) (z : Bits N)
    (hw : w ∉ Qset H wit t G (insert w S)) :
    ∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S)) i =
          oracle G (testOf H (freeOn G (insert w S))) i := by
  intro i hi
  have hQ : ∀ s ∈ (match i with
      | Sum.inl w => ({w} : Finset (Bits n))
      | Sum.inr y =>
        if testOf H (freeOn G (insert w S)) y = true then
          (queriesOf (wit (freeOn G (insert w S)) y).2
            (H (wit (freeOn G (insert w S)) y).1)).flatten.toFinset
        else ∅), s ≠ w := by
    intro s hs hsw
    apply hw
    unfold Qset
    rw [Finset.mem_biUnion]
    exact ⟨i, List.mem_toFinset.mpr hi, hsw ▸ hs⟩
  rcases i with w' | y
  · have hne : w' ≠ w := hQ w' (Finset.mem_singleton_self _)
    simp only [oracle, Sum.elim_inl, Function.update_of_ne hne]
  · simp only [oracle, Sum.elim_inr, Sum.inr.injEq]
    -- ρ1 extends ρ+
    have hext : ∀ F : Bits n → Bits N, Extends F (freeOn (Function.update G w z) S) →
        Extends F (freeOn G (insert w S)) := by
      intro F hF w' a ha
      unfold freeOn at ha
      by_cases h1 : w' ∈ insert w S
      · rw [if_pos h1] at ha; cases ha
      · rw [if_neg h1] at ha
        have hw' : w' ≠ w := fun h => h1 (h ▸ Finset.mem_insert_self _ _)
        have hS : w' ∉ S := fun h => h1 (Finset.mem_insert_of_mem h)
        apply hF w' a
        unfold freeOn
        rw [if_neg hS, Function.update_of_ne hw']
        exact ha
    have hT : testOf H (freeOn (Function.update G w z) S) y =
        testOf H (freeOn G (insert w S)) y := by
      classical
      by_cases hTp : testOf H (freeOn G (insert w S)) y = true
      · rw [hTp]
        obtain ⟨hF0, hrun⟩ := hwit _ _ hTp
        set F0 := (wit (freeOn G (insert w S)) y).2
        set x0 := (wit (freeOn G (insert w S)) y).1
        have hnq : w ∉ (queriesOf F0 (H x0)).flatten := by
          intro hmem
          have := hQ w (by simp only [hTp, if_true]; exact List.mem_toFinset.mpr hmem)
          exact this rfl
        unfold testOf
        rw [decide_eq_true_iff]
        refine ⟨Function.update F0 w z, ?_, x0, by rw [run_update F0 w z _ hnq]; exact hrun⟩
        intro w' a ha
        unfold freeOn at ha
        by_cases hS : w' ∈ S
        · rw [if_pos hS] at ha; cases ha
        · rw [if_neg hS] at ha
          by_cases hww : w' = w
          · subst hww
            rw [Function.update_self] at ha
            rw [Function.update_self]; exact Option.some.inj ha
          · rw [Function.update_of_ne hww] at ha ⊢
            apply hF0 w' a
            unfold freeOn
            have : w' ∉ insert w S := by
              rw [Finset.mem_insert, not_or]; exact ⟨hww, hS⟩
            rw [if_neg this]; exact ha
      · have hf : testOf H (freeOn G (insert w S)) y = false := by simpa using hTp
        rw [hf]
        unfold testOf at hf ⊢
        rw [decide_eq_false_iff_not] at hf ⊢
        rintro ⟨F, hF, x, hx⟩
        exact hf ⟨F, hext F hF, x, hx⟩
    rw [hT]

end SDQ

open StretchDepth QAlgorithms in
theorem SDQ_sol {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (t : QProc n N M) (G : Bits n → Bits N) (S : Finset (Bits n)) (w : Bits n) (z : Bits N)
    (hw : w ∉ Qset H wit t G (insert w S)) :
    (∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S)) i =
          oracle G (testOf H (freeOn G (insert w S))) i) ∧
      (∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
        oracle G (testOf H (freeOn G S)) i = oracle G (testOf H (freeOn G (insert w S))) i) ∧
      t.eval (oracle (Function.update G w z) (testOf H (freeOn (Function.update G w z) S))) =
        t.eval (oracle G (testOf H (freeOn G (insert w S)))) ∧
      t.eval (oracle G (testOf H (freeOn G S))) =
        t.eval (oracle G (testOf H (freeOn G (insert w S)))) := by
  have ha := SDQ.part_a H wit hwit t G S w z hw
  have hb : ∀ i ∈ pathQueries t (oracle G (testOf H (freeOn G (insert w S)))),
      oracle G (testOf H (freeOn G S)) i = oracle G (testOf H (freeOn G (insert w S))) i := by
    have := SDQ.part_a H wit hwit t G S w (G w) hw
    simpa only [Function.update_eq_self] using this
  exact ⟨ha, hb, SDQ.eval_congr t _ _ ha, SDQ.eval_congr t _ _ hb⟩



namespace PMQ
open StretchDepth QAlgorithms

theorem pathQueries_length {ι κ α : Type*} (t : DecisionTree ι κ α) (x : ι → κ) :
    (pathQueries t x).length = t.queries x := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    simp only [pathQueries, DecisionTree.queries, List.length_cons, ih]; omega

theorem card_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (t : QProc n N M)
    (qR qH : ℕ)
    (hR : ∀ (G : Bits n → Bits N) (T : Bits M → Bool), t.queries (oracle G T) ≤ qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (G : Bits n → Bits N) (Splus : Finset (Bits n)) :
    (Qset H wit t G Splus).card ≤ qR * (1 + qH) := by
  unfold Qset
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1 + qH) (fun q _ => ?_)).trans ?_
  · rcases q with w | y
    · simp
    · dsimp only
      split_ifs
      · refine (List.toFinset_card_le _).trans ?_
        have := hH (wit (freeOn G Splus) y).2 (wit (freeOn G Splus) y).1
        unfold numQueries at this; omega
      · simp
  · rw [Finset.sum_const, smul_eq_mul]
    have h1 := List.toFinset_card_le (pathQueries t (oracle G (testOf H (freeOn G Splus))))
    rw [pathQueries_length] at h1
    have h2 := hR G (testOf H (freeOn G Splus))
    exact Nat.mul_le_mul_right _ (h1.trans h2)

theorem wt_insert {n : ℕ} (p : ℝ) (w : Bits n) (t : Finset (Bits n)) (hw : w ∉ t) :
    p * setWeight p t = (1 - p) * setWeight p (insert w t) := by
  unfold setWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  rw [if_neg hw, if_pos (Finset.mem_insert_self w t)]
  have : ∏ x ∈ Finset.univ.erase w, (if x ∈ t then p else 1 - p) =
      ∏ x ∈ Finset.univ.erase w, (if x ∈ insert w t then p else 1 - p) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hx, false_or]
  rw [this]; ring

theorem wt_nonneg {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Bits n)) :
    0 ≤ setWeight p S := by
  unfold setWeight
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

theorem wt_sum {n : ℕ} (p : ℝ) : ∑ S : Finset (Bits n), setWeight p S = 1 := by
  classical
  have h := Finset.prod_add (fun _ : Bits n => p) (fun _ => 1 - p) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold setWeight
  rw [Finset.prod_ite]
  congr 2
  · ext x; simp
  · ext x; simp

theorem planted_sum {n : ℕ} (p : ℝ) (w : Bits n) (h : Finset (Bits n) → ℝ) :
    p * ∑ S : Finset (Bits n), setWeight p S * h (insert w S) =
      ∑ S : Finset (Bits n), setWeight p S * (if w ∈ S then h S else 0) := by
  have hu : (Finset.univ : Finset (Finset (Bits n))) =
      (insert w (Finset.univ.erase w)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ w), Finset.powerset_univ]
  have hw : w ∉ Finset.univ.erase w := Finset.notMem_erase w _
  rw [hu, Finset.sum_powerset_insert hw, Finset.sum_powerset_insert hw, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hnt : ∀ t ∈ (Finset.univ.erase w).powerset, w ∉ t :=
    fun t ht hwt => hw (Finset.mem_powerset.1 ht hwt)
  rw [Finset.sum_congr rfl (fun t ht => show setWeight p t * (if w ∈ t then h t else 0) = 0 by
      rw [if_neg (hnt t ht), mul_zero]), Finset.sum_const_zero, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.insert_idem, if_pos (Finset.mem_insert_self w t)]
  have := wt_insert p w t (hnt t ht)
  linear_combination h (insert w t) * this

theorem card_fun_real {n N : ℕ} :
    ((Fintype.card (Bits n → Bits N) : ℕ) : ℝ) = 2 ^ (N * 2 ^ n) := by
  simp [Bits, pow_mul]

theorem inner_bound {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (K : ℕ)
    (Q : Finset (Bits n) → Finset (Bits n)) (hK : ∀ U, (Q U).card ≤ K) :
    p * ∑ w : Bits n, ∑ S : Finset (Bits n),
      setWeight p S * (if w ∈ Q (insert w S) then (1 : ℝ) else 0) ≤ K := by
  classical
  rw [Finset.mul_sum]
  calc ∑ w : Bits n, p * ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ Q (insert w S) then (1 : ℝ) else 0)
      = ∑ w : Bits n, ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        exact planted_sum p w (fun U => if w ∈ Q U then (1 : ℝ) else 0)
    _ = ∑ S : Finset (Bits n), setWeight p S *
        ∑ w : Bits n, (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ S : Finset (Bits n), setWeight p S * (K : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg p hp0.le hp1 S)
        calc ∑ w : Bits n, (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0)
            ≤ ∑ w : Bits n, (if w ∈ Q S then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs <;> norm_num
          _ = ((Q S).card : ℝ) := by
              rw [Finset.sum_boole]; congr 2; ext x; simp
          _ ≤ K := by exact_mod_cast hK S
    _ = K := by rw [← Finset.sum_mul, wt_sum, one_mul]

theorem main_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N))
    (f : Bits N → QProc n N M) (K : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK : ∀ (G : Bits n → Bits N) (U : Finset (Bits n)) (z : Bits N),
      (Qset H wit (f z) G U).card ≤ K) :
    probPlanted p (fun G S w z => w ∈ Qset H wit (f z) G (insert w S)) ≤
      K / (p * 2 ^ n) := by
  unfold probPlanted avgPlanted avgGS
  have hc : (0 : ℝ) < 2 ^ (N * 2 ^ n) := by positivity
  have hD : (0 : ℝ) < 2 ^ n * 2 ^ N := by positivity
  have hG : ∀ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
      ((∑ w : Bits n, ∑ z : Bits N,
        if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
        2 ^ (N * 2 ^ n) ≤ K / (p * 2 ^ n) / 2 ^ (N * 2 ^ n) := by
    intro G
    have hz : ∀ z : Bits N, ∑ w : Bits n, ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) ≤ K / p := by
      intro z
      rw [le_div_iff₀ hp0, mul_comm]
      exact inner_bound p hp0 hp1 K (fun U => Qset H wit (f z) G U) (fun U => hK G U z)
    have hsum : ∑ S : Finset (Bits n), setWeight p S *
        (∑ w : Bits n, ∑ z : Bits N,
          if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) =
        ∑ z : Bits N, ∑ w : Bits n, ∑ S : Finset (Bits n),
          setWeight p S * (if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    have hle : ∑ S : Finset (Bits n), setWeight p S *
        (∑ w : Bits n, ∑ z : Bits N,
          if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) ≤ 2 ^ N * (K / p) := by
      rw [hsum]
      refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : ((Fintype.card (Bits N) : ℕ) : ℝ) = 2 ^ N := by simp [Bits]
      rw [this]
    calc ∑ S : Finset (Bits n), setWeight p S *
          ((∑ w : Bits n, ∑ z : Bits N,
            if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
            2 ^ (N * 2 ^ n)
        = (∑ S : Finset (Bits n), setWeight p S *
          (∑ w : Bits n, ∑ z : Bits N,
            if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0)) /
            (2 ^ n * 2 ^ N) / 2 ^ (N * 2 ^ n) := by
          rw [Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
      _ ≤ 2 ^ N * (K / p) / (2 ^ n * 2 ^ N) / 2 ^ (N * 2 ^ n) := by
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle hD.le) hc.le
      _ = K / (p * 2 ^ n) / 2 ^ (N * 2 ^ n) := by
          congr 1
          rw [div_eq_div_iff hD.ne' (by positivity)]
          field_simp
  have hfin : ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
      ((∑ w : Bits n, ∑ z : Bits N,
        if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
        2 ^ (N * 2 ^ n) ≤ K / (p * 2 ^ n) := by
    refine (Finset.sum_le_sum fun G _ => hG G).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_real]
    rw [mul_div_cancel₀ _ hc.ne']
  beta_reduce
  convert hfin

end PMQ

open StretchDepth PMQ in
theorem PMQ_sol {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (f : Bits N → QProc n N M) (qR qH : ℕ)
    (hR : ∀ (z : Bits N) (G : Bits n → Bits N) (T : Bits M → Bool),
      (f z).queries (oracle G T) ≤ qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ (G : Bits n → Bits N) (Splus : Finset (Bits n)) (z : Bits N),
      (Qset H wit (f z) G Splus).card ≤ qR * (1 + qH)) ∧
    probPlanted p (fun G S w z => w ∈ Qset H wit (f z) G (insert w S)) ≤
      Real.exp (-(p * 2 ^ n) / 8) + 2 * (qR : ℝ) * (1 + (qH : ℝ)) / (p * 2 ^ n) := by
  have hcard : ∀ (G : StretchDepth.Bits n → StretchDepth.Bits N)
      (Splus : Finset (StretchDepth.Bits n)) (z : StretchDepth.Bits N),
      (StretchDepth.Qset H wit (f z) G Splus).card ≤ qR * (1 + qH) :=
    fun G Splus z => card_bound H wit (f z) qR qH (hR z) hH G Splus
  refine ⟨hcard, ?_⟩
  have hb := main_bound H wit f (qR * (1 + qH)) p hp0 hp1 hcard
  have hpos : (0 : ℝ) < p * 2 ^ n := by positivity
  have hK0 : (0 : ℝ) ≤ ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by positivity
  have he := Real.exp_pos (-(p * 2 ^ n) / 8)
  have h2 : 2 * (qR : ℝ) * (1 + (qH : ℝ)) / (p * 2 ^ n) =
      2 * (((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n)) := by
    push_cast; ring
  rw [h2]; linarith

namespace CB
open StretchDepth QAlgorithms

theorem rot {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm

theorem avgGS_mono {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f g : (Bits n → Bits N) → Finset (Bits n) → ℝ) (h : ∀ G S, f G S ≤ g G S) :
    avgGS p f ≤ avgGS p g := by
  unfold avgGS
  refine Finset.sum_le_sum fun G _ => Finset.sum_le_sum fun S _ => ?_
  have := PMQ.wt_nonneg p hp0 hp1 S
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h G S) this) (by positivity)

theorem avgGS_sub {n N : ℕ} (p : ℝ) (f g : (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => f G S - g G S) = avgGS p f - avgGS p g := by
  unfold avgGS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

theorem avgGS_finsum {n N : ℕ} {ι : Type*} [Fintype ι] (p : ℝ) (a : ι → ℝ)
    (f : ι → (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => ∑ i, a i * f i G S) = ∑ i, a i * avgGS p (f i) := by
  unfold avgGS
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [rot]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun G _ =>
    Finset.sum_congr rfl fun S _ => ?_
  ring

theorem avgGS_sum_div {n N : ℕ} {ι : Type*} [Fintype ι] (p : ℝ) (c : ℝ)
    (f : ι → (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => (∑ i, f i G S) / c) = (∑ i, avgGS p (f i)) / c := by
  have h1 : (fun G S => (∑ i, f i G S) / c) = fun G S => ∑ i, (1 / c) * f i G S := by
    funext G S; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [h1, avgGS_finsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

theorem avgGS_const_mul {n N : ℕ} (p : ℝ) (a : ℝ)
    (f : (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    avgGS p (fun G S => a * f G S) = a * avgGS p f := by
  have := avgGS_finsum (ι := Unit) p (fun _ => a) (fun _ => f)
  simpa using this

theorem avgGS_one {n N : ℕ} (p : ℝ) :
    avgGS p (fun (_ : Bits n → Bits N) (_ : Finset (Bits n)) => (1 : ℝ)) = 1 := by
  unfold avgGS
  have hc : (0 : ℝ) < 2 ^ (N * 2 ^ n) := by positivity
  simp only [mul_one]
  rw [Finset.sum_congr rfl fun G _ => (Finset.sum_div _ _ _).symm]
  simp only [PMQ.wt_sum]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, PMQ.card_fun_real]
  field_simp

theorem avgPlanted_sub {n N : ℕ} (p : ℝ)
    (X Y : (Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → ℝ) :
    avgPlanted p (fun G S w z => X G S w z - Y G S w z) = avgPlanted p X - avgPlanted p Y := by
  unfold avgPlanted
  rw [← avgGS_sub]
  congr 1
  funext G S
  rw [← sub_div]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_sub_distrib]

theorem avgPlanted_mono {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X Y : (Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → ℝ)
    (h : ∀ G S w z, X G S w z ≤ Y G S w z) : avgPlanted p X ≤ avgPlanted p Y := by
  unfold avgPlanted
  refine avgGS_mono p hp0 hp1 _ _ fun G S => ?_
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun z _ => h G S w z

theorem avgPlanted_fin {n N : ℕ} {Φ : Type*} [Fintype Φ] (p : ℝ) (a : Φ → ℝ)
    (X : Φ → (Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → ℝ) :
    avgPlanted p (fun G S w z => ∑ φ, a φ * X φ G S w z) =
      ∑ φ, a φ * avgPlanted p (X φ) := by
  unfold avgPlanted
  rw [← avgGS_finsum]
  congr 1
  funext G S
  rw [rot]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]

theorem map_fin {Φ : Type*} [Fintype Φ] (P : PMF Φ) (π : Φ → Bool) :
    ((P.map π) true).toReal = ∑ φ, (P φ).toReal * (if π φ = true then (1 : ℝ) else 0) := by
  rw [PMF.map_apply, tsum_fintype (L := .unconditional _), ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun φ _ => ?_
    rcases Bool.eq_false_or_eq_true (π φ) with h | h <;> simp [h]
  · intro φ _
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

theorem toReal_sum_one {Φ : Type*} [Fintype Φ] (P : PMF Φ) : ∑ φ, (P φ).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun φ _ => PMF.apply_ne_top _ _),
    ← tsum_fintype (L := .unconditional _), P.tsum_coe, ENNReal.toReal_one]

theorem pmf_diff {α : Type*} (R : PMF α) (e1 e2 c : α → Bool)
    (h : ∀ a, c a = false → e1 a = e2 a) :
    ((R.map e1) true).toReal - ((R.map e2) true).toReal ≤ ((R.map c) true).toReal := by
  have hle : (R.map e1) true ≤ (R.map e2) true + (R.map c) true := by
    simp only [PMF.map_apply]
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rcases Bool.eq_false_or_eq_true (c a) with hc | hc
    · rcases Bool.eq_false_or_eq_true (e1 a) with he | he <;> simp [hc, he]
    · have := h a hc
      rcases Bool.eq_false_or_eq_true (e1 a) with he | he <;> simp [hc, he, ← this]
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _,
    PMF.apply_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h2
  linarith

theorem exp_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (R : PMF (Bits N → QProc n N M)) (qR qH : ℕ) (hR : WithinQueries R qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    avgGS p (fun G S => SAdv R G (testOf H (freeOn G S))) ≤
      ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by
  classical
  let F : (Bits n → Bits N) → Finset (Bits n) → Bits N → ℝ :=
    fun G S z => acceptProb R G (testOf H (freeOn G S)) z
  have hsplit : avgGS p (fun G S => SAdv R G (testOf H (freeOn G S))) =
      (∑ w : Bits n, avgGS p (fun G S => F G S (G w))) / 2 ^ n -
        (∑ z : Bits N, avgGS p (fun G S => F G S z)) / 2 ^ N := by
    unfold SAdv
    rw [avgGS_sub]
    rw [avgGS_sum_div p (2 ^ n) (fun w G S => F G S (G w)),
      avgGS_sum_div p (2 ^ N) (fun z G S => F G S z)]
  obtain ⟨h1, h2⟩ := SDP_sol p hp0.le hp1 F
  rw [hsplit, ← h1, ← h2, ← avgPlanted_sub]
  letI : Fintype (Bits n → Bits N → Bool) := Pi.instFintype
  letI : Fintype (Finset (Bits n) → Bits n → Bits N → Bool) := Pi.instFintype
  letI : Fintype ((Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → Bool) :=
    Pi.instFintype
  let g : (Bits N → QProc n N M) →
      ((Bits n → Bits N) → Finset (Bits n) → Bits n → Bits N → Bool) :=
    fun f G S w z => decide (w ∈ Qset H wit (f z) G (insert w S))
  have hK : ∀ φ ∈ (R.map g).support,
      avgPlanted p (fun G S w z => if φ G S w z = true then (1 : ℝ) else 0) ≤
        ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by
    intro φ hφ
    rw [PMF.mem_support_map_iff] at hφ
    obtain ⟨f, hf, rfl⟩ := hφ
    have hcard : ∀ (G : Bits n → Bits N) (U : Finset (Bits n)) (z : Bits N),
        (Qset H wit (f z) G U).card ≤ qR * (1 + qH) := fun G U z =>
      PMQ.card_bound H wit (f z) qR qH (fun G T => hR f hf z G T) hH G U
    have hb := PMQ.main_bound H wit f (qR * (1 + qH)) p hp0 hp1 hcard
    refine le_of_eq_of_le ?_ hb
    unfold probPlanted
    congr 1
    funext G S w z
    by_cases h : w ∈ Qset H wit (f z) G (insert w S) <;> simp [g, h]
  calc avgPlanted p (fun G S w z => F (Function.update G w z) S z - F G S z)
      ≤ avgPlanted p (fun G S w z =>
          ((R.map fun f => g f G S w z) true).toReal) := by
        refine avgPlanted_mono p hp0.le hp1 _ _ fun G S w z => ?_
        refine pmf_diff R _ _ (fun f => g f G S w z) fun f hc => ?_
        have hw : w ∉ Qset H wit (f z) G (insert w S) := by
          simpa [g] using hc
        obtain ⟨-, -, e1, e2⟩ := SDQ_sol H wit hwit (f z) G S w z hw
        exact e1.trans e2.symm
    _ = avgPlanted p (fun G S w z => ∑ φ, ((R.map g) φ).toReal *
          (if φ G S w z = true then (1 : ℝ) else 0)) := by
        congr 1
        funext G S w z
        rw [← map_fin, PMF.map_comp]
        rfl
    _ = ∑ φ, ((R.map g) φ).toReal *
          avgPlanted p (fun G S w z => if φ G S w z = true then (1 : ℝ) else 0) :=
        avgPlanted_fin p _ _
    _ ≤ ∑ φ, ((R.map g) φ).toReal * (((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n)) := by
        refine Finset.sum_le_sum fun φ _ => ?_
        by_cases h0 : (R.map g) φ = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hK φ ((PMF.mem_support_iff _ _).2 h0))
            ENNReal.toReal_nonneg
    _ = ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by
        rw [← Finset.sum_mul, toReal_sum_one, one_mul]

theorem markov {n N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ε : ℝ) (hε : 0 < ε)
    (X : (Bits n → Bits N) → Finset (Bits n) → ℝ) (hX : ∀ G S, 0 ≤ X G S) :
    ε * probGS p (fun G S => ε ≤ X G S) ≤ avgGS p X := by
  unfold probGS
  rw [← avgGS_const_mul]
  refine avgGS_mono p hp0 hp1 _ _ fun G S => ?_
  split_ifs with h
  · linarith
  · simpa using hX G S

theorem compl {n N : ℕ} (p : ℝ) (ε : ℝ) (X : (Bits n → Bits N) → Finset (Bits n) → ℝ) :
    probGS p (fun G S => X G S < ε) = 1 - probGS p (fun G S => ε ≤ X G S) := by
  classical
  unfold probGS
  calc avgGS p (fun G S => if X G S < ε then (1 : ℝ) else 0)
      = avgGS p (fun G S => 1 - if ε ≤ X G S then (1 : ℝ) else 0) := by
        congr 1
        funext G S
        by_cases h : X G S < ε
        · rw [if_pos h, if_neg (not_le.2 h)]; ring
        · rw [if_neg h, if_pos (not_lt.1 h)]; ring
    _ = 1 - avgGS p (fun G S => if ε ≤ X G S then (1 : ℝ) else 0) := by
        rw [avgGS_sub p (fun _ _ => 1), avgGS_one]

end CB

open StretchDepth CB in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n N m M qR qH : ℕ) (ε s : ℝ) (H : Bits m → RoundTree n N M)
      (R : PMF (Bits N → QProc n N M)),
      n < N → m < M → 1 ≤ qR → 1 ≤ qH → 0 < ε → ε ≤ 1 →
      C * ((max qR qH : ℕ) : ℝ) ^ 2 / ε ≤ s → s / 2 ^ n ≤ 1 →
      WithinQueries R qR → (∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH) →
      (∀ (G : Bits n → Bits N) (T : Bits M → Bool), 0 ≤ SAdv R G T) →
      1 / 2 < probGS (s / 2 ^ n) (fun G S => SAdv R G (testOf H (freeOn G S)) < ε) := by
  refine ⟨16, by norm_num, ?_⟩
  intro n N m M qR qH ε s H R _ _ hqR hqH hε0 _ hs hp1 hR hH hS
  classical
  let wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N) := fun ρ y =>
    if h : ∃ F : Bits n → Bits N, Extends F ρ ∧ ∃ x, run F (H x) = y then
      (Classical.choose (Classical.choose_spec h).2, Classical.choose h)
    else default
  have hwit : IsWitness H wit := by
    intro ρ y hy
    have h : ∃ F : Bits n → Bits N, Extends F ρ ∧ ∃ x, run F (H x) = y := by
      unfold testOf at hy; exact of_decide_eq_true hy
    simp only [wit, dif_pos h]
    exact ⟨(Classical.choose_spec h).1, Classical.choose_spec (Classical.choose_spec h).2⟩
  have hq1 : (1 : ℝ) ≤ ((max qR qH : ℕ) : ℝ) := by
    exact_mod_cast le_trans hqR (le_max_left qR qH)
  have hqR' : (qR : ℝ) ≤ ((max qR qH : ℕ) : ℝ) := by exact_mod_cast le_max_left qR qH
  have hqH' : (qH : ℝ) ≤ ((max qR qH : ℕ) : ℝ) := by exact_mod_cast le_max_right qR qH
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hp0 : 0 < s / 2 ^ n := by positivity
  have hE := exp_bound H wit hwit R qR qH hR hH (s / 2 ^ n) hp0 hp1
  have hps : s / 2 ^ n * 2 ^ n = s := div_mul_cancel₀ s (by positivity)
  rw [hps] at hE
  have h16 : 16 * ((max qR qH : ℕ) : ℝ) ^ 2 ≤ ε * s := by
    rw [div_le_iff₀ hε0] at hs; linarith
  have hK : 8 * ((qR * (1 + qH) : ℕ) : ℝ) ≤ ε * s := by
    push_cast
    have : (qR : ℝ) * (1 + qH) ≤ ((max qR qH : ℕ) : ℝ) * (1 + ((max qR qH : ℕ) : ℝ)) :=
      mul_le_mul hqR' (by linarith) (by positivity) (by linarith)
    nlinarith
  have hE2 : avgGS (s / 2 ^ n) (fun G S => SAdv R G (testOf H (freeOn G S))) ≤ ε / 8 := by
    refine hE.trans ?_
    rw [div_le_iff₀ hs0]; linarith
  have hM := markov (s / 2 ^ n) hp0.le hp1 ε hε0
    (fun G S => SAdv R G (testOf H (freeOn G S))) (fun G S => hS G _)
  rw [CB.compl]
  have : probGS (s / 2 ^ n) (fun G S => ε ≤ SAdv R G (testOf H (freeOn G S))) ≤ 1 / 8 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc hε0
    linarith
  linarith
