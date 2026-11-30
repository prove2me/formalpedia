-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.uniform_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:35:16.100018+00:00
-- url     : https://prove2.me/submissions/b9ce4345-1015-44f9-9105-2f15ccc19f36

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

open WatsonPseudodeterminism.MASeparation WatsonPseudodeterminism.MASeparation.LB

namespace UNIFAux

/-- ±1 sign of a bit. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_eq_pow (b : Bool) : sg b = (-1 : ℝ) ^ (if b then 1 else 0 : ℕ) := by
  cases b <;> simp [sg]

lemma sg_gadget {h : ℕ} (u v : Block h) :
    sg (gadget u v) = ∏ j : Fin h, sg (u j && v j) := by
  simp only [sg_eq_pow, Finset.prod_pow_eq_pow_sum]
  unfold gadget
  set S := ∑ i : Fin h, (if u i && v i then 1 else 0 : ℕ)
  rcases Nat.even_or_odd S with hS | hS
  · have : ¬ S % 2 = 1 := by rw [Nat.even_iff] at hS; omega
    simp [this, hS.neg_one_pow]
  · have : S % 2 = 1 := Nat.odd_iff.mp hS
    simp [this, hS.neg_one_pow]

lemma sg_and_mul (a b c : Bool) : sg (a && b) * sg (a && c) = sg (a && xor b c) := by
  cases a <;> cases b <;> cases c <;> simp [sg]

lemma sum_sg_and (c : Bool) : ∑ b : Bool, sg (b && c) = if c then 0 else 2 := by
  cases c <;> simp [sg]

/-- character sum over one block -/
lemma block_char_sum {h : ℕ} (w : Block h) :
    ∑ v : Block h, ∏ j : Fin h, sg (v j && w j) =
      if (∀ j, w j = false) then (2 : ℝ) ^ h else 0 := by
  rw [← Fintype.prod_sum (fun j b => sg (b && w j))]
  simp only [sum_sg_and]
  split_ifs with hw
  · rw [Finset.prod_congr rfl (fun j _ => by rw [if_neg (by simp [hw j])])]
    simp
  · push Not at hw
    obtain ⟨j, hj⟩ := hw
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp at hj; simp [hj]

/-- the set of block inputs vanishing off `T` -/
def Uset {h m : ℕ} (T : Finset (Fin m)) : Finset (BlockInput h m) :=
  Fintype.piFinset (fun i => if i ∈ T then (Finset.univ : Finset (Block h)) else {fun _ => false})

def proj {h m : ℕ} (T : Finset (Fin m)) (x : BlockInput h m) : BlockInput h m :=
  fun i => if i ∈ T then x i else fun _ => false

lemma proj_mem {h m : ℕ} (T : Finset (Fin m)) (x : BlockInput h m) : proj T x ∈ Uset T := by
  rw [Uset, Fintype.mem_piFinset]
  intro i
  by_cases hi : i ∈ T <;> simp [proj, hi]

/-- character sum over `Uset T` -/
lemma char_sum {h m : ℕ} (T : Finset (Fin m)) (w : BlockInput h m) :
    ∑ u ∈ (Uset T : Finset (BlockInput h m)), ∏ i ∈ T, ∏ j : Fin h, sg (u i j && w i j) =
      if (∀ i ∈ T, ∀ j, w i j = false) then (2 : ℝ) ^ (h * T.card) else 0 := by
  classical
  have key : ∀ u : BlockInput h m, ∏ i ∈ T, ∏ j : Fin h, sg (u i j && w i j) =
      ∏ i, (fun i (v : Block h) => if i ∈ T then ∏ j : Fin h, sg (v j && w i j) else 1) i (u i) := by
    intro u
    simp only
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [key]
  have hp := Finset.prod_univ_sum
    (fun i => if i ∈ T then (Finset.univ : Finset (Block h)) else {fun _ => false})
    (fun i (v : Block h) => if i ∈ T then ∏ j : Fin h, sg (v j && w i j) else (1 : ℝ))
  rw [Uset, ← hp]
  have h2 : ∀ i, (∑ v ∈ (if i ∈ T then (Finset.univ : Finset (Block h)) else {fun _ => false}),
      (if i ∈ T then ∏ j : Fin h, sg (v j && w i j) else 1)) =
      if i ∈ T then (if (∀ j, w i j = false) then (2 : ℝ) ^ h else 0) else 1 := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hi, if_true]; exact block_char_sum (w i)
    · simp [hi]
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  split_ifs with hw
  · rw [Finset.prod_congr rfl (fun i hi => by rw [if_pos (hw i hi)])]
    simp [pow_mul]
  · push Not at hw
    obtain ⟨i, hi, j, hj⟩ := hw
    apply Finset.prod_eq_zero hi
    rw [if_neg]; push Not; exact ⟨j, hj⟩

/-- the character χ_T -/
def chi {h m : ℕ} (T : Finset (Fin m)) (x y : BlockInput h m) : ℝ :=
  ∏ i ∈ T, sg (gadget (x i) (y i))

lemma chi_eq {h m : ℕ} (T : Finset (Fin m)) (x y : BlockInput h m) :
    chi T x y = ∏ i ∈ T, ∏ j : Fin h, sg (x i j && y i j) := by
  unfold chi; exact Finset.prod_congr rfl (fun i _ => sg_gadget _ _)

lemma chi_proj {h m : ℕ} (T : Finset (Fin m)) (x y : BlockInput h m) :
    chi T (proj T x) y = chi T x y := by
  unfold chi proj; exact Finset.prod_congr rfl (fun i hi => by simp [hi])

lemma chi_mul {h m : ℕ} (T : Finset (Fin m)) (u y y' : BlockInput h m) :
    chi T u y * chi T u y' = ∏ i ∈ T, ∏ j : Fin h, sg (u i j && xor (y i j) (y' i j)) := by
  rw [chi_eq, chi_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun j _ => sg_and_mul _ _ _)

lemma parseval {h m : ℕ} (T : Finset (Fin m)) (B : Finset (BlockInput h m)) :
    ∑ u ∈ (Uset T : Finset (BlockInput h m)), (∑ y ∈ B, chi T u y) ^ 2 =
      (2 : ℝ) ^ (h * T.card) * ∑ y ∈ B, ((B.filter (fun y' => ∀ i ∈ T, y' i = y i)).card : ℝ) := by
  classical
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fun y => Finset.sum_comm (s := (Uset T : Finset (BlockInput h m))) (t := B)
    (f := fun u y' => chi T u y * chi T u y')]
  simp_rw [chi_mul, char_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y' _ => ?_)
  have hc : (∀ i ∈ T, ∀ j, xor (y i j) (y' i j) = false) ↔ (∀ i ∈ T, y' i = y i) := by
    constructor
    · intro H i hi; funext j; have := H i hi j; revert this; cases y i j <;> cases y' i j <;> simp
    · intro H i hi j; rw [H i hi]; simp
  by_cases hcc : ∀ i ∈ T, y' i = y i
  · rw [if_pos (hc.2 hcc), if_pos hcc, mul_one]
  · rw [if_neg (fun h' => hcc (hc.1 h')), if_neg hcc, mul_zero]

lemma bias {h m : ℕ} (A B : Finset (BlockInput h m)) (T : Finset (Fin m)) (MA MB : ℝ)
    (hA : ∀ u : BlockInput h m, ((A.filter (fun x => ∀ i ∈ T, x i = u i)).card : ℝ) ≤ MA)
    (hB : ∀ u : BlockInput h m, ((B.filter (fun x => ∀ i ∈ T, x i = u i)).card : ℝ) ≤ MB) :
    (∑ x ∈ A, ∑ y ∈ B, chi T x y) ^ 2 ≤
      (MA * A.card) * ((2 : ℝ) ^ (h * T.card) * (B.card * MB)) := by
  classical
  set G : BlockInput h m → ℝ := fun u => ∑ y ∈ B, chi T u y with hG
  have hmaps : ∀ x ∈ A, proj T x ∈ (Uset T : Finset (BlockInput h m)) := fun x _ => proj_mem T x
  have e1 : ∑ x ∈ A, ∑ y ∈ B, chi T x y =
      ∑ u ∈ (Uset T : Finset (BlockInput h m)),
        ((A.filter (fun x => proj T x = u)).card : ℝ) * G u := by
    have : ∑ x ∈ A, ∑ y ∈ B, chi T x y = ∑ x ∈ A, G (proj T x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [hG, chi_proj]
    rw [this, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.1 hx).2]), Finset.sum_const,
      nsmul_eq_mul]
  have ha_le : ∀ u, ((A.filter (fun x => proj T x = u)).card : ℝ) ≤ MA := by
    intro u
    refine le_trans ?_ (hA u)
    exact_mod_cast Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, fun i hi => ?_⟩
      rw [← hx.2]; simp [proj, hi])
  have hsuma : ∑ u ∈ (Uset T : Finset (BlockInput h m)),
      ((A.filter (fun x => proj T x = u)).card : ℝ) = A.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
  have hsq : ∑ u ∈ (Uset T : Finset (BlockInput h m)),
      ((A.filter (fun x => proj T x = u)).card : ℝ) ^ 2 ≤ MA * A.card := by
    rw [← hsuma, Finset.mul_sum]
    refine Finset.sum_le_sum (fun u _ => ?_)
    rw [sq]; exact mul_le_mul_of_nonneg_right (ha_le u) (by positivity)
  have hG2 : ∑ u ∈ (Uset T : Finset (BlockInput h m)), G u ^ 2 ≤
      (2 : ℝ) ^ (h * T.card) * (B.card * MB) := by
    rw [hG, parseval]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ y ∈ B, ((B.filter (fun y' => ∀ i ∈ T, y' i = y i)).card : ℝ)
        ≤ ∑ y ∈ B, MB := Finset.sum_le_sum (fun y _ => hB y)
      _ = B.card * MB := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [e1]
  calc _ ≤ (∑ u ∈ (Uset T : Finset (BlockInput h m)),
          ((A.filter (fun x => proj T x = u)).card : ℝ) ^ 2) *
        ∑ u ∈ (Uset T : Finset (BlockInput h m)), G u ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul hsq hG2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (le_trans (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hsq)

lemma one_add_sg_mul (a b : Bool) : 1 + sg a * sg b = if a = b then 2 else 0 := by
  cases a <;> cases b <;> norm_num [sg]

lemma expand {h m : ℕ} (F : Finset (Fin m)) (z : Fin m → Bool) (x y : BlockInput h m) :
    (2 : ℝ) ^ F.card * (if ∀ i ∈ F, gadget (x i) (y i) = z i then 1 else 0) =
      ∑ T ∈ F.powerset, (∏ i ∈ T, sg (z i)) * chi T x y := by
  have h1 : (2 : ℝ) ^ F.card * (if ∀ i ∈ F, gadget (x i) (y i) = z i then 1 else 0) =
      ∏ i ∈ F, (1 + sg (gadget (x i) (y i)) * sg (z i)) := by
    simp_rw [one_add_sg_mul]
    split_ifs with hw
    · rw [Finset.prod_congr rfl (fun i hi => by rw [if_pos (hw i hi)])]; simp
    · push Not at hw
      obtain ⟨i, hi, hne⟩ := hw
      rw [mul_zero, Finset.prod_eq_zero hi (by rw [if_neg hne])]
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_mul_distrib, chi, mul_comm]

lemma count_expand {h m : ℕ} (A B : Finset (BlockInput h m)) (F : Finset (Fin m))
    (z : Fin m → Bool) :
    (2 : ℝ) ^ F.card *
        ((((A ×ˢ B).filter (fun p => ∀ i ∈ F, gadget (p.1 i) (p.2 i) = z i)).card : ℕ) : ℝ) =
      ∑ T ∈ F.powerset, (∏ i ∈ T, sg (z i)) * ∑ x ∈ A, ∑ y ∈ B, chi T x y := by
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_product]

lemma abs_prod_sg {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) :
    |∏ i ∈ T, sg (z i)| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ => by cases z i <;> simp [sg])

/-- generic version with an abstract per-coordinate bias `q` -/
lemma uniform_generic {h m : ℕ} (A B : Finset (BlockInput h m)) (F : Finset (Fin m))
    (z : Fin m → Bool) (q : ℝ)
    (hbias : ∀ T ⊆ F, T.Nonempty →
      |∑ x ∈ A, ∑ y ∈ B, chi T x y| ≤ (A.card : ℝ) * B.card * q ^ T.card) :
    |(2 : ℝ) ^ F.card *
        ((((A ×ˢ B).filter (fun p => ∀ i ∈ F, gadget (p.1 i) (p.2 i) = z i)).card : ℕ) : ℝ) -
        (A.card : ℝ) * B.card| ≤ (A.card : ℝ) * B.card * ((q + 1) ^ F.card - 1) := by
  classical
  rw [count_expand]
  have hmem : (∅ : Finset (Fin m)) ∈ F.powerset := Finset.empty_mem_powerset F
  rw [← Finset.add_sum_erase _ _ hmem]
  have h0 : (∏ i ∈ (∅ : Finset (Fin m)), sg (z i)) * ∑ x ∈ A, ∑ y ∈ B, chi ∅ x y =
      (A.card : ℝ) * B.card := by
    simp [chi]
  rw [h0, add_sub_cancel_left]
  have hpow : ∑ T ∈ F.powerset, q ^ T.card = (q + 1) ^ F.card := by
    rw [← Finset.sum_pow_mul_eq_add_pow]; simp
  rw [← hpow, ← Finset.add_sum_erase _ _ hmem, Finset.card_empty, pow_zero,
    add_sub_cancel_left, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun T hT => ?_))
  rw [abs_mul, abs_prod_sg, one_mul]
  have hT' : T ⊆ F ∧ T ≠ ∅ := by
    simp only [Finset.mem_erase, Finset.mem_powerset] at hT; exact ⟨hT.2, hT.1⟩
  exact hbias T hT'.1 (Finset.nonempty_iff_ne_empty.2 hT'.2)

lemma numeric (K N : ℕ) (hK : 10 ≤ K) (hN : N ≤ 2 ^ K) :
    (((2 : ℝ) ^ (10 * K))⁻¹ + 1) ^ N - 1 ≤ 1 / 200 := by
  set q : ℝ := ((2 : ℝ) ^ (10 * K))⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hx : (N : ℝ) * q ≤ 1 / 1000 := by
    have h1 : (N : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast hN
    have h2 : (2 : ℝ) ^ (10 * K) = (2 : ℝ) ^ K * (2 : ℝ) ^ (9 * K) := by
      rw [← pow_add]; ring_nf
    have h3 : (1000 : ℝ) ≤ (2 : ℝ) ^ (9 * K) := by
      calc (1000 : ℝ) ≤ (2 : ℝ) ^ 90 := by norm_num
        _ ≤ (2 : ℝ) ^ (9 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [hq, h2, mul_inv, ← mul_assoc]
    have h4 : (N : ℝ) * ((2 : ℝ) ^ K)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact h1
    calc (N : ℝ) * ((2 : ℝ) ^ K)⁻¹ * ((2 : ℝ) ^ (9 * K))⁻¹ ≤ 1 * ((2 : ℝ) ^ (9 * K))⁻¹ :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ 1 / 1000 := by
          rw [one_mul, one_div]; exact inv_anti₀ (by norm_num) h3
  have hq1 : q ≤ 1 := by
    rw [hq]; apply inv_le_one_of_one_le₀; exact one_le_pow₀ (by norm_num)
  have hbern : 1 - (N : ℝ) * q ≤ (1 - q) ^ N := by
    have := one_add_mul_le_pow (a := -q) (by linarith) N
    simpa [sub_eq_add_neg, mul_neg] using this
  have hprod : (q + 1) ^ N * (1 - q) ^ N ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have hY : (q + 1) ^ N * (1 - (N : ℝ) * q) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hbern (by positivity)) hprod
  have hpos : 0 < 1 - (N : ℝ) * q := by linarith
  have hY2 : (q + 1) ^ N ≤ 1 / (1 - (N : ℝ) * q) := by
    rw [le_div_iff₀ hpos]; exact hY
  have hY3 : 1 / (1 - (N : ℝ) * q) ≤ 1 + 1 / 200 := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

lemma rpow_conv (K t : ℕ) :
    (2 : ℝ) ^ (-((0.6 : ℝ) * ((100 * K : ℕ) : ℝ) * (t : ℝ))) =
      ((((2 : ℝ) ^ (10 * K))⁻¹) ^ t) ^ 6 := by
  have : -((0.6 : ℝ) * ((100 * K : ℕ) : ℝ) * (t : ℝ)) = -(((60 * K * t : ℕ) : ℝ)) := by
    push_cast; ring
  rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow, inv_pow, ← pow_mul,
    ← pow_mul]
  ring_nf

end UNIFAux

open UNIFAux in
theorem uniform_of_dense_aux (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (A B : Finset (BlockInput (gadgetLength n) m)) (F : Finset (Fin m))
    (hA : BlockDense 0.6 A F) (hB : BlockDense 0.6 B F) (z : Fin m → Bool) :
    |((((A ×ˢ B).filter (fun p => ∀ i ∈ F, gadget (p.1 i) (p.2 i) = z i)).card : ℕ) : ℝ) -
        ((A.card : ℝ) * B.card) / 2 ^ F.card| ≤
      (1 / 200 : ℝ) * (((A.card : ℝ) * B.card) / 2 ^ F.card) := by
  set K := Nat.clog 2 n with hKdef
  have hK : 10 ≤ K := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 10 (by norm_num)] at this
  have hFn : F.card ≤ 2 ^ K := by
    calc F.card ≤ m := by simpa using Finset.card_le_univ F
      _ ≤ n := hm
      _ ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) n
  set Q : ℝ := (2 : ℝ) ^ (10 * K) with hQ
  set q : ℝ := Q⁻¹ with hq
  have hgl : gadgetLength n = 100 * K := rfl
  have hbias : ∀ T ⊆ F, T.Nonempty →
      |∑ x ∈ A, ∑ y ∈ B, chi T x y| ≤ (A.card : ℝ) * B.card * q ^ T.card := by
    intro T hT hne
    have hc : (2 : ℝ) ^ (-((0.6 : ℝ) * ((gadgetLength n : ℕ) : ℝ) * (T.card : ℝ))) =
        (q ^ T.card) ^ 6 := by rw [hgl]; exact rpow_conv K _
    have hA' : ∀ u : BlockInput (gadgetLength n) m, ((A.filter (fun x => ∀ i ∈ T, x i = u i)).card : ℝ) ≤
        (q ^ T.card) ^ 6 * A.card := by
      intro u; have := hA T hT hne u; rwa [hc] at this
    have hB' : ∀ u : BlockInput (gadgetLength n) m, ((B.filter (fun x => ∀ i ∈ T, x i = u i)).card : ℝ) ≤
        (q ^ T.card) ^ 6 * B.card := by
      intro u; have := hB T hT hne u; rwa [hc] at this
    have hb := bias A B T _ _ hA' hB'
    have hpow : (2 : ℝ) ^ (gadgetLength n * T.card) = (Q ^ T.card) ^ 10 := by
      rw [hgl, hQ, ← pow_mul, ← pow_mul]; ring_nf
    rw [hpow] at hb
    have hQq : Q ^ T.card * q ^ T.card = 1 := by
      rw [← mul_pow, hq, mul_inv_cancel₀ (by positivity), one_pow]
    have heq : (q ^ T.card) ^ 6 * (A.card : ℝ) * A.card *
        ((Q ^ T.card) ^ 10 * (B.card * ((q ^ T.card) ^ 6 * B.card))) =
        ((A.card : ℝ) * B.card * q ^ T.card) ^ 2 := by
      have : (q ^ T.card) ^ 6 * (Q ^ T.card) ^ 10 * (q ^ T.card) ^ 6 = (q ^ T.card) ^ 2 := by
        calc (q ^ T.card) ^ 6 * (Q ^ T.card) ^ 10 * (q ^ T.card) ^ 6
            = (Q ^ T.card * q ^ T.card) ^ 10 * (q ^ T.card) ^ 2 := by ring
          _ = (q ^ T.card) ^ 2 := by rw [hQq]; ring
      linear_combination ((A.card : ℝ) ^ 2 * (B.card : ℝ) ^ 2) * this
    rw [heq] at hb
    have hnn : 0 ≤ (A.card : ℝ) * B.card * q ^ T.card := by positivity
    exact (sq_le_sq₀ (abs_nonneg _) hnn).1 (by rwa [sq_abs])
  have hg := uniform_generic A B F z q hbias
  have hnum := numeric K F.card hK hFn
  have h2F : (0 : ℝ) < 2 ^ F.card := by positivity
  set C : ℝ := ((((A ×ˢ B).filter (fun p => ∀ i ∈ F, gadget (p.1 i) (p.2 i) = z i)).card : ℕ) : ℝ)
  have hAB : 0 ≤ (A.card : ℝ) * B.card := by positivity
  have key : |2 ^ F.card * C - (A.card : ℝ) * B.card| ≤ (1 / 200) * ((A.card : ℝ) * B.card) :=
    le_trans hg (by rw [mul_comm (1 / 200 : ℝ)]; exact mul_le_mul_of_nonneg_left hnum hAB)
  have : C - (A.card : ℝ) * B.card / 2 ^ F.card =
      (2 ^ F.card * C - (A.card : ℝ) * B.card) / 2 ^ F.card := by
    field_simp
  rw [this, abs_div, abs_of_pos h2F, div_le_iff₀ h2F, mul_div_assoc', div_mul_cancel₀ _ h2F.ne']
  exact key

theorem solution (n m : ℕ) (hn : 2 ^ 10 ≤ n) (hm : m ≤ n)
    (A B : Finset (BlockInput (gadgetLength n) m)) (F : Finset (Fin m))
    (hA : BlockDense 0.6 A F) (hB : BlockDense 0.6 B F) (z : Fin m → Bool) :
    |((((A ×ˢ B).filter (fun p => ∀ i ∈ F, gadget (p.1 i) (p.2 i) = z i)).card : ℕ) : ℝ) -
        ((A.card : ℝ) * B.card) / 2 ^ F.card| ≤
      (1 / 200 : ℝ) * (((A.card : ℝ) * B.card) / 2 ^ F.card) :=
  uniform_of_dense_aux n m hn hm A B F hA hB z
