-- Prove2me | solution 1 for RandOrderSort.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @sakusakushiitake
-- created : 2026-12-10T12:36:54.244167+00:00
-- url     : https://prove2.me/submissions/dc90a01f-8bee-4da9-8c9a-490dc8a16552

import Mathlib

/- Kang and Fan, Optimal High Probability Bounds for Random Order Online Sorting,
   Lemma 4.5. Count marked subfamilies to compare factorial moments. -/
open Finset Real
set_option maxHeartbeats 1200000

private lemma ratio {P K j : ℕ} (hp : 0 < P) (hk : K ≤ P) (hj : j ≤ P) :
    (K.choose j : ℝ) ≤ (P.choose j : ℝ) * ((K:ℝ)/P)^j := by
  have h : (K.descFactorial j : ℝ) ≤ (P.descFactorial j : ℝ) * ((K:ℝ)/P)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_mul,pow_succ]
      have h1 : ((K-j : ℕ):ℝ) ≤ ((P-j : ℕ):ℝ) * ((K:ℝ)/P) := by
        by_cases a : j ≤ K
        · rw [Nat.cast_sub a,Nat.cast_sub (by omega : j ≤ P), ← mul_div_assoc]
          apply (le_div_iff₀ (by positivity : (0:ℝ) < P)).mpr
          nlinarith only [mul_le_mul_of_nonneg_left
            (show (K:ℝ) ≤ P by exact_mod_cast hk) (Nat.cast_nonneg (α := ℝ) j)]
        · rw [Nat.sub_eq_zero_of_le (by omega : K ≤ j), Nat.cast_zero]
          positivity
      refine (mul_le_mul h1 (ih (by omega)) (by positivity) (by positivity)).trans_eq ?_
      ring
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_assoc] at h
  exact le_of_mul_le_mul_left h (by exact_mod_cast Nat.factorial_pos j)

private lemma double_count {P l j : ℕ} (M : Finset ℕ) (hM : M ⊆ range P) (hj : j ≤ l) :
    (∑ S ∈ (range P).powersetCard l, (((S ∩ M).card.choose j) : ℝ)) =
      (M.card.choose j : ℝ) * (P-j).choose (l-j) := by
  let A := (range P).powersetCard l
  let B := M.powersetCard j
  have eq (S : Finset ℕ) :
      (((S ∩ M).card.choose j) : ℝ) = ∑ D ∈ B, if D ⊆ S then (1:ℝ) else 0 := by
    have e : B.filter (· ⊆ S) = (S ∩ M).powersetCard j := by
      ext D
      simp only [B,mem_filter,mem_powersetCard,subset_inter_iff]
      tauto
    rw [← sum_filter, e, sum_const,card_powersetCard,nsmul_eq_mul,mul_one]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _D ∈ B, ((P-j).choose (l-j) : ℝ) := by
      apply sum_congr rfl
      intro D hD
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hD
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,
        card_filter_powersetCard_subset D (range P) l (sub.trans hM) (card ▸ hj),
        card_range,card]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; simp [B]


private lemma expansion {r l : ℕ} (h : r ≤ l) (y : ℝ) :
    (1+y)^r = ∑ j ∈ range (l+1), (r.choose j : ℝ) * y^j := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one]
  simp_rw [mul_comm (y^_) (Nat.cast _)]
  refine sum_subset (range_mono (by omega)) ?_
  intro j _ hj
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hj; omega : r < j)]
  simp

private lemma hyper_pos {P l : ℕ} (M : Finset ℕ) (hp : 0 < P) (hM : M ⊆ range P)
    (hl : l ≤ P) (u : ℝ) (hu : 0 ≤ u) :
    (∑ S ∈ (range P).powersetCard l, exp (u * (S ∩ M).card)) ≤
      (P.choose l : ℝ) * (1 - (M.card:ℝ)/P + (M.card:ℝ)/P * exp u)^l := by
  let y := exp u - 1
  have hy : 0 ≤ y := sub_nonneg.mpr (Real.one_le_exp hu)
  have hm : M.card ≤ P := by simpa using card_le_card hM
  have eq (S : Finset ℕ) (hS : S ∈ (range P).powersetCard l) :
      exp (u * (S ∩ M).card) =
      ∑ j ∈ range (l+1), ((S ∩ M).card.choose j : ℝ) * y^j := by
    have hr := (card_le_card (show S ∩ M ⊆ S from inter_subset_left)).trans (mem_powersetCard.mp hS).2.le
    rw [mul_comm,exp_nat_mul,← expansion hr,show 1+y = exp u by unfold y; ring]
  rw [sum_congr rfl eq, sum_comm, show 1 - (M.card:ℝ)/P + (M.card:ℝ)/P * exp u =
    1 + ((M.card:ℝ)/P)*y by unfold y; ring, expansion le_rfl, mul_sum]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ l := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [← sum_mul,double_count M hM hj']
  have hc : (P.choose l : ℝ) * l.choose j =
      (P.choose j : ℝ) * (P-j).choose (l-j) := by exact_mod_cast Nat.choose_mul hj'
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (ratio hp hm (hj'.trans hl)) (Nat.cast_nonneg (α := ℝ) ((P-j).choose (l-j))))
      (pow_nonneg hy j)).trans_eq ?_
  rw [mul_pow,← mul_assoc (P.choose l : ℝ),hc]
  ring


private lemma hyper {P l : ℕ} (M : Finset ℕ) (hp : 0 < P) (hM : M ⊆ range P)
    (hl : l ≤ P) (u : ℝ) :
    (∑ S ∈ (range P).powersetCard l, exp (u * (S ∩ M).card)) / (P.choose l : ℝ) ≤
      (1 - (M.card:ℝ)/P + (M.card:ℝ)/P * exp u)^l := by
  apply (div_le_iff₀ (by exact_mod_cast Nat.choose_pos hl : (0:ℝ) < P.choose l)).mpr
  rw [mul_comm]
  by_cases hu : 0 ≤ u
  · exact hyper_pos M hp hM hl u hu
  let N := range P \ M
  have hn : N ⊆ range P := sdiff_subset
  have hcard : (N.card : ℝ) = P - (M.card:ℝ) := by
    unfold N
    rw [card_sdiff_of_subset hM,Nat.cast_sub (card_le_card hM),card_range]
  have eq (S : Finset ℕ) (hs : S ∈ (range P).powersetCard l) :
      exp (u * (S ∩ M).card) = exp (u*l) * exp (-u * (S ∩ N).card) := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hs
    have e : S ∩ N = S \ M := by
      ext x
      simp only [N,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
    have h : ((S ∩ M).card : ℝ) + (S ∩ N).card = l := by
      rw [e]
      exact_mod_cast (card_inter_add_card_sdiff S M).trans card
    rw [← exp_add,← h]
    ring_nf
  rw [sum_congr rfl eq,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hyper_pos N hp hn hl (-u) (by linarith))
    (exp_pos _).le).trans_eq ?_
  rw [mul_comm u,exp_nat_mul,mul_left_comm,← mul_pow,hcard,exp_neg]
  congr 2
  field_simp
  ring



private lemma major (l : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (u : ℝ) :
    (1-p+p*exp u)^l ≤ exp (l*p*(exp u-1)) := by
  rw [mul_assoc,exp_nat_mul]
  apply pow_le_pow_left₀ (add_nonneg (sub_nonneg.mpr h1) (by positivity))
  linarith only [Real.add_one_le_exp (p*(exp u-1))]

private lemma tail {A : Type} (S : Finset A) (w z : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (μ : ℝ) (mgf : ∀ u, ∑ i ∈ S, w i * exp (u*z i) ≤ exp (μ*(exp u-1)))
    (P : A → Prop) [DecidablePred P] (u a b : ℝ) (test : ∀ i, P i → u*a ≤ u*z i)
    (hb : μ*(exp u-1) ≤ b + u*a) :
    ∑ i ∈ S.filter P, w i ≤ exp b := by
  apply le_of_mul_le_mul_right _ (exp_pos (u*a))
  rw [sum_mul,← exp_add]
  refine le_trans ?_ ((mgf u).trans (Real.exp_le_exp.mpr hb))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset P S)
    (fun i _ _ => mul_nonneg (hw i) (exp_pos _).le))
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (test i (mem_filter.mp hi).2)) (hw i)

private lemma upper {A : Type} (S : Finset A) (w z : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (μ : ℝ) (mgf : ∀ u, ∑ i ∈ S, w i * exp (u*z i) ≤ exp (μ*(exp u-1)))
    (hm : 0 < μ) (a : ℝ) (ha : μ ≤ a) :
    ∑ i ∈ S.filter (fun i => a ≤ z i), w i ≤ exp (-((a-μ)^2 / (2*a))) := by
  have ha0 := hm.trans_le ha
  let x := (a-μ)/a
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) ha0.le
  have hx1 : x < 1 := (div_lt_one ha0).mpr (by linarith)
  have h : (1-x)*exp x ≤ 1-x^2/2 := by
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_two_add_div_two_sub hx (by linarith))
      (sub_nonneg.mpr hx1.le)).trans ?_
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < 2-x)).mpr
    linarith only [show 0 ≤ x^3 by positivity]
  refine tail S w z hw μ mgf _ x a _ (fun _ hi => mul_le_mul_of_nonneg_left hi hx) ?_
  have ex : μ = a*(1-x) := by unfold x; field_simp; ring
  have eq : (a-μ)^2/(2*a) = a*x^2/2 := by unfold x; field_simp
  rw [eq,ex]
  linarith only [mul_le_mul_of_nonneg_left h ha0.le]

private lemma lower {A : Type} (S : Finset A) (w z : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (μ : ℝ) (mgf : ∀ u, ∑ i ∈ S, w i * exp (u*z i) ≤ exp (μ*(exp u-1)))
    (hm : 0 < μ) (a : ℝ) (ha : a ≤ μ) :
    ∑ i ∈ S.filter (fun i => z i ≤ a), w i ≤ exp (-((μ-a)^2 / (2*μ))) := by
  let x := (μ-a)/μ
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr ha) hm.le
  have h : exp (-x) ≤ 1-x+x^2/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos x)]
    have hp : 0 ≤ 1-x+x^2/2 := by nlinarith [sq_nonneg (x-1)]
    nlinarith only [mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hx) hp,
      show 0 ≤ x^4 by positivity]
  refine tail S w z hw μ mgf _ (-x) a _
    (fun _ hi => mul_le_mul_of_nonpos_left hi (neg_nonpos.mpr hx)) ?_
  have ex : a = μ*(1-x) := by unfold x; field_simp; ring
  have eq : (μ-a)^2/(2*μ) = μ*x^2/2 := by unfold x; field_simp
  rw [eq,ex]
  linarith only [mul_le_mul_of_nonneg_left h hm.le]

theorem solution :
    (∀ (ℓ : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
      (∀ u : ℝ,
        ∑ z ∈ Finset.range (ℓ + 1), (ℓ.choose z : ℝ) * p ^ z * (1 - p) ^ (ℓ - z) * Real.exp (u * z) ≤
            (1 - p + p * Real.exp u) ^ ℓ ∧
          (1 - p + p * Real.exp u) ^ ℓ ≤ Real.exp (ℓ * p * (Real.exp u - 1))) ∧
      (0 < ℓ * p → ∀ a : ℝ, ℓ * p ≤ a →
        ∑ z ∈ (Finset.range (ℓ + 1)).filter (fun z : ℕ => a ≤ (z : ℝ)),
            (ℓ.choose z : ℝ) * p ^ z * (1 - p) ^ (ℓ - z) ≤
          Real.exp (-((a - ℓ * p) ^ 2 / (2 * a)))) ∧
      (0 < ℓ * p → ∀ a : ℝ, 0 ≤ a → a ≤ ℓ * p →
        ∑ z ∈ (Finset.range (ℓ + 1)).filter (fun z : ℕ => (z : ℝ) ≤ a),
            (ℓ.choose z : ℝ) * p ^ z * (1 - p) ^ (ℓ - z) ≤
          Real.exp (-((ℓ * p - a) ^ 2 / (2 * (ℓ * p))))) ∧
      (ℓ * p = 0 → (ℓ.choose 0 : ℝ) * p ^ 0 * (1 - p) ^ (ℓ - 0) = 1)) ∧
    (∀ (P K ℓ : ℕ) (Mk : Finset ℕ), 1 ≤ P → Mk ⊆ Finset.range P → Mk.card = K → ℓ ≤ P →
      (∀ u : ℝ,
        (∑ S ∈ (Finset.range P).powersetCard ℓ, Real.exp (u * (S ∩ Mk).card)) / (P.choose ℓ : ℝ) ≤
            (1 - (K : ℝ) / P + (K : ℝ) / P * Real.exp u) ^ ℓ ∧
          (1 - (K : ℝ) / P + (K : ℝ) / P * Real.exp u) ^ ℓ ≤
            Real.exp (ℓ * (K : ℝ) / P * (Real.exp u - 1))) ∧
      (0 < ℓ * (K : ℝ) / P → ∀ a : ℝ, ℓ * (K : ℝ) / P ≤ a →
        (((Finset.range P).powersetCard ℓ).filter (fun S => a ≤ ((S ∩ Mk).card : ℝ))).card /
            (P.choose ℓ : ℝ) ≤
          Real.exp (-((a - ℓ * (K : ℝ) / P) ^ 2 / (2 * a)))) ∧
      (0 < ℓ * (K : ℝ) / P → ∀ a : ℝ, 0 ≤ a → a ≤ ℓ * (K : ℝ) / P →
        (((Finset.range P).powersetCard ℓ).filter (fun S => ((S ∩ Mk).card : ℝ) ≤ a)).card /
            (P.choose ℓ : ℝ) ≤
          Real.exp (-((ℓ * (K : ℝ) / P - a) ^ 2 / (2 * (ℓ * (K : ℝ) / P))))) ∧
      (ℓ * (K : ℝ) / P = 0 → ∀ S ∈ (Finset.range P).powersetCard ℓ, (S ∩ Mk).card = 0)) := by
  constructor
  · intro l p hp hp1
    let w := fun z : ℕ => (l.choose z : ℝ) * p^z * (1-p)^(l-z)
    have hw (z : ℕ) : 0 ≤ w z :=
      mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hp1) _)
    have eq (u : ℝ) : ∑ z ∈ range (l+1), w z * exp (u*z) =
        (1-p+p*exp u)^l := by
      rw [add_comm (1-p),add_pow]
      apply sum_congr rfl
      intro z _
      rw [mul_comm u,exp_nat_mul,mul_pow]
      unfold w
      ring
    have mg (u : ℝ) := (eq u).le.trans (major l hp hp1 u)
    refine ⟨fun u => ⟨(eq u).le,major l hp hp1 u⟩,
      upper (range (l+1)) w (fun i => i) hw _ mg,
      fun h a _ ha => lower (range (l+1)) w (fun i => i) hw _ mg h a ha,?_⟩
    intro h
    rcases mul_eq_zero.mp h with h | h
    · have hl : l = 0 := by exact_mod_cast h
      simp [hl]
    · simp [h]
  · intro P K l M hp hM hk hl
    subst K
    have h1 : (M.card:ℝ)/P ≤ 1 := (div_le_one (by positivity)).mpr (by
      exact_mod_cast (show M.card ≤ P by simpa using card_le_card hM))
    have maj (u : ℝ) : (1 - (M.card:ℝ)/P + (M.card:ℝ)/P * exp u)^l ≤
        exp (l * (M.card:ℝ)/P * (exp u-1)) := by
      rw [mul_div_assoc]
      exact major l (by positivity) h1 u
    let A := (range P).powersetCard l
    let w := fun _ : Finset ℕ => (P.choose l : ℝ)⁻¹
    let z := fun S : Finset ℕ => ((S ∩ M).card : ℝ)
    have hw (S : Finset ℕ) : 0 ≤ w S := by unfold w; positivity
    have mg (u : ℝ) : ∑ S ∈ A, w S * exp (u*z S) ≤
        exp (l * (M.card:ℝ)/P * (exp u-1)) := by
      unfold w
      rw [← mul_sum,← div_eq_inv_mul]
      exact (hyper M hp hM hl u).trans (maj u)
    refine ⟨fun u => ⟨hyper M hp hM hl u,maj u⟩,?_,?_,?_⟩
    · intro hm a ha
      have h := upper A w z hw _ mg hm a ha
      unfold w at h
      rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
      exact h
    · intro hm a _ ha
      have h := lower A w z hw _ mg hm a ha
      unfold w at h
      rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv] at h
      exact h
    · intro hm S hS
      have hc := (mem_powersetCard.mp hS).2
      have hzero : l = 0 ∨ M.card = 0 := by
        by_contra! h
        exact (ne_of_gt (by have := h.1; have := h.2; positivity :
          0 < l * (M.card:ℝ)/P)) hm
      rcases hzero with h | h
      · simp [card_eq_zero.mp (hc.trans h)]
      · simp [card_eq_zero.mp h]
