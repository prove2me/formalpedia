-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P48.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:14:48.164882+00:00
-- url     : https://prove2.me/submissions/83bee2ec-0cd7-43b6-9e23-da27585625a6

import Definitions.hex_45.hex_5e.Def_QAlgorithms_Papers_Independent_Intakethird100_P48

noncomputable section
open scoped BigOperators TensorProduct
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakethird100.P48

def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sg_add (a b : Bool) : sg (a + b) = sg a * sg b := by
  cases a <;> cases b <;> simp [sg] <;> decide

lemma sg_sum (n : ℕ) (u : Fin n → Bool) : sg (∑ k, u k) = ∏ k, sg (u k) := by
  induction n with
  | zero => simp [sg]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, sg_add, ih]

lemma sg_dot (n : ℕ) (u : Qubits n) : sg (dotBits u (fun _ => true)) = ∏ k, sg (u k) := by
  simp [dotBits, sg_sum]

lemma sum_prod_pow (n : ℕ) (F : Bool → Bool → ℝ) :
    ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, ∏ i, F (u i) (v i) = (∑ b, ∑ c, F b c) ^ n := by
  have h : ∏ _i : Fin n, ∑ p : Bool × Bool, F p.1 p.2 =
      ∑ w : Fin n → Bool × Bool, ∏ i, F (w i).1 (w i).2 := by
    rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_prod_type] at h
  simp only at h
  rw [h]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm _ _ (fun _ => rfl)

lemma indic (a b p q : Bool) (w : ℝ) :
    (if p = a ∧ q = b then w else 0) = (1 + sg a * sg p) / 2 * ((1 + sg b * sg q) / 2) * w := by
  cases a <;> cases b <;> cases p <;> cases q <;> simp [sg]

def Lf (n : ℕ) (Q : Bool → Bool → ℝ) (φ ψ : Bool → ℝ) (u v : Fin n → Bool) : ℝ :=
  (∏ i, φ (u i)) * (∏ i, ψ (v i)) * ∏ i, Q (u i) (v i)

lemma T_eq (n : ℕ) (Q : Bool → Bool → ℝ) (φ ψ : Bool → ℝ) :
    ∑ u : Fin n → Bool, ∑ v : Fin n → Bool, Lf n Q φ ψ u v =
    (∑ b, ∑ c, φ b * ψ c * Q b c) ^ n := by
  rw [← sum_prod_pow]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold Lf
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

lemma law_formula (n : ℕ) (P : Behavior) (x y : Bool)
    (h1 : ∑ a : Bool, ∑ b : Bool, P x y a b = 1) (a b : Bool) :
    parallelOutputLaw (parityProtocol n) P x y a b =
      (1 + sg a * (∑ s : Bool, ∑ t : Bool, sg s * P x y s t) ^ n
        + sg b * (∑ s : Bool, ∑ t : Bool, sg t * P x y s t) ^ n
        + sg a * sg b * (∑ s : Bool, ∑ t : Bool, sg s * sg t * P x y s t) ^ n) / 4 := by
  unfold parallelOutputLaw
  have key : ∀ u v : Qubits n,
      (if (parityProtocol n).aliceOutput x u = a ∧ (parityProtocol n).bobOutput y v = b then
        ∏ i : Fin n, P ((parityProtocol n).aliceInput x i) ((parityProtocol n).bobInput y i) (u i) (v i) else 0) =
      (1/4) * (Lf n (P x y) (fun _ => 1) (fun _ => 1) u v
        + sg a * Lf n (P x y) sg (fun _ => 1) u v
        + sg b * Lf n (P x y) (fun _ => 1) sg u v
        + sg a * sg b * Lf n (P x y) sg sg u v) := by
    intro u v
    have e1 : (parityProtocol n).aliceOutput x u = dotBits u (fun _ => true) := rfl
    have e2 : (parityProtocol n).bobOutput y v = dotBits v (fun _ => true) := rfl
    have e3 : ∏ i : Fin n, P ((parityProtocol n).aliceInput x i) ((parityProtocol n).bobInput y i) (u i) (v i)
        = ∏ i, P x y (u i) (v i) := rfl
    rw [e1, e2, e3, indic, sg_dot, sg_dot]
    unfold Lf
    simp only [Finset.prod_const_one]
    ring
  refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => key u v).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [T_eq n (P x y) (fun _ => 1) (fun _ => 1), T_eq n (P x y) sg (fun _ => 1),
    T_eq n (P x y) (fun _ => 1) sg, T_eq n (P x y) sg sg]
  simp only [mul_one, one_mul, h1]
  have e : ∑ s : Bool, sg s * ∑ t : Bool, P x y s t = ∑ s : Bool, ∑ t : Bool, sg s * P x y s t := by
    simp only [Finset.mul_sum]
  rw [e]
  ring

lemma corr_eq (P : Behavior) (x y : Bool) :
    binaryCorrelator P x y = ∑ s : Bool, ∑ t : Bool, sg s * sg t * P x y s t := by
  simp [Fintype.sum_bool, sg, binaryCorrelator]; ring

lemma out_nonneg (n : ℕ) (P : Behavior) (hP : ∀ x y a b, 0 ≤ P x y a b) (x y a b : Bool) :
    0 ≤ parallelOutputLaw (parityProtocol n) P x y a b := by
  unfold parallelOutputLaw
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
  split_ifs
  · exact Finset.prod_nonneg fun i _ => hP _ _ _ _
  · exact le_refl _

lemma alpha_eq (P : Behavior) (h2 : ∀ x y z a, ∑ b : Bool, P x y a b = ∑ b : Bool, P x z a b)
    (x y z : Bool) :
    ∑ s : Bool, ∑ t : Bool, sg s * P x y s t = ∑ s : Bool, ∑ t : Bool, sg s * P x z s t := by
  have a1 := h2 x y z true
  have a2 := h2 x y z false
  simp only [Fintype.sum_bool, sg] at a1 a2 ⊢
  simp
  linarith

lemma beta_eq (P : Behavior) (h3 : ∀ x z y b, ∑ a : Bool, P x y a b = ∑ a : Bool, P z y a b)
    (x z y : Bool) :
    ∑ s : Bool, ∑ t : Bool, sg t * P x y s t = ∑ s : Bool, ∑ t : Bool, sg t * P z y s t := by
  have a1 := h3 x z y true
  have a2 := h3 x z y false
  simp only [Fintype.sum_bool, sg] at a1 a2 ⊢
  simp
  linarith

lemma out_NS (n : ℕ) (P : Behavior) (hP : IsBinaryNS P) :
    IsBinaryNS (parallelOutputLaw (parityProtocol n) P) := by
  obtain ⟨h0, h1, h2, h3⟩ := hP
  have h1' : ∀ x y, ∑ a : Bool, ∑ b : Bool, P x y a b = 1 := h1
  refine ⟨out_nonneg n P h0, ?_, ?_, ?_⟩
  · intro x y
    simp only [Fintype.sum_bool, law_formula n P x y (h1' x y)]
    simp [sg]; ring
  · intro x y z a
    rw [Fintype.sum_bool, Fintype.sum_bool, law_formula n P x y (h1' x y),
      law_formula n P x y (h1' x y), law_formula n P x z (h1' x z), law_formula n P x z (h1' x z),
      alpha_eq P h2 x y z]
    simp [sg]; ring
  · intro x z y b
    rw [Fintype.sum_bool, Fintype.sum_bool, law_formula n P x y (h1' x y),
      law_formula n P x y (h1' x y), law_formula n P z y (h1' z y), law_formula n P z y (h1' z y),
      beta_eq P h3 x z y]
    cases b <;> simp [sg] <;> ring

lemma out_corr (n : ℕ) (P : Behavior) (hP : IsBinaryNS P) (x y : Bool) :
    binaryCorrelator (parallelOutputLaw (parityProtocol n) P) x y = (binaryCorrelator P x y) ^ n := by
  have h1' : ∀ x y, ∑ a : Bool, ∑ b : Bool, P x y a b = 1 := hP.2.1
  rw [corr_eq, corr_eq]
  simp only [Fintype.sum_bool, law_formula n P x y (h1' x y)]
  simp [sg]; ring

lemma nl_congr (P Q : Behavior) (h : ∀ x y, binaryCorrelator P x y = binaryCorrelator Q x y) :
    nonlocality P = nonlocality Q := by
  unfold nonlocality chshAt
  simp only [h]
lemma box_corr (e d : ℝ) (x y : Bool) :
    binaryCorrelator (parameterBox e d) x y = 1 - 2 * (if x && y then e else d) := by
  cases x <;> cases y <;> simp [binaryCorrelator, parameterBox] <;> ring

lemma box_NS (e d : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    IsBinaryNS (parameterBox e d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y a b
    cases x <;> cases y <;> cases a <;> cases b <;> simp [parameterBox] <;> linarith
  · intro x y
    cases x <;> cases y <;> simp [parameterBox, Fintype.sum_bool] <;> ring
  · intro x y z a
    cases x <;> cases y <;> cases z <;> cases a <;> simp [parameterBox, Fintype.sum_bool] <;> ring
  · intro x z y b
    cases x <;> cases z <;> cases y <;> cases b <;> simp [parameterBox, Fintype.sum_bool] <;> ring

lemma nl_of (P : Behavior) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h00 : binaryCorrelator P false false = 1) (h01 : binaryCorrelator P false true = 1)
    (h10 : binaryCorrelator P true false = 1) (h11 : binaryCorrelator P true true = q) :
    nonlocality P = 3 - q := by
  simp only [nonlocality, chshAt, Bool.not_true, Bool.not_false, h00, h01, h10, h11]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)]
  simp only [max_def]
  split_ifs <;> linarith

lemma eps_NS (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) : IsBinaryNS (epsilonBox e) :=
  box_NS e 0 he0.le (by linarith) le_rfl zero_le_one

lemma eps_nl (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) : nonlocality (epsilonBox e) = 3 - (1 - 2 * e) := by
  refine nl_of _ _ (by linarith) (by linarith) ?_ ?_ ?_ ?_ <;>
    simp [epsilonBox, box_corr]

lemma eps_out_nl (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) (n : ℕ) :
    nonlocality (parallelOutputLaw (parityProtocol n) (epsilonBox e)) = 3 - (1 - 2 * e) ^ n := by
  have hq0 : 0 ≤ 1 - 2 * e := by linarith
  have hq1 : 1 - 2 * e ≤ 1 := by linarith
  refine nl_of _ _ (pow_nonneg hq0 n) (pow_le_one₀ hq0 hq1) ?_ ?_ ?_ ?_ <;>
    (rw [out_corr n _ (eps_NS e he0 he1)]; simp [epsilonBox, box_corr])

lemma eps_distills (e : ℝ) (he0 : 0 < e) (he1 : e < 1 / 2) (n : ℕ) (hn : 1 < n) :
    StrictlyDistills (parityProtocol n) (epsilonBox e) := by
  refine ⟨eps_NS e he0 he1, out_NS n _ (eps_NS e he0 he1), ?_, ?_⟩
  · rw [eps_nl e he0 he1]; linarith
  · rw [eps_nl e he0 he1, eps_out_nl e he0 he1]
    have := pow_lt_self_of_lt_one₀ (a := 1 - 2 * e) (by linarith) (by linarith) hn
    linarith

theorem solution (n : ℕ) (epsilon : ℝ)
    (hn : 1 < n) (hepsilon : 0 < epsilon) (hepsilonHalf : epsilon < 1 / 2) :
    StrictlyDistills (parityProtocol n) (epsilonBox epsilon) :=
  eps_distills epsilon hepsilon hepsilonHalf n hn
