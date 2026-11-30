-- Prove2me | Definitions.hex_16.hex_1a.Def_TFIMPhaseDiagram_Classical_M11L_MI
-- name    : TFIMPhaseDiagram_Classical_M11L_MI
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:20:43.01662+00:00
-- url     : https://prove2.me/theorems/161a1ad2-d58c-51bf-9603-7f0f3c32df0a
-- title:
--   Theorem 11 program verification, module MI
-- statement:
--   Library module `MI` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_56.hex_7c.Def_TFIMPhaseDiagram_Classical_M11L_MF
import Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.MI
open MatMulTimeLP TFIMPhaseDiagram.Classical

lemma getD_flatMap_const {α β : Type} (f : α → List β) (b : ℕ) (hf : ∀ x, (f x).length = b) (d : β) :
    ∀ (L : List α) (i j : ℕ) (hi : i < L.length), j < b →
      (L.flatMap f).getD (i * b + j) d = (f L[i]).getD j d := by
  intro L
  induction L with
  | nil => intro i j hi; simp at hi
  | cons x L ih =>
    intro i j hi hj
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hf]; exact hj)]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith), hf,
        show (i + 1) * b + j - b = i * b + j by rw [Nat.succ_mul]; omega]
      simp only [List.getElem_cons_succ]
      exact ih i j (by simp at hi; omega) hj

lemma flatMap_len_const {α β : Type} (f : α → List β) (b : ℕ) (hf : ∀ x, (f x).length = b) :
    ∀ (L : List α), (L.flatMap f).length = L.length * b := by
  intro L
  induction L with
  | nil => simp
  | cons x L ih => rw [List.flatMap_cons, List.length_append, ih, hf]; simp; ring

lemma vecToList_len {m : ℕ} (v : Fin m → ℝ) : (vecToList v).length = m := by simp [vecToList]

lemma vecToList_getD {m : ℕ} (v : Fin m → ℝ) (i : ℕ) (hi : i < m) : (vecToList v).getD i 0 = v ⟨i, hi⟩ := by
  simp [vecToList, List.getD_eq_getElem?_getD, hi]

lemma matToList_len {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : (matToList J).length = n * n := by
  unfold matToList
  exact (flatMap_len_const (fun i : Fin n => vecToList (J i)) n (fun i => vecToList_len _) _).trans (by simp)

lemma matToList_getD {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (matToList J).getD (i * n + j) 0 = J ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold matToList
  have := getD_flatMap_const (fun i : Fin n => vecToList (J i)) n (fun i => vecToList_len _) 0 (List.finRange n) i j
    (by simpa using hi) hj
  refine this.trans ?_
  rw [vecToList_getD _ j hj]
  simp

def qtag {n : ℕ} : Query n → ℝ
  | .partition => 0
  | .xSubset _ => 1
  | .pauli _ => 2

def qval {n : ℕ} : Query n → ℕ → ℝ
  | .partition => fun _ => 0
  | .xSubset S => fun i => if h : i < n then (if (⟨i, h⟩ : Fin n) ∈ S then 1 else 0) else 0
  | .pauli P => fun i => if h : i < n then pauliCode (P ⟨i, h⟩) else 0

def qlen {n : ℕ} : Query n → ℕ
  | .partition => 0
  | _ => n

lemma queryCode_len {n : ℕ} (q : Query n) : (queryCode q).length = 1 + qlen q := by
  cases q <;> simp [queryCode, qlen] <;> omega

lemma queryCode_getD0 {n : ℕ} (q : Query n) : (queryCode q).getD 0 0 = qtag q := by
  cases q <;> simp [queryCode, qtag]

lemma queryCode_getD {n : ℕ} (q : Query n) (i : ℕ) (hi : i < n) : (queryCode q).getD (1 + i) 0 = qval q i := by
  cases q with
  | partition => simp [queryCode, qval, List.getD_eq_getElem?_getD]
  | xSubset S => simp [queryCode, qval, hi, List.getD_eq_getElem?_getD, add_comm 1 i]
  | pauli P => simp [queryCode, qval, hi, List.getD_eq_getElem?_getD, add_comm 1 i]

section Inp
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (ε δ : ℝ) (q : Query n)

def inp (a : ℕ) : ℝ := (encodeInput J h η ε δ q).getD a 0

def QB0 (n : ℕ) : ℕ := 3 + n * n + 2 * n

lemma enc_eq : encodeInput J h η ε δ q =
    ([(n : ℝ), ε, δ] ++ matToList J) ++ ((vecToList h ++ vecToList η) ++ queryCode q) := by
  simp only [encodeInput, List.append_assoc]

lemma enc_len : (encodeInput J h η ε δ q).length = QB0 n + 1 + qlen q := by
  rw [enc_eq]; simp only [List.length_append, matToList_len, vecToList_len, queryCode_len, QB0]
  simp; ring

lemma len_A : ([(n : ℝ), ε, δ] ++ matToList J).length = 3 + n * n := by
  simp [matToList_len]; ring

lemma inp_n : inp J h η ε δ q 0 = n := by simp [inp, encodeInput]
lemma inp_eps : inp J h η ε δ q 1 = ε := by simp [inp, encodeInput]
lemma inp_del : inp J h η ε δ q 2 = δ := by simp [inp, encodeInput]

lemma inp_J (i j : ℕ) (hi : i < n) (hj : j < n) : inp J h η ε δ q (3 + i * n + j) = J ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold inp
  rw [enc_eq, List.getD_append _ _ _ _ (by rw [len_A]; nlinarith),
    List.getD_append_right _ _ _ _ (by simp; omega), show 3 + i * n + j - [(n:ℝ), ε, δ].length = i * n + j by simp; omega,
    matToList_getD J i j hi hj]

lemma inp_h (i : ℕ) (hi : i < n) : inp J h η ε δ q (3 + n * n + i) = h ⟨i, hi⟩ := by
  unfold inp
  rw [enc_eq, List.getD_append_right _ _ _ _ (by rw [len_A]; omega), len_A, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by simp [vecToList_len]; omega), List.getD_append _ _ _ _ (by simp [vecToList_len]; omega),
    vecToList_getD _ i hi]

lemma inp_eta (i : ℕ) (hi : i < n) : inp J h η ε δ q (3 + n * n + n + i) = η ⟨i, hi⟩ := by
  unfold inp
  rw [enc_eq, List.getD_append_right _ _ _ _ (by rw [len_A]; omega), len_A,
    show 3 + n * n + n + i - (3 + n * n) = n + i by omega,
    List.getD_append _ _ _ _ (by simp [vecToList_len]; omega),
    List.getD_append_right _ _ _ _ (by simp [vecToList_len]), vecToList_len, Nat.add_sub_cancel_left,
    vecToList_getD _ i hi]

lemma inp_tag : inp J h η ε δ q (QB0 n) = qtag q := by
  unfold inp QB0
  rw [enc_eq, List.getD_append_right _ _ _ _ (by rw [len_A]; omega), len_A,
    show 3 + n * n + 2 * n - (3 + n * n) = n + n by omega,
    List.getD_append_right _ _ _ _ (by simp [vecToList_len]), List.length_append, vecToList_len, vecToList_len,
    Nat.sub_self]
  exact queryCode_getD0 q

lemma inp_q (i : ℕ) (hi : i < n) : inp J h η ε δ q (QB0 n + 1 + i) = qval q i := by
  unfold inp QB0
  rw [enc_eq, List.getD_append_right _ _ _ _ (by rw [len_A]; omega), len_A,
    show 3 + n * n + 2 * n + 1 + i - (3 + n * n) = (n + n) + (1 + i) by omega,
    List.getD_append_right _ _ _ _ (by simp [vecToList_len]), List.length_append, vecToList_len, vecToList_len,
    Nat.add_sub_cancel_left, queryCode_getD q i hi]

lemma inp_beyond (a : ℕ) (ha : QB0 n + 1 + qlen q ≤ a) : inp J h η ε δ q a = 0 := by
  unfold inp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [enc_len]; exact ha)]
  rfl

lemma inp_q' (i : ℕ) (hi : i < n) : inp J h η ε δ q (QB0 n + 1 + i) = qval q i := inp_q J h η ε δ q i hi

end Inp

end TFIMPhaseDiagram.Classical.MI


