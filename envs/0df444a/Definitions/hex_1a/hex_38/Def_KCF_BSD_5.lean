-- Prove2me | Definitions.hex_1a.hex_38.Def_KCF_BSD_5
-- name    : KCF_BSD_5
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:03:33.561072+00:00
-- url     : https://prove2.me/theorems/1a384b69-27b2-49ca-be07-0321a0c471c7
-- title:
--   List bootstrap (Theorem 5.1), continuation part 5
-- statement:
--   Continuation part 5 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2), following `KCF_BSB_1`–`KCF_BSB_4`. This part contains budget estimates and the polynomials bounding the running time.
--
--   Together with the earlier parts, these files prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_9f.hex_dc.Def_KCF_BSD_4

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem rooms (E L cp S0 r k R0 bb n ℓ M' W bs : ℕ) (hnL : n ≤ L) (hℓn : ℓ ≤ n) (hM' : M' ≤ n)
    (hS0 : L + cp + r + R0 + bb + k + 1000 ≤ S0) (hbb : 1 ≤ bb) (hk : 1 ≤ k)
    (hW : E + (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0) ≤ W) :
    ∃ Z : ℕ, 4096 * Z ≤ 2 ^ W ∧ S0 ≤ Z ∧ r * n ≤ Z ∧ R0 * n ≤ Z ∧ k * k ^ M' ≤ Z ∧
      (n + 1) * bb ^ (ℓ + 1) ≤ Z ∧ 2 ^ E ≤ Z ∧ 2 ^ E + L + cp + 1 ≤ Z ∧
      (n + 1) * bb ^ (ℓ + 1) * ((2 ^ E + L + cp + 1) + k ^ M' * (2 ^ E + L + cp + 1) + (2 ^ E + L + cp + 1)) +
        k ^ M' * (2 ^ E + L + cp + 1) + 3 * (2 ^ E + L + cp + 1) ≤ Z := by
  set N := (n + 1) * bb ^ (ℓ + 1) with hN
  set A := k ^ M' with hA
  set U := 2 ^ E with hU
  set STEP := U + L + cp + 1 with hST
  have hU1 : 1 ≤ U := Nat.one_le_two_pow
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hS1 : 1000 ≤ S0 := by omega
  set P := (N + 2) * (A + 3) * S0 * S0 with hP
  have hNA : 1 ≤ (N + 2) * (A + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPS : (N + 2) * (A + 3) * S0 ≤ P := Nat.le_mul_of_pos_right _ (by omega)
  have hS0P : S0 * S0 ≤ P := by
    rw [hP, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS0S : S0 ≤ S0 * S0 := Nat.le_mul_of_pos_left _ (by omega)
  have hP1 : 1 ≤ P := by omega
  refine ⟨U * P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    have h1 : N + 2 ≤ 2 ^ (n + 3) * 2 ^ (bb * (ℓ + 1)) := by
      have hb1 : 1 ≤ bb ^ (ℓ + 1) := Nat.one_le_pow _ _ (by omega)
      have e1 : bb ^ (ℓ + 1) ≤ 2 ^ (bb * (ℓ + 1)) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      have e2 : n + 3 ≤ 2 ^ (n + 3) := (Nat.lt_two_pow_self).le
      have : (n + 3) * bb ^ (ℓ + 1) ≤ 2 ^ (n + 3) * 2 ^ (bb * (ℓ + 1)) := Nat.mul_le_mul e2 e1
      have : N + 2 ≤ (n + 3) * bb ^ (ℓ + 1) := by
        rw [hN]; have : (n + 3) * bb ^ (ℓ + 1) = (n + 1) * bb ^ (ℓ + 1) + 2 * bb ^ (ℓ + 1) := by ring
        omega
      omega
    have h2 : A + 3 ≤ 2 ^ 2 * 2 ^ (k * M') := by
      have : A ≤ 2 ^ (k * M') := by rw [hA, pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      omega
    have h3 : S0 ≤ 2 ^ S0 := (Nat.lt_two_pow_self).le
    have h4 : 4096 * P ≤ 2 ^ (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0) := by
      rw [hP]
      calc 4096 * ((N + 2) * (A + 3) * S0 * S0)
          ≤ 2 ^ 12 * ((2 ^ (n + 3) * 2 ^ (bb * (ℓ + 1))) * (2 ^ 2 * 2 ^ (k * M')) * 2 ^ S0 * 2 ^ S0) := by
            apply Nat.mul_le_mul (by norm_num)
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h3
        _ = 2 ^ (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0) := by
            rw [show 2 * S0 = S0 + S0 by ring]; simp only [pow_add]; ring
    calc 4096 * (U * P) = U * (4096 * P) := by ring
      _ ≤ 2 ^ E * 2 ^ (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0) := Nat.mul_le_mul_left _ h4
      _ = 2 ^ (E + (12 + (n + 3) + bb * (ℓ + 1) + 2 + k * M' + 2 * S0)) := (pow_add 2 E _).symm
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  · have : P ≤ U * P := Nat.le_mul_of_pos_left _ hU1
    omega
  · have : r * n ≤ S0 * S0 := Nat.mul_le_mul (by omega) (by omega)
    have : P ≤ U * P := Nat.le_mul_of_pos_left _ hU1
    omega
  · have : R0 * n ≤ S0 * S0 := Nat.mul_le_mul (by omega) (by omega)
    have : P ≤ U * P := Nat.le_mul_of_pos_left _ hU1
    omega
  · have : k * A ≤ (N + 2) * (A + 3) * S0 := by
      calc k * A ≤ S0 * ((N + 2) * (A + 3)) := Nat.mul_le_mul (by omega)
            (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
        _ = (N + 2) * (A + 3) * S0 := by ring
    have : P ≤ U * P := Nat.le_mul_of_pos_left _ hU1
    omega
  · have : N + 2 ≤ (N + 2) * (A + 3) := Nat.le_mul_of_pos_right _ (by omega)
    have : (N + 2) * (A + 3) ≤ (N + 2) * (A + 3) * S0 := Nat.le_mul_of_pos_right _ (by omega)
    have : P ≤ U * P := Nat.le_mul_of_pos_left _ hU1
    omega
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · have : U + S0 ≤ U * S0 + U * S0 := by
      have : U ≤ U * S0 := Nat.le_mul_of_pos_right _ (by omega)
      have : S0 ≤ U * S0 := Nat.le_mul_of_pos_left _ hU1
      omega
    have : U * S0 * 2 ≤ U * P := by
      rw [mul_assoc]; apply Nat.mul_le_mul_left
      have : S0 * 2 ≤ S0 * S0 := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  · have e : N * (STEP + A * STEP + STEP) + A * STEP + 3 * STEP = (N * (A + 2) + A + 3) * STEP := by ring
    rw [e]
    have h1 : N * (A + 2) + A + 3 ≤ (N + 2) * (A + 3) := by nlinarith
    have h2 : STEP ≤ U * S0 := by
      have : S0 - 1 ≤ U * (S0 - 1) := Nat.le_mul_of_pos_left _ hU1
      have e2 : U * S0 = U * (S0 - 1) + U := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    calc (N * (A + 2) + A + 3) * STEP ≤ ((N + 2) * (A + 3)) * (U * S0) := Nat.mul_le_mul h1 h2
      _ = U * ((N + 2) * (A + 3) * S0) := by ring
      _ ≤ U * P := Nat.mul_le_mul_left _ hPS

noncomputable def TTf (J : ListQInstance) : ℝ :=
  (2 : ℝ) ^ (J.I.n - J.supportedQ.card) + (2 : ℝ) ^ (J.I.n - J.supportedR.card)

theorem budgetT_le (I : ListInstance) (A : Finset ℕ) (R : ℕ → Prop) (pT : Polynomial ℕ) (rl : ℕ)
    (hQ : rl ≤ (JQ I A R).supportedQ.card) (hR : rl ≤ (JQ I A R).supportedR.card) :
    budget pT (encListQ (JQ I A R)) (TTf (JQ I A R)) ≤
      ⌈((pT.eval (2 * bitSize (encList I) + (bitSize (encList I) + 1) * (bitSize (encList I) + 2)) : ℕ) : ℝ) *
        (2 * 2 ^ (I.n - rl))⌉₊ := by
  unfold budget TTf
  apply Nat.ceil_mono
  have hn : (JQ I A R).I.n = I.n := rfl
  have h1 : (2 : ℝ) ^ ((JQ I A R).I.n - (JQ I A R).supportedQ.card) ≤ 2 ^ (I.n - rl) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ ((JQ I A R).I.n - (JQ I A R).supportedR.card) ≤ 2 ^ (I.n - rl) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hp : ((pT.eval (bitSize (encListQ (JQ I A R))) : ℕ) : ℝ) ≤
      ((pT.eval (2 * bitSize (encList I) + (bitSize (encList I) + 1) * (bitSize (encList I) + 2)) : ℕ) : ℝ) := by
    exact_mod_cast peval_mono pT (bitSize_JQ I A R)
  exact mul_le_mul hp (by linarith) (by positivity) (by positivity)

theorem budgetL_le (I : ListInstance) (Wl : List ℕ) (k idx : ℕ) (pL : Polynomial ℕ) (C1 : ℝ) (hC : 0 ≤ C1) :
    budget pL (yI I Wl k idx) (C1 ^ I.n) ≤ ⌈((pL.eval (2 * bitSize (encList I)) : ℕ) : ℝ) * C1 ^ I.n⌉₊ := by
  unfold budget
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast peval_mono pL (bitSize_yI I Wl k idx)

theorem ceil_le_add (x : ℝ) (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx).le

theorem G_bound (n ℓ bb A BS Bx Bt Bs n0 : ℕ) (PS PL PT CS C1 σ K0 e : ℝ)
    (hPS : 0 ≤ PS) (hPL : 0 ≤ PL) (hPT : 0 ≤ PT) (hCS : 0 ≤ CS) (hC1 : 1 ≤ C1) (hσ : 1 ≤ σ) (hbb : 1 ≤ bb)
    (hBS : (BS : ℝ) ≤ PS * CS ^ n + 1) (hBx : (Bx : ℝ) ≤ PL * C1 ^ n + 1)
    (hBt : (Bt : ℝ) ≤ PT * (2 * e) + 1) (he : 0 ≤ e)
    (e1 : (bb : ℝ) ^ (ℓ + 1) * CS ^ n ≤ K0 * σ ^ n)
    (e2 : (bb : ℝ) ^ (ℓ + 1) * (A : ℝ) * C1 ^ n ≤ K0 * σ ^ n)
    (e3 : (bb : ℝ) ^ (ℓ + 1) * e ≤ K0 * σ ^ n)
    (e4 : (bb : ℝ) ^ (ℓ + 1) ≤ K0 * σ ^ n)
    (hBs : (Bs : ℝ) + 1 ≤ (2 * PT + 2) * 2 ^ n0 * σ ^ n) :
    ((((n + 1) * bb ^ (ℓ + 1) + 1) * (BS + A * (Bx + 1) + Bt + 1) + Bs + 1 : ℕ) : ℝ) ≤
      σ ^ n * ((n + 2) * K0 * (PS + PL + 2 * PT + 5) + (2 * PT + 2) * 2 ^ n0) := by
  push_cast
  set Bb : ℝ := (bb : ℝ) ^ (ℓ + 1) with hBb
  have hBb1 : 1 ≤ Bb := one_le_pow₀ (by exact_mod_cast hbb)
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hC1n : 1 ≤ C1 ^ n := one_le_pow₀ hC1
  have hσn : 1 ≤ σ ^ n := one_le_pow₀ hσ
  have hK0 : 0 ≤ K0 * σ ^ n := le_trans (by positivity) e4
  have hN1 : ((n : ℝ) + 1) * Bb + 1 ≤ ((n : ℝ) + 2) * Bb := by nlinarith

  have hAB : Bb * A ≤ K0 * σ ^ n := le_trans (le_mul_of_one_le_right (by positivity) hC1n) e2
  have hY : Bb * ((BS : ℝ) + A * ((Bx : ℝ) + 1) + Bt + 1) ≤ K0 * σ ^ n * (PS + PL + 2 * PT + 5) := by
    have t1 : Bb * BS ≤ PS * (K0 * σ ^ n) + K0 * σ ^ n := by
      have : Bb * BS ≤ Bb * (PS * CS ^ n + 1) := mul_le_mul_of_nonneg_left hBS (by positivity)
      nlinarith
    have t2 : Bb * (A * ((Bx : ℝ) + 1)) ≤ PL * (K0 * σ ^ n) + 2 * (K0 * σ ^ n) := by
      have : Bb * (A * ((Bx : ℝ) + 1)) ≤ Bb * (A * (PL * C1 ^ n + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hA0) (by positivity)
      have : Bb * (A * (PL * C1 ^ n + 2)) = PL * (Bb * A * C1 ^ n) + 2 * (Bb * A) := by ring
      nlinarith
    have t3 : Bb * Bt ≤ 2 * PT * (K0 * σ ^ n) + K0 * σ ^ n := by
      have : Bb * Bt ≤ Bb * (PT * (2 * e) + 1) := mul_le_mul_of_nonneg_left hBt (by positivity)
      nlinarith
    nlinarith
  have hY0 : (0 : ℝ) ≤ (BS : ℝ) + A * ((Bx : ℝ) + 1) + Bt + 1 := by positivity
  calc (((n : ℝ) + 1) * Bb + 1) * ((BS : ℝ) + A * ((Bx : ℝ) + 1) + Bt + 1) + Bs + 1
      ≤ ((n : ℝ) + 2) * Bb * ((BS : ℝ) + A * ((Bx : ℝ) + 1) + Bt + 1) + ((2 * PT + 2) * 2 ^ n0 * σ ^ n) := by
        nlinarith
    _ = ((n : ℝ) + 2) * (Bb * ((BS : ℝ) + A * ((Bx : ℝ) + 1) + Bt + 1)) + ((2 * PT + 2) * 2 ^ n0 * σ ^ n) := by ring
    _ ≤ ((n : ℝ) + 2) * (K0 * σ ^ n * (PS + PL + 2 * PT + 5)) + ((2 * PT + 2) * 2 ^ n0 * σ ^ n) := by
        gcongr
    _ = σ ^ n * (((n : ℝ) + 2) * K0 * (PS + PL + 2 * PT + 5) + (2 * PT + 2) * 2 ^ n0) := by ring

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc
open Polynomial

noncomputable def MpolyB (C' d m0 : ℕ) : Polynomial ℕ := C C' * (X + 1) ^ d + C 4 * X + C m0
noncomputable def QpolyB : Polynomial ℕ := C 2 * X + (X + 1) * (X + C 2)
noncomputable def RpolyB (K0 n0 : ℕ) (pS pL pT : Polynomial ℕ) : Polynomial ℕ :=
  (X + C 2) * C K0 * (pS + pL.comp (C 2 * X) + C 2 * pT.comp QpolyB + C 5) +
    C (2 ^ n0) * (C 2 * pT.comp QpolyB + C 2)
noncomputable def pB (C' d m0 K0 n0 : ℕ) (pS pL pT : Polynomial ℕ) : Polynomial ℕ :=
  MpolyB C' d m0 ^ 19 * RpolyB K0 n0 pS pL pT
noncomputable def qB (C' d bb k c0 : ℕ) : Polynomial ℕ :=
  C C' * (X + 1) ^ d + (X + C 8) * C 36028797018963968 + X + C 12 + (X + C 3) + C bb * (X + C 1) + C 2 +
    C k * X + C 2 * (X + C c0)

theorem MpolyB_eval (C' d m0 b : ℕ) : (MpolyB C' d m0).eval b = C' * (b + 1) ^ d + 4 * b + m0 := by
  simp [MpolyB]

theorem RpolyB_eval (K0 n0 : ℕ) (pS pL pT : Polynomial ℕ) (b : ℕ) :
    (RpolyB K0 n0 pS pL pT).eval b = (b + 2) * K0 * (pS.eval b + pL.eval (2 * b) +
      2 * pT.eval (2 * b + (b + 1) * (b + 2)) + 5) + 2 ^ n0 * (2 * pT.eval (2 * b + (b + 1) * (b + 2)) + 2) := by
  simp [RpolyB, QpolyB, Polynomial.eval_comp]

theorem pB_eval (C' d m0 K0 n0 : ℕ) (pS pL pT : Polynomial ℕ) (b : ℕ) :
    (pB C' d m0 K0 n0 pS pL pT).eval b = ((MpolyB C' d m0).eval b) ^ 19 * (RpolyB K0 n0 pS pL pT).eval b := by
  simp [pB]

theorem qB_eval (C' d bb k c0 b : ℕ) : (qB C' d bb k c0).eval b =
    C' * (b + 1) ^ d + (b + 8) * 36028797018963968 + b + 12 + (b + 3) + bb * (b + 1) + 2 + k * b + 2 * (b + c0) := by
  simp [qB]

theorem E_ok (q : Polynomial ℕ) (Q1 Dg b x : ℕ) (hq : q.eval 1 ≤ Q1) (hD : q.natDegree ≤ Dg)
    (hx : x ≤ 2 * b + (b + 1) * (b + 2)) :
    q.eval x + 2 * b + 2 ≤ (Q1 * 4 ^ Dg + 2) * (b + 1) ^ (2 * Dg + 1) := by
  have h1 : q.eval x ≤ q.eval 1 * (x + 1) ^ q.natDegree := L31.eval_le_one_mul q x
  have hx1 : x + 1 ≤ 4 * (b + 1) ^ 2 := by nlinarith
  have h2 : (x + 1) ^ q.natDegree ≤ (4 * (b + 1) ^ 2) ^ Dg :=
    (Nat.pow_le_pow_left hx1 _).trans (Nat.pow_le_pow_right (by positivity) hD)
  have e : (4 * (b + 1) ^ 2) ^ Dg = 4 ^ Dg * (b + 1) ^ (2 * Dg) := by rw [mul_pow, ← pow_mul]
  have h3 : q.eval x ≤ Q1 * (4 ^ Dg * (b + 1) ^ (2 * Dg)) := h1.trans (Nat.mul_le_mul hq (e ▸ h2))
  have hb1 : 1 ≤ (b + 1) ^ (2 * Dg) := Nat.one_le_pow _ _ (by omega)
  have e2 : (Q1 * 4 ^ Dg + 2) * (b + 1) ^ (2 * Dg + 1) =
      Q1 * (4 ^ Dg * (b + 1) ^ (2 * Dg)) * (b + 1) + 2 * (b + 1) * (b + 1) ^ (2 * Dg) := by ring
  rw [e2]
  have h4 : Q1 * (4 ^ Dg * (b + 1) ^ (2 * Dg)) ≤ Q1 * (4 ^ Dg * (b + 1) ^ (2 * Dg)) * (b + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h5 : 2 * (b + 1) ≤ 2 * (b + 1) * (b + 1) ^ (2 * Dg) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem hMn_lem (m r D0 n R0 : ℕ) (β : ℝ) (hβ : 0 < β) (hmD : m * D0 ≤ n) (hD0 : 4 * (r + 1) / β ≤ (D0 : ℝ))
    (hR0 : 4 / β ≤ (R0 : ℝ)) (hR01 : 1 ≤ R0) :
    ((m * (r + 1) : ℕ) : ℝ) + (n : ℝ) / R0 ≤ β * n / 2 := by
  have hR0p : (0 : ℝ) < R0 := by exact_mod_cast hR01
  have h1 : ((m * (r + 1) : ℕ) : ℝ) * 4 ≤ β * n := by
    have hmD' : (m : ℝ) * D0 ≤ n := by exact_mod_cast hmD
    have hD0' : 4 * ((r : ℝ) + 1) ≤ β * D0 := by rw [div_le_iff₀ hβ] at hD0; linarith
    push_cast
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  have h2 : (n : ℝ) / R0 * 4 ≤ β * n := by
    have : 4 ≤ β * R0 := by rw [div_le_iff₀ hβ] at hR0; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hR0p]
    have hn0r : (0 : ℝ) ≤ n := by positivity
    nlinarith
  linarith

theorem hrl2_lem (r ℓ L1 m : ℕ) (q0 : ℝ) (hq0 : 0 < q0) (hL1 : (r : ℝ) / (2 * q0) ≤ (L1 : ℝ))
    (hℓL : ℓ * L1 ≤ m) : (r : ℝ) * ℓ ≤ 2 * q0 * m := by
  have h1 : (r : ℝ) ≤ 2 * q0 * L1 := by rw [div_le_iff₀ (by positivity)] at hL1; linarith
  have h2 : (ℓ : ℝ) * L1 ≤ m := by exact_mod_cast hℓL
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  nlinarith

theorem hAq_lem (q0 cS : ℝ) (ℓ n : ℕ) (hq00 : 0 ≤ q0) (hq01 : q0 ≤ 1 / 4) (hcS : 0 < cS) (hn : ⌈1 / cS⌉₊ ≤ n) :
    q0 ^ (ℓ + 1) ≤ 1 - expErr cS n := by
  have h1 : q0 ^ (ℓ + 1) ≤ q0 := pow_le_of_le_one hq00 (by linarith) (by omega)
  have h2 : expErr cS n ≤ 3 / 4 := by
    unfold expErr
    have hc1 : 1 ≤ cS * n := by
      have h3 : (1 / cS) ≤ (n : ℝ) := by
        have := Nat.le_ceil (1 / cS)
        have h4 : (⌈1 / cS⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_le_iff₀ hcS] at h3; linarith
    have h5 : Real.exp (-(cS * n)) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h6 : Real.exp (-1 : ℝ) < 3 / 4 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  linarith

theorem yes_lem (q0 : ℝ) (bb n ℓ : ℕ) (hqbb : 1 ≤ q0 * bb) (hq00 : 0 ≤ q0) :
    (n : ℝ) ≤ q0 ^ (ℓ + 1) * (((n + 1) * bb ^ (ℓ + 1) : ℕ) : ℝ) := by
  push_cast
  have h1 : (1 : ℝ) ≤ (q0 * bb) ^ (ℓ + 1) := one_le_pow₀ hqbb
  have e : q0 ^ (ℓ + 1) * (((n : ℝ) + 1) * (bb : ℝ) ^ (ℓ + 1)) = ((n : ℝ) + 1) * (q0 * bb) ^ (ℓ + 1) := by ring
  rw [e]
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem bs_lem (Bs n n0 : ℕ) (PT σ X : ℝ) (hPT : 0 ≤ PT) (hσ : 1 ≤ σ ^ n)
    (hB : n < n0 → (Bs : ℝ) ≤ X + 1) (hX : X ≤ PT * (2 * 2 ^ n)) (hB0 : ¬ n < n0 → Bs = 0) :
    (Bs : ℝ) + 1 ≤ (2 * PT + 2) * 2 ^ n0 * σ ^ n := by
  have h2n0 : (1 : ℝ) ≤ 2 ^ n0 := one_le_pow₀ (by norm_num)
  have hY : (0 : ℝ) ≤ (2 * PT + 2) * 2 ^ n0 := by positivity
  have hZ : (2 * PT + 2) * 2 ^ n0 ≤ (2 * PT + 2) * 2 ^ n0 * σ ^ n := le_mul_of_one_le_right hY hσ
  by_cases hlt : n < n0
  · have h2n : (2 : ℝ) ^ n ≤ 2 ^ n0 := pow_le_pow_right₀ (by norm_num) hlt.le
    have : PT * (2 * 2 ^ n) ≤ PT * (2 * 2 ^ n0) := mul_le_mul_of_nonneg_left (by linarith) hPT
    have := hB hlt
    nlinarith
  · rw [hB0 hlt]; push_cast; nlinarith

theorem budget_fin (M G R : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) (hG : (G : ℝ) ≤ σ * R) :
    M ^ 19 * G ≤ ⌈((M ^ 19 * R : ℕ) : ℝ) * σ⌉₊ := by
  have h : ((M ^ 19 * G : ℕ) : ℝ) ≤ ((M ^ 19 * R : ℕ) : ℝ) * σ := by
    push_cast
    have : (0 : ℝ) ≤ (M : ℝ) ^ 19 := by positivity
    calc (M : ℝ) ^ 19 * G ≤ (M : ℝ) ^ 19 * (σ * R) := mul_le_mul_of_nonneg_left hG this
      _ = _ := by ring
  exact_mod_cast h.trans (Nat.le_ceil _)

theorem Rv_le (n bs K0 n0 : ℕ) (PS PL PT : ℕ) (h : n ≤ bs) :
    ((n : ℝ) + 2) * ((K0 : ℕ) : ℝ) * ((PS : ℝ) + (PL : ℝ) + 2 * (PT : ℝ) + 5) + (2 * (PT : ℝ) + 2) * 2 ^ n0 ≤
      (((bs + 2) * K0 * (PS + PL + 2 * PT + 5) + 2 ^ n0 * (2 * PT + 2) : ℕ) : ℝ) := by
  push_cast
  have : (n : ℝ) ≤ bs := by exact_mod_cast h
  have h1 : ((n : ℝ) + 2) * K0 * ((PS : ℝ) + PL + 2 * PT + 5) ≤ ((bs : ℝ) + 2) * K0 * ((PS : ℝ) + PL + 2 * PT + 5) := by
    gcongr
  linarith

end KColoringFaster.ListBootstrap.BS
end


