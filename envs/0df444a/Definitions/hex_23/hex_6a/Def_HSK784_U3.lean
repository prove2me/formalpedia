-- Prove2me | Definitions.hex_23.hex_6a.Def_HSK784_U3
-- name    : HSK784_U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:28:53.343173+00:00
-- url     : https://prove2.me/theorems/236a7d5d-60fd-5ace-b0bf-6c7c5b6b223a
-- title:
--   d-Hitting Set element kernel: proof library unit U3
-- statement:
--   Library unit `HSK784_U3` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a7.hex_8b.Def_HSK784_U0
import Definitions.hex_76.hex_64.Def_HSK784_U2
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString

section
namespace HSK
namespace ZS
theorem pow_size_le (m : ℕ) : 2 ^ Nat.size m ≤ 2 * m + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 0 < Nat.size m := Nat.size_pos.mpr hm
    have h2 : 2 ^ (Nat.size m - 1) ≤ m := Nat.lt_size.mp (by omega)
    have h3 : 2 ^ Nat.size m = 2 * 2 ^ (Nat.size m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
theorem lam_pos (k : ℕ) : 1 ≤ lam k := Nat.size_pos.mpr (by omega)
theorem lam_le (k : ℕ) : lam k ≤ k + 2 := Nat.size_le.mpr Nat.lt_two_pow_self
theorem BL_le (k : ℕ) : BB k * lam k ≤ 3 * (k + 2) := by
  have h := pow_size_le (k / lam k)
  have h1 : BB k * lam k ≤ (2 * (k / lam k) + 1) * lam k := Nat.mul_le_mul_right _ h
  have h2 := Nat.div_mul_le_self k (lam k)
  have h3 : (2 * (k / lam k) + 1) * lam k = 2 * (k / lam k * lam k) + lam k := by ring
  have := lam_le k
  omega
theorem t_le (k : ℕ) : tt k ≤ 2 * lam k := by
  have : b1 k ≤ lam k := Nat.size_le_size ((Nat.div_le_self k (lam k)).trans (by omega))
  have := lam_pos k
  unfold tt; omega
theorem Q_le (k : ℕ) : QQ k ≤ 513 * lam k ^ 2 := by
  have h := pow_size_le (256 * lam k ^ 2)
  have : 1 ≤ lam k ^ 2 := Nat.one_le_pow _ _ (lam_pos k)
  unfold QQ qq; omega
theorem p_le (k : ℕ) : Nat.size k ≤ lam k := Nat.size_le_size (by omega)
theorem ell_le (d k n1 : ℕ) (hd : 1 ≤ d) (hn : n1 ≤ d * (d * k + 1) ^ d) :
    Nat.size n1 ≤ ((Nat.size d + 1) * (d + 1)) * lam k := by
  have hL := lam_pos k
  have h1 : d * (d * k + 1) ^ d ≤ (d * (k + 2)) ^ (d + 1) := by
    rw [pow_succ, mul_comm d]
    apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_left; rw [mul_add]; omega
    · exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : d * (k + 2) < 2 ^ (Nat.size d + lam k) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self d) (Nat.lt_size_self (k + 2))
  have h3 : (d * (k + 2)) ^ (d + 1) < (2 ^ (Nat.size d + lam k)) ^ (d + 1) :=
    Nat.pow_lt_pow_left h2 (by omega)
  rw [← pow_mul] at h3
  have h4 : Nat.size n1 ≤ (Nat.size d + lam k) * (d + 1) := Nat.size_le.mpr (by omega)
  have h5 : Nat.size d + lam k ≤ (Nat.size d + 1) * lam k := by
    have := Nat.le_mul_of_pos_right (Nat.size d) hL
    rw [add_mul]; omega
  calc Nat.size n1 ≤ (Nat.size d + lam k) * (d + 1) := h4
    _ ≤ (Nat.size d + 1) * lam k * (d + 1) := Nat.mul_le_mul_right _ h5
    _ = ((Nat.size d + 1) * (d + 1)) * lam k := by ring
@[irreducible] def K1 (d c : ℕ) : ℕ :=
  d + 6 + 1539 + 1539 * c + 3078 * (2 * c + 1) + 6 + (d + 1540) + 2 * (d + 1539)
@[irreducible] def K2 (d c : ℕ) : ℕ := 9 + (1 + 10 * (d + 1539)) + 3078 * (2 * c + 1)
theorem core (d k L B t Q ℓ p nX c M0 : ℕ) (hL : 1 ≤ L) (hBL : B * L ≤ 3 * (k + 2))
    (ht : t ≤ 2 * L) (hQ : Q ≤ 513 * L ^ 2) (hℓ : ℓ ≤ c * L) (hp : p ≤ L)
    (hnX : nX ≤ d * (k + 2)) (hM0 : M0 = nX + B * Q) :
    nX + B * t + B * Q + B * Q * ℓ + B * t * Q * (2 * ℓ + 1) + B * t + (M0 + 1) * p +
        M0 * (p + 1) ≤ K1 d c * ((k + 2) * L ^ 3) ∧
    B * (t - 1 + 1 + 1) + (p + M0 * (p * 7 + 1 + 1 + 1)) + B * (t * (Q * (ℓ * 2 + 1))) ≤
        K2 d c * ((k + 2) * L ^ 3) := by
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hV1 : 1 ≤ k + 2 := by omega
  have hW1 : k + 2 ≤ (k + 2) * L := Nat.le_mul_of_pos_right _ hL
  have hW2 : (k + 2) * L ≤ (k + 2) * L ^ 2 := Nat.mul_le_mul_left _ hL2
  have hW3 : (k + 2) * L ^ 2 ≤ (k + 2) * L ^ 3 := Nat.mul_le_mul_left _ hL3
  have hLW : L ≤ (k + 2) * L := Nat.le_mul_of_pos_left _ (by omega)
  have hBL2 : B * L * L ≤ 3 * (k + 2) * L := Nat.mul_le_mul_right _ hBL
  have hBL3 : B * L * L ^ 2 ≤ 3 * (k + 2) * L ^ 2 := Nat.mul_le_mul_right _ hBL
  have hBL4 : B * L * L ^ 3 ≤ 3 * (k + 2) * L ^ 3 := Nat.mul_le_mul_right _ hBL
  have e1 : nX ≤ d * ((k + 2) * L ^ 3) := by
    have : d * (k + 2) ≤ d * ((k + 2) * L ^ 3) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e2 : B * t ≤ 6 * ((k + 2) * L ^ 3) := by
    have : B * t ≤ B * (2 * L) := Nat.mul_le_mul_left _ ht
    linarith
  have e3 : B * Q ≤ 1539 * ((k + 2) * L ^ 3) := by
    have : B * Q ≤ B * (513 * L ^ 2) := Nat.mul_le_mul_left _ hQ
    linarith
  have e4 : B * Q * ℓ ≤ 1539 * c * ((k + 2) * L ^ 3) := by
    have : B * Q * ℓ ≤ B * (513 * L ^ 2) * (c * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) hℓ
    have h' : c * (B * L * L ^ 2) ≤ c * (3 * (k + 2) * L ^ 2) := Nat.mul_le_mul_left _ hBL3
    have h'' : c * ((k + 2) * L ^ 2) ≤ c * ((k + 2) * L ^ 3) := Nat.mul_le_mul_left _ hW3
    linarith
  have e5 : B * t * Q * (2 * ℓ + 1) ≤ 3078 * (2 * c + 1) * ((k + 2) * L ^ 3) := by
    have h2 : 2 * ℓ + 1 ≤ (2 * c + 1) * L := by linarith
    have : B * t * Q * (2 * ℓ + 1) ≤ B * (2 * L) * (513 * L ^ 2) * ((2 * c + 1) * L) := by
      gcongr
    have h' : (2 * c + 1) * (B * L * L ^ 3) ≤ (2 * c + 1) * (3 * (k + 2) * L ^ 3) :=
      Nat.mul_le_mul_left _ hBL4
    linarith
  have e6 : M0 ≤ (d + 1539) * ((k + 2) * L) := by
    have : B * Q ≤ B * (513 * L ^ 2) := Nat.mul_le_mul_left _ hQ
    have : d * (k + 2) ≤ d * ((k + 2) * L) := Nat.mul_le_mul_left _ hW1
    linarith
  have e7 : (M0 + 1) * p ≤ (d + 1540) * ((k + 2) * L ^ 3) := by
    have : (M0 + 1) * p ≤ ((d + 1539) * ((k + 2) * L) + 1) * L := Nat.mul_le_mul (by omega) hp
    have : (d + 1539) * ((k + 2) * L ^ 2) ≤ (d + 1539) * ((k + 2) * L ^ 3) :=
      Nat.mul_le_mul_left _ hW3
    linarith
  have e8 : M0 * (p + 1) ≤ 2 * (d + 1539) * ((k + 2) * L ^ 3) := by
    have : M0 * (p + 1) ≤ (d + 1539) * ((k + 2) * L) * (2 * L) := Nat.mul_le_mul e6 (by omega)
    have : (d + 1539) * ((k + 2) * L ^ 2) ≤ (d + 1539) * ((k + 2) * L ^ 3) :=
      Nat.mul_le_mul_left _ hW3
    linarith
  have e9 : B * (t - 1 + 1 + 1) ≤ 9 * ((k + 2) * L ^ 3) := by
    have : B * (t - 1 + 1 + 1) ≤ B * (3 * L) := Nat.mul_le_mul_left _ (by omega)
    linarith
  have e10 : p + M0 * (p * 7 + 1 + 1 + 1) ≤ (1 + 10 * (d + 1539)) * ((k + 2) * L ^ 3) := by
    have : M0 * (p * 7 + 1 + 1 + 1) ≤ (d + 1539) * ((k + 2) * L) * (10 * L) :=
      Nat.mul_le_mul e6 (by omega)
    have : (d + 1539) * ((k + 2) * L ^ 2) ≤ (d + 1539) * ((k + 2) * L ^ 3) :=
      Nat.mul_le_mul_left _ hW3
    linarith
  have e11 : B * (t * (Q * (ℓ * 2 + 1))) = B * t * Q * (2 * ℓ + 1) := by ring
  constructor
  · unfold K1; linarith
  · unfold K2; rw [e11]; linarith
theorem lam_logb (k : ℕ) :
    ((lam k : ℕ) : ℝ) ≤ 2 * Real.logb 2 ((k : ℝ) + 2) ∧ 1 ≤ Real.logb 2 ((k : ℝ) + 2) := by
  have hL := lam_pos k
  have h1 : 2 ^ (lam k - 1) ≤ k + 2 := Nat.lt_size.mp (by unfold lam at hL ⊢; omega)
  have h1' : ((2 : ℝ) ^ (lam k - 1)) ≤ (k : ℝ) + 2 := by exact_mod_cast h1
  have h2 : Real.logb 2 ((2 : ℝ) ^ (lam k - 1)) ≤ Real.logb 2 ((k : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h1'
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2
  have h3 : Real.logb 2 2 ≤ Real.logb 2 ((k : ℝ) + 2) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
  rw [Real.logb_self_eq_one (by norm_num)] at h3
  have h4 : ((lam k - 1 : ℕ) : ℝ) = (lam k : ℝ) - 1 := by
    rw [Nat.cast_sub hL]; simp
  rw [h4] at h2
  constructor <;> linarith
theorem real_fin (a K e m k L : ℕ) (C lg : ℝ) (hlg : 1 ≤ lg) (hL : (L : ℝ) ≤ 2 * lg)
    (ha : a ≤ K * (k + 2) ^ e * L ^ m) (hC : (K : ℝ) * 2 ^ m ≤ C) :
    (a : ℝ) ≤ C * ((k : ℝ) + 2) ^ e * lg ^ m := by
  have h1 : (a : ℝ) ≤ K * ((k : ℝ) + 2) ^ e * (L : ℝ) ^ m := by exact_mod_cast ha
  have hlg0 : 0 ≤ lg := by linarith
  calc (a : ℝ) ≤ K * ((k : ℝ) + 2) ^ e * (L : ℝ) ^ m := h1
    _ ≤ K * ((k : ℝ) + 2) ^ e * (2 * lg) ^ m := by gcongr
    _ = ((K : ℝ) * 2 ^ m) * ((k : ℝ) + 2) ^ e * lg ^ m := by rw [mul_pow]; ring
    _ ≤ C * ((k : ℝ) + 2) ^ e * lg ^ m := by gcongr
end ZS
open ZS in
theorem phi_size (d : ℕ) (hd : 3 ≤ d) : ∃ C : ℝ, 0 < C ∧
    ∀ (k n1 : ℕ) (S1 : List (List ℕ)) (X : List ℕ) (coins : List Bool),
      (∀ A ∈ S1, A.length ≤ d) → S1.length ≤ (d * k + 1) ^ d → n1 ≤ d * (d * k + 1) ^ d →
      X.length ≤ d * k → (∀ A ∈ S1, A = [] ∨ ∃ x ∈ A, x ∈ X) →
      (∀ cl ∈ phi ⟨X.length, Nat.size n1, k⟩ coins X S1, ∀ l ∈ cl,
          l.1 < (⟨X.length, Nat.size n1, k⟩ : Lay).N) ∧
      (∀ cl ∈ phi ⟨X.length, Nat.size n1, k⟩ coins X S1, cl.length ≤ d) ∧
      (((⟨X.length, Nat.size n1, k⟩ : Lay).N : ℕ) : ℝ) ≤
        C * ((k : ℝ) + 2) * Real.logb 2 ((k : ℝ) + 2) ^ 3 ∧
      (((⟨X.length, Nat.size n1, k⟩ : Lay).N + (phi ⟨X.length, Nat.size n1, k⟩ coins X S1).length
          : ℕ) : ℝ) ≤ C * ((k : ℝ) + 2) ^ d * Real.logb 2 ((k : ℝ) + 2) ^ (2 * d - 2) := by
  obtain ⟨c, hc⟩ : ∃ c, c = (Nat.size d + 1) * (d + 1) := ⟨_, rfl⟩
  obtain ⟨K3, hK3⟩ : ∃ K, K = K1 d c + K2 d c + d ^ d * (2 * (c + 1)) ^ (d - 1) := ⟨_, rfl⟩
  have hK1 : (0 : ℝ) ≤ (K1 d c : ℝ) * 2 ^ 3 := by positivity
  have hK3' : (0 : ℝ) ≤ (K3 : ℝ) * 2 ^ (2 * d - 2) := by positivity
  refine ⟨(K1 d c : ℝ) * 2 ^ 3 + (K3 : ℝ) * 2 ^ (2 * d - 2) + 1, by linarith, ?_⟩
  intro k n1 S1 X coins hlen hS hn hX hhit
  set y : Lay := ⟨X.length, Nat.size n1, k⟩ with hy
  have hall : ∀ cl ∈ phi y coins X S1, cl.length ≤ d ∧ ∀ l ∈ cl, l.1 < y.N := by
    intro cl hcl
    simp only [phi, List.mem_append, List.mem_flatMap] at hcl
    rcases hcl with ((h | h) | h) | ⟨A, hA, h⟩
    · have := chain_ok y cl h; exact ⟨by omega, this.2⟩
    · have := cnt_ok y cl h; exact ⟨by omega, this.2⟩
    · have := check_ok y cl h; exact ⟨by omega, this.2⟩
    · have := hit_ok y coins X A rfl cl h
      exact ⟨this.1.trans (hlen A hA), this.2⟩
  refine ⟨fun cl h => (hall cl h).2, fun cl h => (hall cl h).1, ?_⟩
  have hL := lam_pos k
  have hcore := core d k (lam k) y.B y.t y.Q y.ℓ y.p y.nX c y.M0 hL (BL_le k) (t_le k) (Q_le k)
    (hc ▸ ell_le d k n1 (by omega) hn) (p_le k) (hX.trans (Nat.mul_le_mul_left _ (by omega))) rfl
  rw [← N_eq] at hcore
  have hlenphi : (phi y coins X S1).length = y.chainCls.length + y.cntCls.length +
      y.checkCls.length + (S1.flatMap (hitCls y coins X)).length := by
    simp only [phi, List.length_append]
  have hhitc := hit_count_le y coins X d (by omega) S1 hlen hhit
  have hS' : S1.length ≤ d ^ d * (k + 2) ^ d := by
    rw [← mul_pow]
    exact hS.trans (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)
  have htl : y.t * (y.ℓ + 1) ≤ 2 * (c + 1) * lam k ^ 2 := by
    have h1 : y.t ≤ 2 * lam k := t_le k
    have h2 : y.ℓ ≤ c * lam k := hc ▸ ell_le d k n1 (by omega) hn
    calc y.t * (y.ℓ + 1) ≤ (2 * lam k) * (c * lam k + lam k) := Nat.mul_le_mul h1 (by omega)
      _ = 2 * (c + 1) * lam k ^ 2 := by ring
  have hpow : (y.t * (y.ℓ + 1)) ^ (d - 1) ≤ (2 * (c + 1)) ^ (d - 1) * lam k ^ (2 * d - 2) := by
    calc (y.t * (y.ℓ + 1)) ^ (d - 1) ≤ (2 * (c + 1) * lam k ^ 2) ^ (d - 1) :=
          Nat.pow_le_pow_left htl _
      _ = (2 * (c + 1)) ^ (d - 1) * lam k ^ (2 * d - 2) := by
          rw [mul_pow, ← pow_mul]; congr 2; omega
  have hhit2 : (S1.flatMap (hitCls y coins X)).length ≤
      d ^ d * (2 * (c + 1)) ^ (d - 1) * ((k + 2) ^ d * lam k ^ (2 * d - 2)) := by
    calc _ ≤ S1.length * (y.t * (y.ℓ + 1)) ^ (d - 1) := hhitc
      _ ≤ (d ^ d * (k + 2) ^ d) * ((2 * (c + 1)) ^ (d - 1) * lam k ^ (2 * d - 2)) :=
          Nat.mul_le_mul hS' hpow
      _ = _ := by ring
  have hW : (k + 2) * lam k ^ 3 ≤ (k + 2) ^ d * lam k ^ (2 * d - 2) :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.pow_le_pow_right hL (by omega))
  have hNat2 : y.N + (phi y coins X S1).length ≤ K3 * (k + 2) ^ d * lam k ^ (2 * d - 2) := by
    rw [hlenphi, chain_length, cnt_length, check_length]
    have h1 : K1 d c * ((k + 2) * lam k ^ 3) ≤ K1 d c * ((k + 2) ^ d * lam k ^ (2 * d - 2)) :=
      Nat.mul_le_mul_left _ hW
    have h2 : K2 d c * ((k + 2) * lam k ^ 3) ≤ K2 d c * ((k + 2) ^ d * lam k ^ (2 * d - 2)) :=
      Nat.mul_le_mul_left _ hW
    have e : K3 * (k + 2) ^ d * lam k ^ (2 * d - 2) =
        K1 d c * ((k + 2) ^ d * lam k ^ (2 * d - 2)) + K2 d c * ((k + 2) ^ d * lam k ^ (2 * d - 2))
        + d ^ d * (2 * (c + 1)) ^ (d - 1) * ((k + 2) ^ d * lam k ^ (2 * d - 2)) := by
      rw [hK3]; ring
    rw [e]
    omega
  have hNat1 : y.N ≤ K1 d c * (k + 2) ^ 1 * lam k ^ 3 := by
    rw [pow_one, mul_assoc]; exact hcore.1
  obtain ⟨hLl, hlg⟩ := lam_logb k
  have hC1 : (K1 d c : ℝ) * 2 ^ 3 ≤ (K1 d c : ℝ) * 2 ^ 3 + (K3 : ℝ) * 2 ^ (2 * d - 2) + 1 := by
    linarith
  have hC2 : (K3 : ℝ) * 2 ^ (2 * d - 2) ≤
      (K1 d c : ℝ) * 2 ^ 3 + (K3 : ℝ) * 2 ^ (2 * d - 2) + 1 := by
    linarith
  refine ⟨?_, ?_⟩
  · have := real_fin y.N (K1 d c) 1 3 k (lam k) _ _ hlg hLl hNat1 hC1
    simpa only [pow_one] using this
  · exact real_fin _ K3 d (2 * d - 2) k (lam k) _ _ hlg hLl hNat2 hC2
end HSK

end

section
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
namespace HSK.PTA
abbrev eL : List ℕ ↪ List Bool := encList encNat
abbrev eS : List (List ℕ) ↪ List Bool := encList (encList encNat)
theorem lenL {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encList_cons, length_frame, ih]
theorem lenL_append {α : Type} (enc : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList enc (l₁ ++ l₂)).length = (encList enc l₁).length + (encList enc l₂).length := by
  simp [lenL]
theorem lenL_cons {α : Type} (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc (a :: l)).length = 2 * (enc a).length + 1 + (encList enc l).length := by
  simp [encList_cons, length_frame]
theorem lenL_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    2 * (enc a).length + 1 ≤ (encList enc l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [lenL_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega
theorem lenL_filter_add {α : Type} (enc : α ↪ List Bool) (p : α → Bool) {l : List α} {a : α}
    (h : a ∈ l) (hp : p a = false) :
    (encList enc (l.filter p)).length + (2 * (enc a).length + 1) ≤ (encList enc l).length := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [lenL_cons]
    by_cases hab : a = b
    · subst hab
      rw [List.filter_cons_of_neg (by simp [hp])]
      have := length_encList_sublist enc (List.filter_sublist (p := p) (l := l))
      omega
    · have hl : a ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hab
        · exact h
      have := ih hl
      by_cases hpb : p b = true
      · rw [List.filter_cons_of_pos hpb, lenL_cons]; omega
      · rw [List.filter_cons_of_neg hpb]; omega
theorem lenNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]
theorem size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self n
  rw [Nat.pow_succ]
  omega
theorem lenNat_succ (n : ℕ) : (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
  rw [lenNat, lenNat]; exact size_succ_le n
theorem sub_poly : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => sub p.1 p.2)
    (encPair eL eL) encBool := by
  unfold sub
  fun_prop
@[fun_prop]
theorem sub_poly' {γ : Type} {encIn : γ ↪ List Bool} {c b : γ → List ℕ}
    (hc : ComputableTidilyInPolyTime c encIn eL) (hb : ComputableTidilyInPolyTime b encIn eL) :
    ComputableTidilyInPolyTime (fun x => sub (c x) (b x)) encIn encBool :=
  sub_poly.comp' (hc.prod hb)
theorem petal_poly : ComputableTidilyInPolyTime (fun p : List ℕ × List ℕ => petal p.1 p.2)
    (encPair eL eL) eL := by
  unfold petal
  fun_prop
@[fun_prop]
theorem petal_poly' {γ : Type} {encIn : γ ↪ List Bool} {c b : γ → List ℕ}
    (hc : ComputableTidilyInPolyTime c encIn eL) (hb : ComputableTidilyInPolyTime b encIn eL) :
    ComputableTidilyInPolyTime (fun x => petal (c x) (b x)) encIn eL :=
  petal_poly.comp' (hc.prod hb)
abbrev eSt : List ℕ × ℕ ↪ List Bool := encPair eL encNat
theorem packStep_poly : ComputableTidilyInPolyTime
    (fun p : (List ℕ × (List ℕ × ℕ)) × List ℕ => packStep p.1.1 p.1.2 p.2)
    (encPair (encPair eL eSt) eL) eSt := by
  unfold packStep
  fun_prop
theorem packStep_len (C : List ℕ) (st : List ℕ × ℕ) (B : List ℕ) :
    (eSt (packStep C st B)).length ≤ (eSt st).length + (2 * (eL B).length + 1) := by
  unfold packStep
  split_ifs
  · simp only [eSt, length_encPair, lenL_append]
    have h1 := lenNat_succ st.2
    have h2 : (eL (petal C B)).length ≤ (eL B).length :=
      length_encList_sublist _ (List.filter_sublist)
    dsimp only [eL, eS, eSt] at *
    omega
  · omega
theorem packCount_poly : ComputableTidilyInPolyTime (fun p : List ℕ × List (List ℕ) =>
    packCount p.1 p.2) (encPair eL eS) encNat := by
  unfold packCount
  have h := foldlWith_of_bounded_growth (encIn := encPair eL eS) (encP := eL) (encB := eSt)
    (encA := eL) (encL := eS) (par := fun p : List ℕ × List (List ℕ) => p.1)
    (list := fun p => p.2) (init := fun _ => (([] : List ℕ), 0)) (step := packStep)
    (fst _ _) (snd _ _) (const _) packStep_poly
    (growth := fun p => (encPair eL eS p).length + 1)
    (PolyBounded.of_forall_le 1 1 (fun p => by simp))
    (fun x state value hv => by
      have h1 := packStep_len x.1 state value
      have h2 := lenL_mem eL hv
      have h3 := length_le_encPair_right eL eS x
      dsimp only [eL, eS, eSt] at *
      omega)
  exact (snd eL encNat).comp' h
@[fun_prop]
theorem packCount_poly' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → List ℕ}
    {s : γ → List (List ℕ)}
    (hc : ComputableTidilyInPolyTime c encIn eL) (hs : ComputableTidilyInPolyTime s encIn eS) :
    ComputableTidilyInPolyTime (fun x => packCount (c x) (s x)) encIn encNat :=
  packCount_poly.comp' (hc.prod hs)
end HSK.PTA

end

section
open HSElemKernel Turing.MultiTapeTM
namespace HSK.PTB
open ComputableTidilyInPolyTime
abbrev PT {α β : Type} (f : α → β) (e₁ : α ↪ List Bool) (e₂ : β ↪ List Bool) : Prop :=
  ComputableTidilyInPolyTime f e₁ e₂
abbrev Inp := List Bool × ℕ × List (List ℕ) × ℕ × List ℕ
def sR (q : Inp) : ℕ := q.2.2.1.flatten.length
def n1R (q : Inp) : ℕ := min (sR q) q.2.2.2.1
def kR (q : Inp) : ℕ := min (n1R q) q.2.1
def yR (q : Inp) : Lay := ⟨q.2.2.2.2.length, Nat.size (n1R q), kR q⟩
theorem phiR_eq (d : ℕ) (q : Inp) :
    phiR d q = ((yR q).N, phi (yR q) q.1 q.2.2.2.2 (q.2.2.1.map (List.take d))) := by
  have h1 : (q.2.2.1.map List.length).sum = sR q := by
    simp [sR, List.length_flatten]
  simp only [phiR, yR, n1R, kR, h1, min_comm]
variable {γ : Type} {enc : γ ↪ List Bool}
theorem toBin {f : γ → ℕ} (h : PT f enc encUnary) : PT f enc encNat :=
  unary_to_binary.comp h
theorem sizeU {f : γ → ℕ} (h : PT f enc encNat) : PT (fun x => Nat.size (f x)) enc encUnary :=
  (ComputableInPolyTime.binary_size).tidy.comp h
theorem minU {f g : γ → ℕ} (hf : PT f enc encUnary) (hg : PT g enc encNat) :
    PT (fun x => min (f x) (g x)) enc encUnary :=
  (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.of_tidy hf)
    (ComputableInPolyTime.of_tidy hg)).tidy
theorem addU {f g : γ → ℕ} (hf : PT f enc encUnary) (hg : PT g enc encUnary) :
    PT (fun x => f x + g x) enc encUnary := unary_add.comp (hf.prod hg)
theorem mulU {f g : γ → ℕ} (hf : PT f enc encUnary) (hg : PT g enc encUnary) :
    PT (fun x => f x * g x) enc encUnary := unary_mul.comp (hf.prod hg)
theorem subU {f g : γ → ℕ} (hf : PT f enc encUnary) (hg : PT g enc encUnary) :
    PT (fun x => f x - g x) enc encUnary := unary_sub.comp (hf.prod hg)
theorem divU {f g : γ → ℕ} (hf : PT f enc encUnary) (hg : PT g enc encUnary) :
    PT (fun x => f x / g x) enc encUnary := unary_div.comp (hf.prod hg)
theorem addB {f g : γ → ℕ} (hf : PT f enc encNat) (hg : PT g enc encNat) :
    PT (fun x => f x + g x) enc encNat := binary_add.comp (hf.prod hg)
theorem mulB {f g : γ → ℕ} (hf : PT f enc encNat) (hg : PT g enc encNat) :
    PT (fun x => f x * g x) enc encNat := binary_mul.comp (hf.prod hg)
theorem subB {f g : γ → ℕ} (hf : PT f enc encNat) (hg : PT g enc encNat) :
    PT (fun x => f x - g x) enc encNat := binary_sub.comp (hf.prod hg)
theorem constU (n : ℕ) : PT (fun _ : γ => n) enc encUnary := const n
theorem constB (n : ℕ) : PT (fun _ : γ => n) enc encNat := const n
theorem twoPowB {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => 2 ^ f x) enc encNat :=
  binary_two_pow.comp h
theorem two_pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have := Nat.size_pos.mpr h
    have h2 : 2 ^ (Nat.size n - 1) ≤ n := by
      have := Nat.lt_size.mp (show Nat.size n - 1 < Nat.size n by omega)
      exact this
    calc 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
          rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * n + 1 := by omega
theorem twoPowSizeU {f : γ → ℕ} (h : PT f enc encUnary) :
    PT (fun x => 2 ^ Nat.size (f x)) enc encUnary :=
  binary_to_unary_bounded (twoPowB (sizeU (toBin h)))
    (addU (mulU (constU 2) h) (constU 1)) (fun x => two_pow_size_le _)
theorem hq1 : PT (fun q : Inp => q.1) encPhiIn encBits := fst _ _
theorem hq2 : PT (fun q : Inp => q.2.1) encPhiIn encNat := (snd _ _).fst'
theorem hq3 : PT (fun q : Inp => q.2.2.1) encPhiIn (encList (encList encNat)) :=
  (snd _ _).snd'.fst'
theorem hq4 : PT (fun q : Inp => q.2.2.2.1) encPhiIn encNat := (snd _ _).snd'.snd'.fst'
theorem hq5 : PT (fun q : Inp => q.2.2.2.2) encPhiIn (encList encNat) := (snd _ _).snd'.snd'.snd'
theorem h_sR : PT sR encPhiIn encUnary :=
  (length encNat (encL := encList encNat)).comp ((flatten encNat).comp hq3)
theorem h_n1R : PT n1R encPhiIn encUnary := minU h_sR hq4
theorem h_kR : PT kR encPhiIn encUnary := minU h_n1R hq2
theorem h_nX : PT (fun q => (yR q).nX) encPhiIn encUnary :=
  (length encNat (encL := encList encNat)).comp hq5
theorem h_ell : PT (fun q => (yR q).ℓ) encPhiIn encUnary := sizeU (toBin h_n1R)
theorem h_k : PT (fun q => (yR q).k) encPhiIn encUnary := h_kR
theorem lamU {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => lam (f x)) enc encUnary :=
  sizeU (toBin (addU h (constU 2)))
theorem b1U {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => b1 (f x)) enc encUnary :=
  sizeU (toBin (divU h (lamU h)))
theorem BBU {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => BB (f x)) enc encUnary :=
  twoPowSizeU (divU h (lamU h))
theorem ttU {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => tt (f x)) enc encUnary :=
  addU (b1U h) (constU 1)
theorem qqU {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => qq (f x)) enc encUnary :=
  sizeU (toBin (mulU (constU 256) (mulU (lamU h) (lamU h)) |> fun h' => by
    simpa [pow_two] using h'))
theorem QQU {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => QQ (f x)) enc encUnary := by
  have := twoPowSizeU (mulU (constU 256) (mulU (lamU h) (lamU h)))
  simpa [QQ, qq, pow_two] using this
theorem wdU {f : γ → ℕ} (h : PT f enc encUnary) : PT (fun x => wd (f x)) enc encUnary :=
  addU (b1U h) (mulU (ttU h) (qqU h))
theorem h_B : PT (fun q => (yR q).B) encPhiIn encUnary := BBU h_kR
theorem h_t : PT (fun q => (yR q).t) encPhiIn encUnary := ttU h_kR
theorem h_Q : PT (fun q => (yR q).Q) encPhiIn encUnary := QQU h_kR
theorem h_p : PT (fun q => (yR q).p) encPhiIn encUnary := sizeU (toBin h_kR)
theorem h_M0 : PT (fun q => (yR q).M0) encPhiIn encUnary := addU h_nX (mulU h_B h_Q)
structure LayPT (Y : γ → Lay) (enc : γ ↪ List Bool) : Prop where
  nX : PT (fun x => (Y x).nX) enc encUnary
  ell : PT (fun x => (Y x).ℓ) enc encUnary
  k : PT (fun x => (Y x).k) enc encUnary
namespace LayPT
variable {Y : γ → Lay} (h : LayPT Y enc)
include h
theorem comp {δ : Type} {encD : δ ↪ List Bool} {g : δ → γ} (hg : PT g encD enc) :
    LayPT (fun x => Y (g x)) encD := ⟨h.nX.comp hg, h.ell.comp hg, h.k.comp hg⟩
theorem B : PT (fun x => (Y x).B) enc encUnary := BBU h.k
theorem t : PT (fun x => (Y x).t) enc encUnary := ttU h.k
theorem Q : PT (fun x => (Y x).Q) enc encUnary := QQU h.k
theorem p : PT (fun x => (Y x).p) enc encUnary := sizeU (toBin h.k)
theorem M0 : PT (fun x => (Y x).M0) enc encUnary := addU h.nX (mulU h.B h.Q)
theorem base2 : PT (fun x => (Y x).base2) enc encUnary := addU h.nX (mulU h.B h.t)
theorem base3 : PT (fun x => (Y x).base3) enc encUnary := addU h.base2 (mulU h.B h.Q)
theorem base4 : PT (fun x => (Y x).base4) enc encUnary :=
  addU h.base3 (mulU (mulU h.B h.Q) h.ell)
theorem base5 : PT (fun x => (Y x).base5) enc encUnary :=
  addU h.base4 (mulU (mulU (mulU h.B h.t) h.Q) (addU (mulU (constU 2) h.ell) (constU 1)))
theorem base6 : PT (fun x => (Y x).base6) enc encUnary := addU h.base5 (mulU h.B h.t)
theorem base7 : PT (fun x => (Y x).base7) enc encUnary :=
  addU h.base6 (mulU (addU h.M0 (constU 1)) h.p)
theorem N : PT (fun x => (Y x).N) enc encUnary :=
  addU h.base7 (mulU h.M0 (addU h.p (constU 1)))
variable {c r j β : γ → ℕ}
theorem vW (hc : PT c enc encUnary) (hr : PT r enc encUnary) :
    PT (fun x => (Y x).vW (c x) (r x)) enc encUnary := addU (addU h.nX (mulU hc h.t)) hr
theorem vA (hc : PT c enc encUnary) (hj : PT j enc encUnary) :
    PT (fun x => (Y x).vA (c x) (j x)) enc encUnary := addU (addU h.base2 (mulU hc h.Q)) hj
theorem vZ (hc : PT c enc encUnary) (hj : PT j enc encUnary) (hb : PT β enc encUnary) :
    PT (fun x => (Y x).vZ (c x) (j x) (β x)) enc encUnary :=
  addU (addU h.base3 (mulU (addU (mulU hc h.Q) hj) h.ell)) hb
theorem vP (hc : PT c enc encUnary) (hr : PT r enc encUnary) (hj : PT j enc encUnary)
    (hb : PT β enc encUnary) :
    PT (fun x => (Y x).vP (c x) (r x) (j x) (β x)) enc encUnary :=
  addU (addU h.base4 (mulU (addU (mulU (addU (mulU hc h.t) hr) h.Q) hj)
    (addU (mulU (constU 2) h.ell) (constU 1)))) hb
theorem vY (hc : PT c enc encUnary) (hr : PT r enc encUnary) :
    PT (fun x => (Y x).vY (c x) (r x)) enc encUnary := addU (addU h.base5 (mulU hc h.t)) hr
theorem vCB (hi : PT c enc encUnary) (hb : PT β enc encUnary) :
    PT (fun x => (Y x).vCB (c x) (β x)) enc encUnary := addU (addU h.base6 (mulU hi h.p)) hb
theorem vCC (hi : PT c enc encUnary) (hb : PT β enc encUnary) :
    PT (fun x => (Y x).vCC (c x) (β x)) enc encUnary :=
  addU (addU h.base7 (mulU hi (addU h.p (constU 1)))) hb
end LayPT
theorem layPT_yR : LayPT yR encPhiIn := ⟨h_nX, h_ell, h_kR⟩
end HSK.PTB

end


