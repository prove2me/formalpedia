-- Prove2me | Definitions.hex_e6.hex_e2.Def_CommutativeRankNC_Approximation_ConstA
-- name    : CommutativeRankNC_Approximation_ConstA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:14:41.449191+00:00
-- url     : https://prove2.me/theorems/e6e24f0b-23b3-54a9-aea4-b1ea2fe6d978
-- title:
--   Index expressions: shifting, iteration and GF(2)[X] number models
-- statement:
--   Auxiliary facts for index expressions (variable shifting under bounded iteration, evaluation of iterations, value bounds) and number-level models of $\mathbb F_2[X]$ arithmetic: bitwise xor, carry-less multiplication and polynomial reduction modulo a monic polynomial, linked to `Polynomial (ZMod 2)`.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_37.hex_23.Def_CommutativeRankNC_Approximation_UC
import Mathlib
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace CE
def lift (c : ℕ) : E → E
  | .N => .N
  | .v i => if i < c then .v i else .v (i + 2)
  | .c k => .c k
  | .add a b => .add (lift c a) (lift c b)
  | .sub a b => .sub (lift c a) (lift c b)
  | .mul a b => .mul (lift c a) (lift c b)
  | .div a b => .div (lift c a) (lift c b)
  | .mod a b => .mod (lift c a) (lift c b)
  | .pow2 a => .pow2 (lift c a)
  | .lt a b x y => .lt (lift c a) (lift c b) (lift c x) (lift c y)
  | .iter n f x => .iter (lift c n) (lift (c + 2) f) (lift c x)
abbrev sh (e : E) : E := lift 0 e
def Agree (c : ℕ) (σ τ : List ℕ) : Prop :=
  (∀ i < c, τ.getD i 0 = σ.getD i 0) ∧ (∀ i, c ≤ i → τ.getD (i + 2) 0 = σ.getD i 0)
theorem Agree.cons {c : ℕ} {σ τ : List ℕ} (h : Agree c σ τ) (a j : ℕ) :
    Agree (c + 2) (a :: j :: σ) (a :: j :: τ) := by
  constructor
  · intro i hi
    rcases i with _ | _ | i
    · rfl
    · rfl
    · simp only [List.getD_cons_succ]; exact h.1 i (by omega)
  · intro i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    simp only [List.getD_cons_succ]
    exact h.2 i (by omega)
theorem iterate_congr {f g : ℕ × ℕ → ℕ × ℕ} (h : ∀ p, f p = g p) (n : ℕ) (x : ℕ × ℕ) :
    f^[n] x = g^[n] x := by
  rw [show f = g from funext h]
theorem eval_lift (N : ℕ) : ∀ (e : E) (c : ℕ) (σ τ : List ℕ), Agree c σ τ →
    (lift c e).eval N τ = e.eval N σ
  | .N, _, _, _, _ => rfl
  | .v i, c, σ, τ, h => by
    unfold lift; split_ifs with hi
    · exact h.1 i hi
    · exact h.2 i (by omega)
  | .c k, _, _, _, _ => rfl
  | .add a b, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h, eval_lift N b c σ τ h]
  | .sub a b, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h, eval_lift N b c σ τ h]
  | .mul a b, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h, eval_lift N b c σ τ h]
  | .div a b, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h, eval_lift N b c σ τ h]
  | .mod a b, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h, eval_lift N b c σ τ h]
  | .pow2 a, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h]
  | .lt a b x y, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N a c σ τ h, eval_lift N b c σ τ h,
      eval_lift N x c σ τ h, eval_lift N y c σ τ h]
  | .iter n f x, c, σ, τ, h => by
    simp only [lift, E.eval, eval_lift N n c σ τ h, eval_lift N x c σ τ h]
    congr 1
    apply iterate_congr
    intro p
    rw [eval_lift N f (c + 2) _ _ (h.cons p.1 p.2)]
theorem agree_zero (σ : List ℕ) (a j : ℕ) : Agree 0 σ (a :: j :: σ) :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ => by simp⟩
@[simp] theorem eval_sh (N : ℕ) (e : E) (σ : List ℕ) (a j : ℕ) :
    (sh e).eval N (a :: j :: σ) = e.eval N σ :=
  eval_lift N e 0 σ _ (agree_zero σ a j)
theorem maxv_lift (N : ℕ) : ∀ (e : E) (c : ℕ) (σ τ : List ℕ), Agree c σ τ →
    (lift c e).maxv N τ = e.maxv N σ
  | .N, _, _, _, _ => rfl
  | .v i, c, σ, τ, h => by
    unfold lift; split_ifs with hi
    · exact h.1 i hi
    · exact h.2 i (by omega)
  | .c k, _, _, _, _ => rfl
  | .add a b, c, σ, τ, h => by
    simp only [lift, E.maxv, eval_lift N a c σ τ h, eval_lift N b c σ τ h,
      maxv_lift N a c σ τ h, maxv_lift N b c σ τ h]
  | .sub a b, c, σ, τ, h => by
    simp only [lift, E.maxv, maxv_lift N a c σ τ h, maxv_lift N b c σ τ h]
  | .mul a b, c, σ, τ, h => by
    simp only [lift, E.maxv, eval_lift N a c σ τ h, eval_lift N b c σ τ h,
      maxv_lift N a c σ τ h, maxv_lift N b c σ τ h]
  | .div a b, c, σ, τ, h => by
    simp only [lift, E.maxv, maxv_lift N a c σ τ h, maxv_lift N b c σ τ h]
  | .mod a b, c, σ, τ, h => by
    simp only [lift, E.maxv, maxv_lift N a c σ τ h, maxv_lift N b c σ τ h]
  | .pow2 a, c, σ, τ, h => by
    simp only [lift, E.maxv, eval_lift N a c σ τ h, maxv_lift N a c σ τ h]
  | .lt a b x y, c, σ, τ, h => by
    simp only [lift, E.maxv, maxv_lift N a c σ τ h, maxv_lift N b c σ τ h,
      maxv_lift N x c σ τ h, maxv_lift N y c σ τ h]
  | .iter n f x, c, σ, τ, h => by
    simp only [lift, E.maxv, eval_lift N n c σ τ h, eval_lift N x c σ τ h,
      maxv_lift N n c σ τ h, maxv_lift N x c σ τ h]
    congr 2
    have hf : ∀ p : ℕ × ℕ, (lift (c+2) f).eval N (p.1 :: p.2 :: τ) = f.eval N (p.1 :: p.2 :: σ) :=
      fun p => eval_lift N f (c + 2) _ _ (h.cons p.1 p.2)
    have hit : ∀ j, (fun p : ℕ × ℕ => ((lift (c+2) f).eval N (p.1 :: p.2 :: τ), p.2 + 1))^[j]
        (x.eval N σ, 0) =
        (fun p : ℕ × ℕ => (f.eval N (p.1 :: p.2 :: σ), p.2 + 1))^[j] (x.eval N σ, 0) := by
      intro j; apply iterate_congr; intro p; rw [hf p]
    funext mx j
    rw [hit j, maxv_lift N f (c + 2) _ _ (h.cons _ j)]
@[simp] theorem maxv_sh (N : ℕ) (e : E) (σ : List ℕ) (a j : ℕ) :
    (sh e).maxv N (a :: j :: σ) = e.maxv N σ :=
  maxv_lift N e 0 σ _ (agree_zero σ a j)
theorem iterate_pair (g : ℕ → ℕ → ℕ) (x : ℕ) : ∀ n,
    (fun p : ℕ × ℕ => (g p.1 p.2, p.2 + 1))^[n] (x, 0) =
      ((List.range n).foldl (fun acc j => g acc j) x, n)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_pair g x n, List.range_succ, List.foldl_append]
    rfl
theorem eval_iter (N : ℕ) (σ : List ℕ) (n f x : E) :
    (E.iter n f x).eval N σ =
      (List.range (n.eval N σ)).foldl (fun acc j => f.eval N (acc :: j :: σ)) (x.eval N σ) := by
  simp only [E.eval]
  rw [iterate_pair (fun acc j => f.eval N (acc :: j :: σ))]
def accAt (N : ℕ) (σ : List ℕ) (f : E) (x0 : ℕ) (j : ℕ) : ℕ :=
  (List.range j).foldl (fun acc i => f.eval N (acc :: i :: σ)) x0
theorem iterate_eval (N : ℕ) (σ : List ℕ) (f : E) (x n : ℕ) :
    (fun p : ℕ × ℕ => (f.eval N (p.1 :: p.2 :: σ), p.2 + 1))^[n] (x, 0) = (accAt N σ f x n, n) :=
  iterate_pair (fun acc j => f.eval N (acc :: j :: σ)) x n
theorem accAt_succ (N : ℕ) (σ : List ℕ) (f : E) (x0 j : ℕ) :
    accAt N σ f x0 (j + 1) = f.eval N (accAt N σ f x0 j :: j :: σ) := by
  simp [accAt, List.range_succ, List.foldl_append]
theorem accAt_zero (N : ℕ) (σ : List ℕ) (f : E) (x0 : ℕ) : accAt N σ f x0 0 = x0 := rfl
theorem eval_iter' (N : ℕ) (σ : List ℕ) (n f x : E) :
    (E.iter n f x).eval N σ = accAt N σ f (x.eval N σ) (n.eval N σ) := eval_iter N σ n f x
theorem foldl_max_le {l : List ℕ} {g : ℕ → ℕ} {K : ℕ} (h : ∀ j ∈ l, g j ≤ K) (m0 : ℕ)
    (hm : m0 ≤ K) : l.foldl (fun mx j => max mx (g j)) m0 ≤ K := by
  induction l generalizing m0 with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih (fun j hj => h j (by simp [hj])) _ (max_le hm (h a (by simp)))
theorem le_foldl_max {l : List ℕ} {g : ℕ → ℕ} (m0 : ℕ) :
    m0 ≤ l.foldl (fun mx j => max mx (g j)) m0 ∧
      ∀ j ∈ l, g j ≤ l.foldl (fun mx j => max mx (g j)) m0 := by
  induction l generalizing m0 with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max m0 (g a))
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem maxv_iter_le (N : ℕ) (σ : List ℕ) (n f x : E) (K : ℕ)
    (hn : n.maxv N σ ≤ K) (hx : x.maxv N σ ≤ K)
    (hf : ∀ j < n.eval N σ, f.maxv N (accAt N σ f (x.eval N σ) j :: j :: σ) ≤ K) :
    (E.iter n f x).maxv N σ ≤ K := by
  simp only [E.maxv]
  refine max_le (max_le hn hx) (foldl_max_le ?_ 0 (Nat.zero_le _))
  intro j hj
  have := hf j (List.mem_range.1 hj)
  rw [iterate_pair (fun acc j => f.eval N (acc :: j :: σ))]
  exact this
theorem eval_le_maxv (N : ℕ) : ∀ (e : E) (σ : List ℕ), e.eval N σ ≤ e.maxv N σ
  | .N, _ => le_rfl
  | .v _, _ => le_rfl
  | .c _, _ => le_rfl
  | .add a b, σ => by simp only [E.eval, E.maxv]; exact le_max_left _ _
  | .sub a b, σ => by
    simp only [E.eval, E.maxv]
    exact le_trans (Nat.sub_le _ _) (le_trans (eval_le_maxv N a σ) (le_max_left _ _))
  | .mul a b, σ => by simp only [E.eval, E.maxv]; exact le_max_left _ _
  | .div a b, σ => by
    simp only [E.eval, E.maxv]
    exact le_trans (Nat.div_le_self _ _) (le_trans (eval_le_maxv N a σ) (le_max_left _ _))
  | .mod a b, σ => by
    simp only [E.eval, E.maxv]
    exact le_trans (Nat.mod_le _ _) (le_trans (eval_le_maxv N a σ) (le_max_left _ _))
  | .pow2 a, σ => by simp only [E.eval, E.maxv]; exact le_max_left _ _
  | .lt a b x y, σ => by
    simp only [E.eval, E.maxv]
    split_ifs
    · exact le_trans (eval_le_maxv N x σ) (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans (eval_le_maxv N y σ) (le_trans (le_max_right _ _) (le_max_right _ _))
  | .iter n f x, σ => by
    rw [eval_iter']
    simp only [E.maxv, iterate_eval]
    rcases hk : n.eval N σ with _ | k
    · simp only [accAt_zero]
      exact le_trans (eval_le_maxv N x σ) (le_trans (le_max_right _ _) (le_max_left _ _))
    · rw [accAt_succ]
      refine le_trans (eval_le_maxv N f _) (le_trans ?_ (le_max_right _ _))
      exact (le_foldl_max (g := fun j => f.maxv N (accAt N σ f (x.eval N σ) j :: j :: σ))
        0).2 k (List.mem_range.2 (Nat.lt_succ_self k))
theorem maxv_add_le {N : ℕ} {σ : List ℕ} {a b : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) (h : a.eval N σ + b.eval N σ ≤ K) : (E.add a b).maxv N σ ≤ K :=
  max_le h (max_le ha hb)
theorem maxv_mul_le {N : ℕ} {σ : List ℕ} {a b : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) (h : a.eval N σ * b.eval N σ ≤ K) : (E.mul a b).maxv N σ ≤ K :=
  max_le h (max_le ha hb)
theorem maxv_sub_le {N : ℕ} {σ : List ℕ} {a b : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) : (E.sub a b).maxv N σ ≤ K := max_le ha hb
theorem maxv_div_le {N : ℕ} {σ : List ℕ} {a b : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) : (E.div a b).maxv N σ ≤ K := max_le ha hb
theorem maxv_mod_le {N : ℕ} {σ : List ℕ} {a b : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) : (E.mod a b).maxv N σ ≤ K := max_le ha hb
theorem maxv_pow2_le {N : ℕ} {σ : List ℕ} {a : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (h : 2 ^ a.eval N σ ≤ K) : (E.pow2 a).maxv N σ ≤ K := max_le h ha
theorem maxv_lt_le {N : ℕ} {σ : List ℕ} {a b x y : E} {K : ℕ} (ha : a.maxv N σ ≤ K)
    (hb : b.maxv N σ ≤ K) (hx : x.maxv N σ ≤ K) (hy : y.maxv N σ ≤ K) :
    (E.lt a b x y).maxv N σ ≤ K := max_le (max_le ha hb) (max_le hx hy)
theorem maxv_c_le {N : ℕ} {σ : List ℕ} {k K : ℕ} (h : k ≤ K) : (E.c k).maxv N σ ≤ K := h
theorem maxv_v_le {N : ℕ} {σ : List ℕ} {i K : ℕ} (h : σ.getD i 0 ≤ K) :
    (E.v i).maxv N σ ≤ K := h
end CE
end UC
end CommutativeRankNC.Approximation
end
section
open Polynomial
namespace CommutativeRankNC.Approximation
namespace CN
noncomputable def PZ (c : ℕ) : Polynomial (ZMod 2) :=
  ∑ j ∈ Finset.range (c + 1), monomial j (((c / 2 ^ j : ℕ)) : ZMod 2)
theorem div_two_pow_eq_zero {c j : ℕ} (h : c < 2 ^ j) : c / 2 ^ j = 0 := Nat.div_eq_of_lt h
theorem coeff_PZ (c j : ℕ) : (PZ c).coeff j = ((c / 2 ^ j : ℕ) : ZMod 2) := by
  simp only [PZ, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj
    simp only [Finset.mem_range, not_lt] at hj
    have : c < 2 ^ j := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [div_two_pow_eq_zero this]
theorem natCast_zmod2_eq_mod (x : ℕ) : ((x : ℕ) : ZMod 2) = ((x % 2 : ℕ) : ZMod 2) :=
  (ZMod.natCast_mod x 2).symm
theorem zmod2_cast_eq_zero_iff (x : ℕ) : ((x : ℕ) : ZMod 2) = 0 ↔ x % 2 = 0 := by
  rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero
theorem zmod2_cast_eq_iff (x y : ℕ) : ((x : ℕ) : ZMod 2) = ((y : ℕ) : ZMod 2) ↔ x % 2 = y % 2 :=
  ZMod.natCast_eq_natCast_iff' x y 2
def dsum (L : ℕ) (d : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range L, 2 ^ j * d j
theorem dsum_lt (L : ℕ) (d : ℕ → ℕ) (hd : ∀ j, d j ≤ 1) : dsum L d < 2 ^ L := by
  induction L with
  | zero => simp [dsum]
  | succ L ih =>
    simp only [dsum, Finset.sum_range_succ] at *
    have : 2 ^ L * d L ≤ 2 ^ L := by simpa using Nat.mul_le_mul_left (2 ^ L) (hd L)
    rw [pow_succ]; omega
theorem dsum_div_two_pow (L : ℕ) (d : ℕ → ℕ) (hd : ∀ j, d j ≤ 1) (i : ℕ) :
    dsum L d / 2 ^ i % 2 = if i < L then d i else 0 := by
  induction L with
  | zero => simp [dsum]
  | succ L ih =>
    have hsum : dsum (L + 1) d = dsum L d + 2 ^ L * d L := by
      simp [dsum, Finset.sum_range_succ]
    have hlt := dsum_lt L d hd
    rw [hsum]
    rcases lt_trichotomy i L with h | h | h
    · have : 2 ^ L * d L = 2 ^ i * (2 ^ (L - i) * d L) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mod, ih, if_pos h, if_pos (by omega)]
      have h2 : 2 ^ (L - i) * d L % 2 = 0 := by
        obtain ⟨t, ht⟩ : ∃ t, L - i = t + 1 := ⟨L - i - 1, by omega⟩
        rw [ht, pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
      rw [h2]; have := hd i; omega
    · subst h
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, if_pos (by omega)]
      have := hd i; omega
    · rw [if_neg (by omega)]
      have : dsum L d + 2 ^ L * d L < 2 ^ i := by
        have h3 : 2 ^ L * d L ≤ 2 ^ L := by simpa using Nat.mul_le_mul_left (2 ^ L) (hd L)
        calc dsum L d + 2 ^ L * d L < 2 ^ L + 2 ^ L := by omega
          _ = 2 ^ (L + 1) := by ring
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.div_eq_of_lt this]
theorem coeff_PZ_dsum (L : ℕ) (d : ℕ → ℕ) (hd : ∀ j, d j ≤ 1) (j : ℕ) :
    (PZ (dsum L d)).coeff j = if j < L then ((d j : ℕ) : ZMod 2) else 0 := by
  rw [coeff_PZ, natCast_zmod2_eq_mod, dsum_div_two_pow L d hd]
  split_ifs <;> simp
theorem dsum_bits (x L : ℕ) : dsum L (fun j => x / 2 ^ j % 2) = x % 2 ^ L := by
  induction L with
  | zero => simp [dsum, Nat.mod_one]
  | succ L ih =>
    simp only [dsum, Finset.sum_range_succ] at *
    rw [ih, Nat.mod_pow_succ]
theorem PZ_ext {a b : ℕ} (h : ∀ j, a / 2 ^ j % 2 = b / 2 ^ j % 2) : a = b := by
  obtain ⟨n, hn⟩ : ∃ n, n = a + b + 1 := ⟨_, rfl⟩
  have ha : a = dsum n (fun j => a / 2 ^ j % 2) := by
    rw [dsum_bits, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hb : b = dsum n (fun j => b / 2 ^ j % 2) := by
    rw [dsum_bits, Nat.mod_eq_of_lt]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc a = dsum n (fun j => a / 2 ^ j % 2) := ha
    _ = dsum n (fun j => b / 2 ^ j % 2) := by unfold dsum; simp only [h]
    _ = b := hb.symm
theorem PZ_injective {a b : ℕ} (h : PZ a = PZ b) : a = b := by
  apply PZ_ext; intro j
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_PZ] at this
  exact (zmod2_cast_eq_iff _ _).1 this
theorem PZ_zero : PZ 0 = 0 := by ext j; simp [coeff_PZ]
theorem PZ_eq_zero_iff (a : ℕ) : PZ a = 0 ↔ a = 0 :=
  ⟨fun h => PZ_injective (h.trans PZ_zero.symm), fun h => h ▸ PZ_zero⟩
theorem div_two_pow_mod_two_of_lt {x j L : ℕ} (hx : x < 2 ^ L) (hj : L ≤ j) : x / 2 ^ j % 2 = 0 := by
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hj))]
def xorN (L a b : ℕ) : ℕ :=
  (List.range L).foldl (fun acc j => acc + 2 ^ j * ((a / 2 ^ j % 2 + b / 2 ^ j % 2) % 2)) 0
theorem foldl_add_range (g : ℕ → ℕ) (x : ℕ) (L : ℕ) :
    (List.range L).foldl (fun acc j => acc + g j) x = x + ∑ j ∈ Finset.range L, g j := by
  induction L with
  | zero => simp
  | succ L ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp; ring
theorem xorN_eq_dsum (L a b : ℕ) :
    xorN L a b = dsum L (fun j => (a / 2 ^ j % 2 + b / 2 ^ j % 2) % 2) := by
  rw [xorN, foldl_add_range]; simp [dsum]
theorem xorN_lt (L a b : ℕ) : xorN L a b < 2 ^ L := by
  rw [xorN_eq_dsum]; exact dsum_lt _ _ (fun j => by omega)
theorem xorN_bit (L a b j : ℕ) :
    xorN L a b / 2 ^ j % 2 = if j < L then (a / 2 ^ j % 2 + b / 2 ^ j % 2) % 2 else 0 := by
  rw [xorN_eq_dsum, dsum_div_two_pow _ _ (fun j => by omega)]
theorem coeff_PZ_xorN (L a b j : ℕ) :
    (PZ (xorN L a b)).coeff j = if j < L then (PZ a).coeff j + (PZ b).coeff j else 0 := by
  rw [coeff_PZ, natCast_zmod2_eq_mod, xorN_bit, coeff_PZ, coeff_PZ]
  split_ifs
  · rw [← natCast_zmod2_eq_mod]; push_cast
    rw [natCast_zmod2_eq_mod (a / 2 ^ j), natCast_zmod2_eq_mod (b / 2 ^ j)]
  · simp
theorem PZ_xorN {L a b : ℕ} (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    PZ (xorN L a b) = PZ a + PZ b := by
  ext j
  rw [coeff_PZ_xorN, coeff_add]
  split_ifs with h
  · rfl
  · rw [coeff_PZ, coeff_PZ, div_two_pow_eq_zero (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))),
      div_two_pow_eq_zero (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp
theorem PZ_mul_two_pow (a s : ℕ) : PZ (a * 2 ^ s) = X ^ s * PZ a := by
  ext j
  rw [coeff_PZ, coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_PZ]
    congr 1
    have : 2 ^ j = 2 ^ s * 2 ^ (j - s) := by rw [← pow_add]; congr 1; omega
    rw [this, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
  · have : a * 2 ^ s / 2 ^ j = a * 2 ^ (s - j) := by
      have h2 : 2 ^ s = 2 ^ (s - j) * 2 ^ j := by rw [← pow_add]; congr 1; omega
      rw [h2, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    rw [this, zmod2_cast_eq_zero_iff]
    obtain ⟨t, ht⟩ : ∃ t, s - j = t + 1 := ⟨s - j - 1, by omega⟩
    rw [ht, pow_succ]; simp [Nat.mul_mod, ← mul_assoc]
def clmulN (L L2 a b : ℕ) : ℕ :=
  (List.range L).foldl (fun acc j => xorN L2 acc (b / 2 ^ j % 2 * (a * 2 ^ j))) 0
theorem PZ_low (b L : ℕ) (hb : b < 2 ^ L) :
    PZ b = ∑ j ∈ Finset.range L, C (((b / 2 ^ j : ℕ)) : ZMod 2) * X ^ j := by
  ext i
  rw [coeff_PZ, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [div_two_pow_eq_zero (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hi))]
    simp
theorem PZ_bit_mul (β x : ℕ) (hβ : β ≤ 1) : PZ (β * x) = C ((β : ℕ) : ZMod 2) * PZ x := by
  interval_cases β
  · simp [PZ_zero]
  · simp
theorem clmulN_spec (L L2 a b : ℕ) (ha : a * 2 ^ L ≤ 2 ^ L2) (hb : b < 2 ^ L) :
    PZ (clmulN L L2 a b) = PZ a * PZ b ∧ clmulN L L2 a b < 2 ^ L2 ∨ L = 0 ∧ clmulN L L2 a b = 0 := by
  rcases Nat.eq_zero_or_pos L with h0 | hL
  · right; subst h0; simp [clmulN]
  left
  have key : ∀ k ≤ L, PZ ((List.range k).foldl (fun acc j => xorN L2 acc (b / 2 ^ j % 2 * (a * 2 ^ j))) 0)
      = ∑ j ∈ Finset.range k, C (((b / 2 ^ j : ℕ)) : ZMod 2) * X ^ j * PZ a ∧
      (List.range k).foldl (fun acc j => xorN L2 acc (b / 2 ^ j % 2 * (a * 2 ^ j))) 0 < 2 ^ L2 := by
    intro k hk
    induction k with
    | zero => simp [PZ_zero]
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hterm : b / 2 ^ k % 2 * (a * 2 ^ k) < 2 ^ L2 ∨ b / 2 ^ k % 2 * (a * 2 ^ k) = 0 := by
        by_cases ha0 : a = 0
        · right; simp [ha0]
        left
        have h1 : b / 2 ^ k % 2 * (a * 2 ^ k) ≤ a * 2 ^ k := by
          have : b / 2 ^ k % 2 ≤ 1 := by omega
          simpa using Nat.mul_le_mul_right (a * 2 ^ k) this
        have h2 : a * 2 ^ k < a * 2 ^ L := by
          apply Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) (by omega))
          omega
        omega
      have hterm' : b / 2 ^ k % 2 * (a * 2 ^ k) < 2 ^ L2 := by
        rcases hterm with h | h
        · exact h
        · rw [h]; positivity
      refine ⟨?_, xorN_lt _ _ _⟩
      rw [PZ_xorN ih2 hterm', ih1, Finset.sum_range_succ, PZ_bit_mul _ _ (by omega), PZ_mul_two_pow,
        ← natCast_zmod2_eq_mod]
      ring
  obtain ⟨k1, k2⟩ := key L le_rfl
  refine ⟨?_, k2⟩
  rw [clmulN, k1, PZ_low b L hb, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring
def pmodStep (L d f : ℕ) (acc j : ℕ) : ℕ :=
  if acc / 2 ^ (L - 1 - j) % 2 = 1 then xorN L acc (f * 2 ^ (L - 1 - j - d)) else acc
def pmodN (L d p f : ℕ) : ℕ := (List.range (L - d)).foldl (pmodStep L d f) p
theorem lt_two_pow_of_bit_zero {x i : ℕ} (hx : x < 2 ^ (i + 1)) (hb : x / 2 ^ i % 2 = 0) :
    x < 2 ^ i := by
  have := @Nat.mod_pow_succ x 2 i
  rw [Nat.mod_eq_of_lt hx, hb, mul_zero, add_zero] at this
  rw [this]; exact Nat.mod_lt _ (by positivity)
theorem xorN_lt_of_bits {L x y i : ℕ} (hi : i < L) (hx : x < 2 ^ (i + 1)) (hy : y < 2 ^ (i + 1))
    (hxb : x / 2 ^ i % 2 = 1) (hyb : y / 2 ^ i % 2 = 1) : xorN L x y < 2 ^ i := by
  have e : xorN L x y = dsum i (fun j => (x / 2 ^ j % 2 + y / 2 ^ j % 2) % 2) := by
    apply PZ_ext; intro j
    rw [xorN_bit, dsum_div_two_pow _ _ (fun j => by omega)]
    by_cases hj : j < i
    · rw [if_pos (by omega), if_pos hj]
    · rw [if_neg hj]
      split_ifs
      · by_cases hji : j = i
        · subst hji; rw [hxb, hyb]
        · rw [div_two_pow_mod_two_of_lt hx (by omega), div_two_pow_mod_two_of_lt hy (by omega)]
      · rfl
  rw [e]; exact dsum_lt _ _ (fun j => by omega)
theorem pmodN_spec (L d p f c : ℕ) (hdL : d ≤ L) (hp : p < 2 ^ L) (hf : f = 2 ^ d + c)
    (hc : c < 2 ^ d) :
    pmodN L d p f < 2 ^ d ∧ ∃ Q, PZ p = PZ (pmodN L d p f) + PZ f * Q := by
  have key : ∀ k ≤ L - d, (List.range k).foldl (pmodStep L d f) p < 2 ^ (L - k) ∧
      ∃ Q, PZ p = PZ ((List.range k).foldl (pmodStep L d f) p) + PZ f * Q := by
    intro k hk
    induction k with
    | zero => exact ⟨by simpa using hp, 0, by simp⟩
    | succ k ih =>
      obtain ⟨ih1, Q, hQ⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl (pmodStep L d f) p with hacc
      set i := L - 1 - k with hi
      have hLk : L - k = i + 1 := by omega
      rw [hLk] at ih1
      have hLk' : L - (k + 1) = i := by omega
      rw [hLk']
      unfold pmodStep
      rw [← hi]
      split_ifs with hb
      · 
        have hsh : f * 2 ^ (i - d) < 2 ^ (i + 1) := by
          have : f < 2 ^ (d + 1) := by rw [hf, pow_succ]; omega
          calc f * 2 ^ (i - d) < 2 ^ (d + 1) * 2 ^ (i - d) :=
                Nat.mul_lt_mul_of_pos_right this (by positivity)
            _ = 2 ^ (i + 1) := by rw [← pow_add]; congr 1; omega
        have hshb : f * 2 ^ (i - d) / 2 ^ i % 2 = 1 := by
          have : 2 ^ i = 2 ^ (i - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
          rw [this, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity), hf,
            Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (by positivity),
            Nat.div_eq_of_lt hc]
        refine ⟨xorN_lt_of_bits (by omega) ih1 hsh hb hshb, Q + X ^ (i - d), ?_⟩
        have h1 : acc < 2 ^ L := lt_of_lt_of_le ih1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h2 : f * 2 ^ (i - d) < 2 ^ L :=
          lt_of_lt_of_le hsh (Nat.pow_le_pow_right (by norm_num) (by omega))
        rw [PZ_xorN h1 h2, PZ_mul_two_pow, hQ]
        have h2z : (2 : Polynomial (ZMod 2)) = 0 := CharTwo.two_eq_zero
        linear_combination (-(X ^ (i - d) * PZ f)) * h2z
      · exact ⟨lt_two_pow_of_bit_zero ih1 (by omega), Q, hQ⟩
  obtain ⟨h1, h2⟩ := key (L - d) le_rfl
  refine ⟨?_, h2⟩
  have : L - (L - d) = d := by omega
  rw [this] at h1; exact h1
theorem PZ_monic_of (d c : ℕ) (hc : c < 2 ^ d) :
    (PZ (2 ^ d + c)).Monic ∧ (PZ (2 ^ d + c)).natDegree = d := by
  have hcoeff : ∀ j, (PZ (2 ^ d + c)).coeff j = if j = d then 1 else if j < d then ((c / 2 ^ j : ℕ) : ZMod 2) else 0 := by
    intro j
    rw [coeff_PZ]
    rcases lt_trichotomy j d with h | h | h
    · rw [if_neg (by omega), if_pos h]
      have : 2 ^ d = 2 ^ j * 2 ^ (d - j) := by rw [← pow_add]; congr 1; omega
      rw [this, Nat.mul_add_div (by positivity)]
      push_cast
      obtain ⟨t, ht⟩ : ∃ t, d - j = t + 1 := ⟨d - j - 1, by omega⟩
      rw [ht, pow_succ]; push_cast
      have : (2 : ZMod 2) = 0 := rfl
      rw [this]; ring
    · subst h; rw [if_pos rfl, Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (by positivity),
        Nat.div_eq_of_lt hc]; simp
    · rw [if_neg (by omega), if_neg (by omega)]
      have : 2 ^ d + c < 2 ^ j := by
        calc 2 ^ d + c < 2 ^ d + 2 ^ d := by omega
          _ = 2 ^ (d + 1) := by ring
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
      rw [Nat.div_eq_of_lt this]; simp
  have hdeg : (PZ (2 ^ d + c)).natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hcoeff, if_neg (by norm_cast at hj; omega), if_neg (by norm_cast at hj; omega)]
    · rw [hcoeff, if_pos rfl]; exact one_ne_zero
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, hcoeff, if_pos rfl]
theorem degree_PZ_lt {r d : ℕ} (hr : r < 2 ^ d) : (PZ r).degree < d := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_PZ, div_two_pow_eq_zero (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hj))]
  simp
theorem PZ_pmodN (L d p c : ℕ) (hdL : d ≤ L) (hp : p < 2 ^ L) (hc : c < 2 ^ d) :
    PZ p %ₘ PZ (2 ^ d + c) = PZ (pmodN L d p (2 ^ d + c)) := by
  obtain ⟨h1, Q, hQ⟩ := pmodN_spec L d p (2 ^ d + c) c hdL hp rfl hc
  obtain ⟨hm, hdeg⟩ := PZ_monic_of d c hc
  refine (div_modByMonic_unique Q _ hm ⟨hQ.symm, ?_⟩).2
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact degree_PZ_lt h1
theorem pmodN_lt (L d p c : ℕ) (hdL : d ≤ L) (hp : p < 2 ^ L) (hc : c < 2 ^ d) :
    pmodN L d p (2 ^ d + c) < 2 ^ d := (pmodN_spec L d p _ c hdL hp rfl hc).1
end CN
end CommutativeRankNC.Approximation
end


