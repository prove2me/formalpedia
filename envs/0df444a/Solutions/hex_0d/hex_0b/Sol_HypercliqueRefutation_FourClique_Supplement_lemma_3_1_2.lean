-- Prove2me | solution 2 for HypercliqueRefutation.FourClique.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:29:11.746366+00:00
-- url     : https://prove2.me/submissions/84e76747-820a-48d8-b938-454c303a628f

import Definitions.hex_d2.hex_85.Def_HypercliqueRefutation_FourClique_Supplement_CubePolynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false
open HypercliqueRefutation.FourClique.Supplement
open scoped BigOperators
noncomputable section
namespace BBC_B
variable {R : Type*} [CommRing R]

def bitWeight (z : R) (c d t : ZMod 2) : R :=
  if t ≠ 0 → c + d ≠ 0 then
    (if c + d = 0 then z else 1) * (if t = 0 then 1 else z - 1)
  else 0

lemma support_iff {n : ℕ} (t u : Cube n) :
    support t ⊆ support u ↔ ∀ j, t j ≠ 0 → u j ≠ 0 := by
  simp [support, Finset.subset_iff]

lemma zero_prod {n : ℕ} (z : R) (c : Cube n) :
    (∏ j, if c j = 0 then z else 1) = z ^ (n - (support c).card) := by
  classical
  have he : Finset.univ.filter (fun j => c j = 0) = (support c)ᶜ := by
    ext j
    simp [support]
  simp only [Finset.prod_ite, Finset.prod_const]
  rw [he, Finset.card_compl]
  simp

lemma nonzero_prod {n : ℕ} (z : R) (c : Cube n) :
    (∏ j, if c j = 0 then 1 else z) = z ^ (support c).card := by
  classical
  simp [Finset.prod_ite, support]

lemma weight_prod {n : ℕ} (z : R) (c d t : Cube n) :
    (∏ j, bitWeight z (c j) (d j) (t j)) =
      if support t ⊆ support (c + d) then
        z ^ (n - (support (c + d)).card) * (z - 1) ^ (support t).card
      else 0 := by
  classical
  simp only [bitWeight, Fintype.prod_ite_zero]
  simp only [support_iff, Pi.add_apply]
  congr 1
  rw [Finset.prod_mul_distrib]
  change ((∏ j, if (c + d) j = 0 then z else 1) * _) = _
  rw [zero_prod, nonzero_prod]


lemma sign_prod {n : ℕ} (ξ c : Cube n) :
    walshSign (K := R) ξ c = ∏ j, (-1 : R) ^ ((ξ j).val * (c j).val) := by
  rw [walshSign, Finset.prod_pow_eq_pow_sum]

lemma zeroZero_prod {n : ℕ} (z : R) (e ξ : Cube n) :
    z ^ (zeroZero e ξ) = ∏ j, if e j = 0 ∧ ξ j = 0 then z else 1 := by
  classical
  simp [Finset.prod_ite, zeroZero]

lemma bit_kernel (z : R) (c r e : ZMod 2) :
    (∑ ξ : ZMod 2, (if e = 0 ∧ ξ = 0 then 2 * z - 1 else 1) *
      (-1 : R) ^ (ξ.val * c.val) * (-1 : R) ^ (ξ.val * r.val)) =
    2 * bitWeight z c (r + e) (c + r) := by
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu]
  have hb : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hv : (1 : ZMod 2).val = 1 := by decide
  have ha : (1 : ZMod 2) + 1 = 0 := by decide
  rcases hb c with rfl | rfl <;> rcases hb r with rfl | rfl <;>
    rcases hb e with rfl | rfl <;>
    simp [bitWeight, hv, ha] <;> ring

lemma kernel {n : ℕ} (z : R) (c r e : Cube n) :
    (∑ ξ : Cube n, (2 * z - 1) ^ zeroZero e ξ *
      walshSign (K := R) ξ c * walshSign (K := R) ξ r) =
    (2 : R) ^ n *
      (if support (c + r) ⊆ support (c + (r + e)) then
        z ^ (n - (support (c + (r + e))).card) *
          (z - 1) ^ (support (c + r)).card else 0) := by
  classical
  calc
    _ = ∏ j, ∑ ξ : ZMod 2,
        (if e j = 0 ∧ ξ = 0 then 2 * z - 1 else 1) *
          (-1 : R) ^ (ξ.val * (c j).val) *
          (-1 : R) ^ (ξ.val * (r j).val) := by
      simp_rw [zeroZero_prod, sign_prod, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum (fun (j : Fin n) (ξ : ZMod 2) =>
        (if e j = 0 ∧ ξ = 0 then 2 * z - 1 else 1) *
          (-1 : R) ^ (ξ.val * (c j).val) *
          (-1 : R) ^ (ξ.val * (r j).val))).symm
    _ = ∏ j, 2 * bitWeight z (c j) ((r + e) j) ((c + r) j) := by
      apply Finset.prod_congr rfl
      intro j hj
      exact bit_kernel z (c j) (r j) (e j)
    _ = _ := by
      rw [Finset.prod_mul_distrib, weight_prod]
      simp


lemma transformU_C {K : Type*} [CommRing K] {n : ℕ}
    (X Z : CubeArray K n) (a b e ξ : Cube n) :
    transformU (fun a b c => Polynomial.C (X a b c))
      (fun a b c => Polynomial.C (Z a b c)) a b e ξ =
      Polynomial.C (transformU X Z a b e ξ) := by
  simp [transformU, walsh, walshSign, map_sum, map_mul, map_pow]

lemma transformV_C {K : Type*} [CommRing K] {n : ℕ}
    (Y W : CubeArray K n) (a b e ξ : Cube n) :
    transformV (fun a b c => Polynomial.C (Y a b c))
      (fun a b c => Polynomial.C (W a b c)) a b e ξ =
      Polynomial.C (transformV Y W a b e ξ) := by
  simp [transformV, walsh, walshSign, map_sum, map_mul, map_pow]

def weight {n : ℕ} (z : R) (c d t : Cube n) : R :=
  if support t ⊆ support (c + d) then
    z ^ (n - (support (c + d)).card) * (z - 1) ^ (support t).card
  else 0

lemma phi_lift {K : Type*} [CommRing K] {n : ℕ} (X Y Z W : CubeArray K n) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ t : Cube n,
      weight Polynomial.X c d t *
        (Polynomial.C (X a b c) * Polynomial.C (Y a b d) *
          Polynomial.C (Z a c (d + t)) * Polynomial.C (W b (c + t) d))) =
    phi X Y Z W := by
  classical
  simp only [weight, phi, map_mul, ite_mul, zero_mul]

lemma inverse_factor {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    Polynomial.C (((2 : K) ^ n)⁻¹) * (2 : Polynomial K) ^ n = 1 := by
  have h : (2 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hc : (2 : Polynomial K) ^ n = Polynomial.C ((2 : K) ^ n) := by simp [Polynomial.C_ofNat]
  rw [hc, ← map_mul, inv_mul_cancel₀ h, map_one]


lemma finish {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (X Y Z W : CubeArray K n)
    (h : (∑ a, ∑ b, ∑ e, ∑ ξ : Cube n,
        (2 * Polynomial.X - 1) ^ zeroZero e ξ *
          (transformU (fun a b c => Polynomial.C (X a b c))
             (fun a b c => Polynomial.C (Z a b c)) a b e ξ *
           transformV (fun a b c => Polynomial.C (Y a b c))
             (fun a b c => Polynomial.C (W a b c)) a b e ξ)) =
      (2 : Polynomial K) ^ n * ∑ a, ∑ b, ∑ c, ∑ d, ∑ t : Cube n,
        weight Polynomial.X c d t *
          (Polynomial.C (X a b c) * Polynomial.C (Y a b d) *
            Polynomial.C (Z a c (d + t)) * Polynomial.C (W b (c + t) d))) :
    phi X Y Z W = spectralPhi X Y Z W := by
  classical
  have hs : (∑ a, ∑ b, ∑ e, ∑ ξ : Cube n,
      (2 * Polynomial.X - 1) ^ zeroZero e ξ *
        Polynomial.C (transformU X Z a b e ξ * transformV Y W a b e ξ)) =
      (2 : Polynomial K) ^ n * phi X Y Z W := by
    simpa only [transformU_C, transformV_C, map_mul, phi_lift] using h
  rw [spectralPhi, hs, ← mul_assoc, inverse_factor, one_mul]

end BBC_B


open scoped BigOperators
open HypercliqueRefutation.FourClique.Supplement

set_option maxHeartbeats 1600000

namespace BBC_C

variable {R : Type*} [CommRing R] {n : ℕ}

lemma cube_add_self (c : Cube n) : c + c = 0 := by
  ext j
  exact CharTwo.add_self_eq_zero (c j)

lemma cube_add_cancel (c t : Cube n) : c + (c + t) = t := by
  rw [← add_assoc, cube_add_self, zero_add]

lemma cube_cancel_middle (c t d : Cube n) : c + ((c + t) + d) = d + t := by
  rw [← add_assoc, cube_add_cancel, add_comm]

lemma cube_sum_add (c : Cube n) (f : Cube n → R) :
    (∑ x, f x) = ∑ x, f (c + x) := by
  exact (Fintype.sum_equiv (Equiv.addLeft c) (fun x => f (c + x)) f
    (by intro x; rfl)).symm

lemma sum_four_exchange {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype D] (f : A → B → C → D → R) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) =
      ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := by
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Finset.sum_comm]

lemma reindex_cube_pair (c : Cube n) (f : Cube n → Cube n → R) :
    (∑ r, ∑ e, f (r + e) (c + r)) = ∑ d, ∑ t, f d t := by
  calc
    _ = ∑ r, ∑ d, f d (c + r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [cube_sum_add r (fun e => f (r + e) (c + r))]
      simp only [cube_add_cancel]
    _ = ∑ t, ∑ d, f d t := by
      rw [cube_sum_add c (fun r => ∑ d, f d (c + r))]
      simp only [cube_add_cancel]
    _ = ∑ d, ∑ t, f d t := by rw [Finset.sum_comm]

theorem spectral_sum_rearrangement
    (z : R) (X Y Z W : CubeArray R n)
    (weight : Cube n → Cube n → Cube n → R)
    (hkernel : ∀ c r e : Cube n,
      (∑ ξ : Cube n, (2*z-1)^zeroZero e ξ * walshSign ξ c * walshSign ξ r) =
        (2:R)^n * weight c (r+e) (c+r)) :
    (∑ a, ∑ b, ∑ e, ∑ ξ : Cube n,
      (2*z-1)^zeroZero e ξ *
        (transformU X Z a b e ξ * transformV Y W a b e ξ)) =
      (2:R)^n * ∑ a, ∑ b, ∑ c, ∑ d, ∑ t : Cube n,
        weight c d t *
          (X a b c * Y a b d * Z a c (d+t) * W b (c+t) d) := by
  classical
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  calc
    _ = ∑ e, ∑ ξ, ∑ c, ∑ r : Cube n,
        ((2*z-1)^zeroZero e ξ * walshSign ξ c * walshSign ξ r) *
          (X a b c * Y a b (r+e) * Z a c (c+e) * W b r (r+e)) := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro ξ hξ
      simp only [transformU, transformV, walsh, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = ∑ c, ∑ r, ∑ e, ∑ ξ : Cube n,
        ((2*z-1)^zeroZero e ξ * walshSign ξ c * walshSign ξ r) *
          (X a b c * Y a b (r+e) * Z a c (c+e) * W b r (r+e)) :=
      sum_four_exchange _
    _ = ∑ c, ∑ r, ∑ e : Cube n,
        ((2:R)^n * weight c (r+e) (c+r)) *
          (X a b c * Y a b (r+e) * Z a c (c+e) * W b r (r+e)) := by
      apply Finset.sum_congr rfl
      intro c hc
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_mul, hkernel]
    _ = ∑ c, ∑ d, ∑ t : Cube n,
        (2:R)^n * (weight c d t *
          (X a b c * Y a b d * Z a c (d+t) * W b (c+t) d)) := by
      apply Finset.sum_congr rfl
      intro c hc
      calc
        _ = ∑ r, ∑ e : Cube n,
          (2:R)^n * (weight c (r+e) (c+r) *
            (X a b c * Y a b (r+e) * Z a c ((r+e)+(c+r)) *
              W b (c+(c+r)) (r+e))) := by
          apply Finset.sum_congr rfl
          intro r hr
          apply Finset.sum_congr rfl
          intro e he
          have h1 : (r+e)+(c+r) = c+e := by
            calc
              _ = (r+r)+(c+e) := by ac_rfl
              _ = c+e := by rw [cube_add_self, zero_add]
          rw [h1, cube_add_cancel]
          ring
        _ = _ := reindex_cube_pair c (fun d t =>
          (2:R)^n * (weight c d t *
            (X a b c * Y a b d * Z a c (d+t) * W b (c+t) d)))
end BBC_C


theorem solution {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (X Y Z W : CubeArray K n) : phi X Y Z W = spectralPhi X Y Z W := by
  classical
  apply BBC_B.finish X Y Z W
  apply BBC_C.spectral_sum_rearrangement
  intro c r e
  exact BBC_B.kernel (Polynomial.X : Polynomial K) c r e

