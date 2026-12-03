-- Prove2me | solution 1 for HypercliqueRefutation.FourClique.Supplement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:28:22.982076+00:00
-- url     : https://prove2.me/submissions/2af35d35-fab9-4882-8990-d48e729e9e20

import Definitions.hex_d2.hex_85.Def_HypercliqueRefutation_FourClique_Supplement_CubePolynomial

set_option autoImplicit false
set_option maxHeartbeats 0

open scoped BigOperators

namespace P2MWalsh

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def support {n : ℕ} (a : Cube n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => a j ≠ 0)

def zeroZero {n : ℕ} (e ξ : Cube n) : ℕ :=
  (Finset.univ.filter (fun j => e j = 0 ∧ ξ j = 0)).card

def sign {R : Type*} [Ring R] (s t : ZMod 2) : R :=
  (-1 : R) ^ (s.val * t.val)

def phase {R : Type*} [CommRing R] {n : ℕ} (s t : Cube n) : R :=
  ∏ j, sign (s j) (t j)

def bitWeight {R : Type*} [CommRing R] (z : R) (a t : ZMod 2) : R :=
  if a = 0 then if t = 0 then z else 0 else if t = 0 then 1 else z - 1

def phiWeight {R : Type*} [CommRing R] {n : ℕ} (z : R) (a t : Cube n) : R :=
  if support t ⊆ support a then z ^ (n - (support a).card) * (z - 1) ^ (support t).card
  else 0

lemma sign_mul {R : Type*} [CommRing R] (s c d : ZMod 2) :
    (sign s c : R) * sign s d = sign s (c + d) := by
  have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bits s with rfl | rfl <;>
    rcases bits c with rfl | rfl <;>
    rcases bits d with rfl | rfl <;>
    norm_num [sign, show (1 : ZMod 2) + 1 = 0 by decide,
      show (2 : ZMod 2) = 0 by decide, show (1 : ZMod 2).val = 1 by decide] <;>
    norm_num [ZMod.val, ZMod, Fin.ext_iff]
  all_goals change (1 : R) = (-1) ^ 0
  all_goals norm_num

lemma phase_mul {R : Type*} [CommRing R] {n : ℕ} (s c d : Cube n) :
    (phase s c : R) * phase s d = phase s (c + d) := by
  simp only [phase, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  exact sign_mul (s j) (c j) (d j)

lemma prod_indicator {R : Type*} [CommRing R] {n : ℕ}
    (p : Fin n → Prop) [DecidablePred p] (r : R) :
    (∏ j, if p j then r else 1) = r ^ (Finset.univ.filter p).card := by
  rw [← Finset.prod_filter]
  simp

lemma weight_product {R : Type*} [CommRing R] {n : ℕ} (z : R) (e s : Cube n) :
    (∏ j, if e j = 0 ∧ s j = 0 then 2 * z - 1 else 1) =
      (2 * z - 1) ^ zeroZero e s := by
  exact prod_indicator (fun j => e j = 0 ∧ s j = 0) (2 * z - 1)

lemma bit_fourier {R : Type*} [CommRing R] (z : R) (e t : ZMod 2) :
    (∑ s : ZMod 2, (if e = 0 ∧ s = 0 then 2 * z - 1 else 1) * sign s t) =
      2 * bitWeight z (e + t) t := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv]
  have bits : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases bits e with rfl | rfl <;>
    rcases bits t with rfl | rfl <;>
    norm_num [sign, bitWeight, show (1 : ZMod 2) + 1 = 0 by decide,
      show (2 : ZMod 2) = 0 by decide, show (1 : ZMod 2).val = 1 by decide] <;>
    norm_num [ZMod.val, ZMod, Fin.ext_iff] <;> ring
  all_goals change ¬ (0 : ZMod 2) = 0 → (0 : R) = -2 + z * 2
  all_goals simp

lemma bitWeight_product {R : Type*} [CommRing R] {n : ℕ}
    (z : R) (a t : Cube n) :
    (∏ j, bitWeight z (a j) (t j)) = phiWeight z a t := by
  classical
  unfold phiWeight
  split_ifs with h
  · have hlocal (j : Fin n) :
        bitWeight z (a j) (t j) =
          (if a j = 0 then z else 1) * (if t j ≠ 0 then z - 1 else 1) := by
      by_cases ha : a j = 0
      · have ht : t j = 0 := by
          by_contra ht
          have hj : j ∈ support t := by simp [support, ht]
          have hj' := h hj
          simpa [support, ha] using hj'
        simp [bitWeight, ha, ht]
      · by_cases ht : t j = 0 <;> simp [bitWeight, ha, ht]
    simp_rw [hlocal]
    rw [Finset.prod_mul_distrib, prod_indicator, prod_indicator]
    have hc : (Finset.univ.filter (fun j => a j = 0)).card = n - (support a).card := by
      have hc' := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => a j = 0)
      simp only [Finset.card_univ, Fintype.card_fin] at hc'
      change (Finset.univ.filter (fun j => a j = 0)).card + (support a).card = n at hc'
      omega
    rw [hc]
    rfl
  · obtain ⟨j, hjt, hja⟩ := Finset.not_subset.mp h
    have ht : t j ≠ 0 := (Finset.mem_filter.mp hjt).2
    have ha : a j = 0 := by simpa [support] using hja
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [bitWeight, ha, ht])

lemma kernel_sum {R : Type*} [CommRing R] {n : ℕ}
    (z : R) (e t : Cube n) :
    (∑ s : Cube n, (2 * z - 1) ^ zeroZero e s * phase s t) =
      (2 : R) ^ n * phiWeight z (e + t) t := by
  calc
    (∑ s : Cube n, (2 * z - 1) ^ zeroZero e s * phase s t) =
        ∑ s : Cube n, ∏ j,
          (if e j = 0 ∧ s j = 0 then 2 * z - 1 else 1) * sign (s j) (t j) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, weight_product]
      rfl
    _ = ∏ j, ∑ s : ZMod 2,
          (if e j = 0 ∧ s = 0 then 2 * z - 1 else 1) * sign s (t j) :=
      (Fintype.prod_sum (fun (j : Fin n) (s : ZMod 2) =>
        (if e j = 0 ∧ s = 0 then 2 * z - 1 else 1) * sign s (t j))).symm
    _ = ∏ j, 2 * bitWeight z (e j + t j) (t j) := by
      apply Finset.prod_congr rfl
      intro j _
      exact bit_fourier z (e j) (t j)
    _ = (2 : R) ^ n * (∏ j, bitWeight z ((e + t) j) (t j)) := by
      rw [Finset.prod_mul_distrib]
      simp
    _ = (2 : R) ^ n * phiWeight z (e + t) t := by
      rw [bitWeight_product]

end P2MWalsh

namespace P2MWalsh

open HypercliqueRefutation.FourClique.Supplement

lemma cast_sign {K : Type*} [CommRing K] {n : ℕ} (s c : Cube n) :
    Polynomial.C (walshSign s c : K) = (phase s c : Polynomial K) := by
  unfold walshSign phase sign
  simp only [map_pow, map_neg, map_one]
  exact (Finset.prod_pow_eq_pow_sum Finset.univ
    (fun j => (s j).val * (c j).val) (-1 : Polynomial K)).symm

lemma expand_two {R : Type*} [CommSemiring R]
    {I J : Type*} [Fintype I] [Fintype J] (w : R) (p : I → R) (q : J → R) :
    w * ((∑ i, p i) * (∑ j, q j)) = ∑ i, ∑ j, w * p i * q j := by
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum, mul_assoc]

lemma reorder_three {R : Type*} [AddCommMonoid R]
    {I J H : Type*} [Fintype I] [Fintype J] [Fintype H] (f : I → J → H → R) :
    (∑ i, ∑ j, ∑ h, f i j h) = ∑ j, ∑ h, ∑ i, f i j h := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

lemma local_spectral {K : Type*} [Field K] {n : ℕ}
    (X Y Z W : CubeArray K n) (a b e : Cube n) :
    (∑ s : Cube n, (2 * Polynomial.X - 1) ^ zeroZero e s *
      Polynomial.C (transformU X Z a b e s * transformV Y W a b e s)) =
    ∑ c : Cube n, ∑ d : Cube n,
      (∑ s : Cube n, (2 * Polynomial.X - 1) ^ zeroZero e s *
        (phase s (c + d) : Polynomial K)) *
      Polynomial.C (X a b c * Y a b (d + e) * Z a c (c + e) * W b d (d + e)) := by
  unfold transformU transformV walsh
  simp only [map_mul, map_sum, cast_sign]
  simp_rw [expand_two]
  calc
    (∑ s, ∑ c, ∑ d,
      (2 * Polynomial.X - 1) ^ zeroZero e s *
        (phase s c * (Polynomial.C (X a b c) * Polynomial.C (Z a c (c + e)))) *
        (phase s d * (Polynomial.C (Y a b (d + e)) * Polynomial.C (W b d (d + e))))) =
      ∑ s, ∑ c, ∑ d,
        (2 * Polynomial.X - 1) ^ zeroZero e s * (phase s (c + d) : Polynomial K) *
        (Polynomial.C (X a b c) * Polynomial.C (Y a b (d + e)) *
          Polynomial.C (Z a c (c + e)) * Polynomial.C (W b d (d + e))) := by
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      rw [← phase_mul]
      ring
    _ = ∑ c, ∑ d, ∑ s,
        (2 * Polynomial.X - 1) ^ zeroZero e s * (phase s (c + d) : Polynomial K) *
        (Polynomial.C (X a b c) * Polynomial.C (Y a b (d + e)) *
          Polynomial.C (Z a c (c + e)) * Polynomial.C (W b d (d + e))) :=
      reorder_three _
    _ = _ := by simp only [Finset.sum_mul]

lemma cube_repeat {n : ℕ} (c t : Cube n) : c + (c + t) = t := by
  funext j
  have hb : ∀ c t : ZMod 2, c + (c + t) = t := by decide
  exact hb (c j) (t j)

lemma cube_pair {n : ℕ} (c d t : Cube n) : (c + t) + (c + d + t) = d := by
  funext j
  have hb : ∀ c d t : ZMod 2, (c + t) + (c + d + t) = d := by decide
  exact hb (c j) (d j) (t j)

lemma cube_tail {n : ℕ} (c d t : Cube n) : c + (c + d + t) = d + t := by
  funext j
  have hb : ∀ c d t : ZMod 2, c + (c + d + t) = d + t := by decide
  exact hb (c j) (d j) (t j)

lemma cube_last {n : ℕ} (c d t : Cube n) : (c + d + t) + t = c + d := by
  funext j
  have hb : ∀ c d t : ZMod 2, (c + d + t) + t = c + d := by decide
  exact hb (c j) (d j) (t j)

private def pairEquiv {n : ℕ} (c : Cube n) : (Cube n × Cube n) ≃ (Cube n × Cube n) where
  toFun p := (c + p.1 + p.2, c + p.2)
  invFun p := (p.2 + p.1, c + p.2)
  left_inv p := by
    rcases p with ⟨d, t⟩
    apply Prod.ext
    · exact cube_pair c d t
    · exact cube_repeat c t
  right_inv p := by
    rcases p with ⟨e, d⟩
    apply Prod.ext
    · funext j
      have hb : ∀ c d e : ZMod 2, c + (d + e) + (c + d) = e := by decide
      exact hb (c j) (d j) (e j)
    · exact cube_repeat c d

lemma reindex_pair {R : Type*} [AddCommMonoid R] {n : ℕ}
    (c : Cube n) (f : Cube n → Cube n → R) :
    (∑ e, ∑ d, f e d) = ∑ d, ∑ t, f (c + d + t) (c + t) := by
  simpa only [Fintype.sum_prod_type, pairEquiv, Equiv.coe_fn_mk] using
    ((pairEquiv c).sum_comp (fun p => f p.1 p.2)).symm

lemma spectral_reindexed {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (X Y Z W : CubeArray K n) :
    spectralPhi X Y Z W =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ t : Cube n,
        phiWeight Polynomial.X (c + d) t *
          Polynomial.C (X a b c * Y a b d * Z a c (d + t) * W b (c + t) d) := by
  have hkernel (e c d : Cube n) :
      (∑ s : Cube n, (2 * Polynomial.X - 1) ^ zeroZero e s *
        (phase s (c + d) : Polynomial K)) =
      (2 : Polynomial K) ^ n * phiWeight Polynomial.X (e + (c + d)) (c + d) :=
    kernel_sum Polynomial.X e (c + d)
  unfold spectralPhi
  change Polynomial.C (((2 : K) ^ n)⁻¹) *
    (∑ a, ∑ b, ∑ e, ∑ s : Cube n,
      (2 * Polynomial.X - 1) ^ zeroZero e s *
        Polynomial.C (transformU X Z a b e s * transformV Y W a b e s)) = _
  simp_rw [local_spectral, hkernel]
  have hcancel : Polynomial.C (((2 : K) ^ n)⁻¹) * (2 : Polynomial K) ^ n = 1 := by
    have ht : (2 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    calc
      Polynomial.C (((2 : K) ^ n)⁻¹) * (2 : Polynomial K) ^ n =
          Polynomial.C (((2 : K) ^ n)⁻¹ * (2 : K) ^ n) := by
        rw [map_mul, map_pow, Polynomial.C_ofNat]
      _ = 1 := by rw [inv_mul_cancel₀ ht, map_one]
  calc
    Polynomial.C (((2 : K) ^ n)⁻¹) *
      (∑ a, ∑ b, ∑ e, ∑ c, ∑ d,
        ((2 : Polynomial K) ^ n * phiWeight Polynomial.X (e + (c + d)) (c + d)) *
          Polynomial.C (X a b c * Y a b (d + e) * Z a c (c + e) * W b d (d + e))) =
      Polynomial.C (((2 : K) ^ n)⁻¹) *
        ((2 : Polynomial K) ^ n *
          (∑ a, ∑ b, ∑ e, ∑ c, ∑ d,
            phiWeight Polynomial.X (e + (c + d)) (c + d) *
              Polynomial.C (X a b c * Y a b (d + e) * Z a c (c + e) * W b d (d + e)))) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ d,
          phiWeight Polynomial.X (e + (c + d)) (c + d) *
            Polynomial.C (X a b c * Y a b (d + e) * Z a c (c + e) * W b d (d + e)) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [reindex_pair c]
      simp only [cube_repeat, cube_pair, cube_tail, cube_last]

end P2MWalsh

open HypercliqueRefutation.FourClique.Supplement

theorem solution {K : Type*} [Field K] [CharZero K] (n : ℕ)
    (X Y Z W : CubeArray K n) : phi X Y Z W = spectralPhi X Y Z W := by
  rw [P2MWalsh.spectral_reindexed]
  unfold phi
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro t _
  change (if P2MWalsh.support t ⊆ P2MWalsh.support (c + d) then _ else 0) = _
  unfold P2MWalsh.phiWeight
  split_ifs
  · rfl
  · simp only [zero_mul]
