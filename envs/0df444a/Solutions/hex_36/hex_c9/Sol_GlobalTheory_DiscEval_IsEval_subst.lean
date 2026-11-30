-- Prove2me | solution 1 for GlobalTheory.DiscEval.IsEval.subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:07:29.489358+00:00
-- url     : https://prove2.me/submissions/bdcc1e1c-91e0-4bae-9345-2a2d516a4285

import Mathlib
import Definitions.hex_db.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueIsEval
import Theorems.hex_65.hex_a9.Thm_GlobalTheory_DiscEval_pow_div_dvd
import Theorems.hex_7c.hex_a0.Thm_GlobalTheory_DiscEval_term_bound
import Theorems.hex_fc.hex_72.Thm_GlobalTheory_DiscEval_pow_sub_dvd
import Theorems.hex_eb.hex_02.Thm_GlobalTheory_DiscEval_coeff_pow_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DiscEval
open PowerSeries Finset
variable (p : ℕ) {A K C B C' B' : Type*} [CommRing A] [CommRing K] [CommRing C] [CommRing B] [CommRing C']
  [CommRing B']
variable {p} {i : C →+* B} {i' : C' →+* B'} {κ : K →+* B} {a : A →+* K} {o : A →+* C}
namespace GlobalTheory.DiscEval
namespace IsEval
theorem _root_.solution (hp : IsUnit (p : B)) (h : ∀ c, i (o c) = κ (a c)) {L : PowerSeries K} (hL : OnDisc p a L)
    {u : PowerSeries A} (hu : constantCoeff u = 0) {x y : C} {M : ℕ} (hM : 0 < M) (hx : (p : C) ∣ x ^ M)
    (hy : ∀ n, (p : C) ^ (n / M) ∣ y - ∑ j ∈ range n, o (coeff j u) * x ^ j) {w : B}
    (hw : IsEval p i κ L (i y) w) : IsEval p i κ (L.subst (PowerSeries.map a u)) (i x) w := by
  have hN : 0 < M * 2 := by omega
  obtain ⟨D, hD⟩ := hL (M * 2) hN
  have hu' : constantCoeff (PowerSeries.map a u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu, map_zero]
  have hc : ∀ n j, j < n → coeff j (L.subst (PowerSeries.map a u)) =
      ∑ k ∈ range n, coeff k L * a (coeff j (u ^ k)) := fun n j hj => by
    rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hu'), finsum_eq_sum_of_support_subset (s := range n)]
    · simp only [smul_eq_mul, ← map_pow, coeff_map]
    · intro m hm
      rw [Function.mem_support] at hm
      by_contra hc
      simp only [coe_range, Set.mem_Iio, not_lt] at hc
      exact hm (by rw [coeff_pow_of_lt hu' (by omega), smul_zero])
  have hs : ∀ n, psum κ L (i y) n - psum κ (L.subst (PowerSeries.map a u)) (i x) n =
      ∑ k ∈ range n, κ (coeff k L) * i (y ^ k - ∑ j ∈ range n, o (coeff j (u ^ k)) * x ^ j) := fun n => by
    have e : psum κ (L.subst (PowerSeries.map a u)) (i x) n =
        ∑ j ∈ range n, ∑ k ∈ range n, κ (coeff k L * a (coeff j (u ^ k))) * i x ^ j :=
      sum_congr rfl fun j hj => by rw [hc n j (mem_range.1 hj), map_sum, sum_mul]
    rw [e, psum, sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [map_sub, map_sum, map_mul, map_pow i, h, mul_sub, mul_sum, mul_assoc]
  intro r
  obtain ⟨N, hN'⟩ := hw r
  refine ⟨max N ((D + r) * (M * 2)), fun n hn => ?_⟩
  obtain ⟨z, hz⟩ := hN' n (le_of_max_le_left hn)
  choose! v hv using fun k (hk : k ∈ range n) =>
    term_bound h hD (mem_range.1 hk).le (pow_sub_dvd u (pow_div_dvd hx n) (hy n) k)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((Nat.le_div_iff_mul_le hN).2 (le_of_max_le_right hn))
  have h2 : psum κ L (i y) n - psum κ (L.subst (PowerSeries.map a u)) (i x) n =
      i ((p : C) ^ r * ((p : C) ^ d * ∑ k ∈ range n, v k)) := by
    refine (hp.pow D).mul_left_cancel ?_
    rw [hs, mul_sum, sum_congr rfl hv, ← map_sum, ← mul_sum]
    simp only [hd, map_mul, map_pow, map_natCast]
    ring
  exact ⟨z - (p : C) ^ d * ∑ k ∈ range n, v k, by rw [mul_sub, map_sub, ← hz, ← h2]; ring⟩
end IsEval
end GlobalTheory.DiscEval
