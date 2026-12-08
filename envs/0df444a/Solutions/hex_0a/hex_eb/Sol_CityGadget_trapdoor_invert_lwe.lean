-- Prove2me | solution 1 for CityGadget.trapdoor_invert_lwe
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:47.443467+00:00
-- url     : https://prove2.me/submissions/f4167a6d-4703-4b7b-9786-bd872057b507

import Mathlib
import Definitions.hex_f0.hex_e3.Def_CityGadget

namespace CityGadget

open Matrix

/-! ### Shared algebra -/

lemma s_castMat_trapT {n k mbar : ℕ} (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) :
    castMat k (trapT R) = Matrix.fromRows (castMat k R) 1 := by
  ext (i | p) j
  · simp [castMat, trapT]
  · simp [castMat, trapT, Matrix.one_apply]

lemma s_trapdoor_identity {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k)) :
    trapA Abar R H * castMat k (trapT R) = H * G n k := by
  rw [s_castMat_trapT, trapA, Matrix.fromCols_mul_fromRows]
  simp

lemma s_castVec_mulVec {ι κ : Type*} [Fintype κ] (k : ℕ) (M : Matrix ι κ ℤ) (z : κ → ℤ) :
    castVec k (M *ᵥ z) = castMat k M *ᵥ castVec k z := by
  ext i
  simp [castVec, castMat, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

lemma s_bits_sum (m : ℕ) : ∀ k : ℕ,
    ∑ j ∈ Finset.range k, 2 ^ j * (if m.testBit j then 1 else 0) = m % 2 ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by
    rw [Finset.sum_range_succ, s_bits_sum m k, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    congr 2
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k) with h | h <;> simp [h]

lemma s_G_mulVec {n k : ℕ} (z : Fin n × Fin k → Zq k) (i : Fin n) :
    (G n k *ᵥ z) i = ∑ j : Fin k, (2 : Zq k) ^ (j : ℕ) * z (i, j) := by
  simp only [Matrix.mulVec, dotProduct, G, gvec, Fintype.sum_prod_type, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq]

lemma s_gadget_bitDecomp {n k : ℕ} (u : Fin n → Zq k) :
    G n k *ᵥ castVec k (bitDecomp u) = u ∧
      ∀ p, bitDecomp u p = 0 ∨ bitDecomp u p = 1 := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [s_G_mulVec]
    have h1 : ∀ j : Fin k, (2 : Zq k) ^ (j : ℕ) * castVec k (bitDecomp u) (i, j)
        = ((2 ^ (j : ℕ) * (if (u i).val.testBit j then 1 else 0) : ℕ) : Zq k) := by
      intro j
      simp only [castVec, bitDecomp]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun j _ => h1 j), ← Nat.cast_sum,
      Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * (if (u i).val.testBit j then 1 else 0)) k,
      s_bits_sum, Nat.mod_eq_of_lt (ZMod.val_lt (u i)), ZMod.natCast_zmod_val]
  · intro p
    simp only [bitDecomp]
    split_ifs <;> simp

lemma s_trapdoor_preimage {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H Hinv : Matrix (Fin n) (Fin n) (Zq k))
    (hH : H * Hinv = 1) (u : Fin n → Zq k) :
    trapA Abar R H *ᵥ castVec k (trapPreimage R Hinv u) = u ∧
      (∀ i, |trapPreimage R Hinv u (Sum.inl i)| ≤ ∑ p, |R i p|) ∧
      (∀ p, trapPreimage R Hinv u (Sum.inr p) = 0 ∨
        trapPreimage R Hinv u (Sum.inr p) = 1) := by
  obtain ⟨hb1, hb2⟩ := s_gadget_bitDecomp (Hinv *ᵥ u)
  refine ⟨?_, ?_, ?_⟩
  · rw [trapPreimage, s_castVec_mulVec, Matrix.mulVec_mulVec, s_trapdoor_identity,
      ← Matrix.mulVec_mulVec, hb1, Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
  · intro i
    have : trapPreimage R Hinv u (Sum.inl i) = ∑ p, R i p * bitDecomp (Hinv *ᵥ u) p := by
      simp [trapPreimage, trapT, Matrix.mulVec, dotProduct]
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rcases hb2 p with h | h <;> simp [h]
  · intro p
    have : trapPreimage R Hinv u (Sum.inr p) = bitDecomp (Hinv *ᵥ u) p := by
      simp [trapPreimage, trapT, Matrix.fromRows_mulVec]
    rw [this]; exact hb2 p

lemma s_two_ne_zero {k : ℕ} (hk : 2 ≤ k) : (2 : Zq k) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod (2 ^ k)) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

lemma s_trapdoor_short_kernel {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H : Matrix (Fin n) (Fin n) (Zq k))
    (i : Fin n) (j : ℕ) (hj : j + 1 < k) :
    trapA Abar R H *ᵥ castVec k (trapKer R i j hj) = 0 ∧
      castVec k (trapKer R i j hj) ≠ 0 ∧
      (∀ a, |trapKer R i j hj (Sum.inl a)| ≤
        2 * |R a (i, ⟨j, by omega⟩)| + |R a (i, ⟨j + 1, hj⟩)|) ∧
      (∀ p, |trapKer R i j hj (Sum.inr p)| ≤ 2) := by
  have hinr : ∀ p, trapKer R i j hj (Sum.inr p) = kerG i j hj p := by
    intro p; simp [trapKer, trapT, Matrix.fromRows_mulVec]
  have hinl : ∀ a, trapKer R i j hj (Sum.inl a) =
      2 * R a (i, ⟨j, by omega⟩) - R a (i, ⟨j + 1, hj⟩) := by
    intro a
    simp [trapKer, trapT, Matrix.mulVec, dotProduct, kerG, mul_sub,
      Finset.sum_sub_distrib, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hG : G n k *ᵥ castVec k (kerG i j hj) = 0 := by
      ext i'
      rw [s_G_mulVec]
      have : ∀ x : Fin k, (2 : Zq k) ^ (x : ℕ) * castVec k (kerG i j hj) (i', x) =
          (if x = ⟨j, by omega⟩ then (if i' = i then (2 : Zq k) ^ j * 2 else 0) else 0) -
          (if x = ⟨j + 1, hj⟩ then (if i' = i then (2 : Zq k) ^ (j + 1) else 0) else 0) := by
        intro x
        simp only [castVec, kerG, Prod.mk.injEq]
        by_cases h1 : i' = i <;> by_cases h2 : x = ⟨j, by omega⟩ <;>
          by_cases h3 : x = ⟨j + 1, hj⟩ <;> simp [h1, h2, h3]
      rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_sub_distrib]
      simp [pow_succ]
    rw [trapKer, s_castVec_mulVec, Matrix.mulVec_mulVec, s_trapdoor_identity,
      ← Matrix.mulVec_mulVec, hG, Matrix.mulVec_zero]
  · intro h
    have h1 := congrFun h (Sum.inr (i, ⟨j, by omega⟩))
    simp only [castVec, hinr, kerG, Pi.zero_apply] at h1
    have hne : ¬ ((i, (⟨j, by omega⟩ : Fin k)) = (i, (⟨j + 1, hj⟩ : Fin k))) := by
      simp [Fin.ext_iff]
    simp [hne] at h1
    exact s_two_ne_zero (by omega) h1
  · intro a
    rw [hinl]
    calc |2 * R a (i, ⟨j, by omega⟩) - R a (i, ⟨j + 1, hj⟩)|
        ≤ |2 * R a (i, ⟨j, by omega⟩)| + |R a (i, ⟨j + 1, hj⟩)| := abs_sub _ _
      _ = _ := by rw [abs_mul]; simp
  · intro p
    rw [hinr]
    simp only [kerG]
    split_ifs <;> simp

end CityGadget

namespace CityGadget

open Matrix

/-- threshold test on `2^(k-1)·β + ε` -/
lemma s_isHigh {k : ℕ} (hk : 0 < k) (β : ℕ) (hβ : β < 2) (e : Zq k)
    (he : 4 * e.valMinAbs.natAbs < 2 ^ k) :
    isHigh k (((2 ^ (k - 1) * β : ℕ) : Zq k) + e) = decide (β = 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set ε := e.valMinAbs with hε
  have hQ : (2 : ℤ) ^ (k' + 1) = 2 * 2 ^ k' := by ring
  have hQn : (2 : ℕ) ^ (k' + 1) = 2 * 2 ^ k' := by ring
  have hpos : (0 : ℤ) < 2 ^ k' := by positivity
  have habs : 4 * |ε| < 2 * 2 ^ k' := by
    have : ((4 * ε.natAbs : ℕ) : ℤ) < ((2 ^ (k' + 1) : ℕ) : ℤ) := by exact_mod_cast he
    rw [hQn] at this
    push_cast at this
    simpa [Int.natCast_natAbs] using this
  have hx : ((2 ^ (k' + 1 - 1) * β : ℕ) : Zq (k' + 1)) + e
      = (((2 ^ k' * β + ε : ℤ)) : Zq (k' + 1)) := by
    simp [hε, ZMod.coe_valMinAbs]
  rw [hx]
  have hval := ZMod.val_intCast (n := 2 ^ (k' + 1)) (2 ^ k' * (β : ℤ) + ε)
  rw [show ((2 ^ (k' + 1) : ℕ) : ℤ) = 2 * 2 ^ k' by push_cast; ring] at hval
  have hεb := abs_lt.mp (show |ε| < 2 ^ k' by omega)
  have hεb2 : -(2 ^ k') < 2 * ε ∧ 2 * ε < 2 ^ k' := by
    constructor <;> [have := neg_abs_le ε; have := le_abs_self ε] <;> omega
  unfold isHigh
  have key : ∀ v : ℕ, (v : ℤ) = (2 ^ k' * (β : ℤ) + ε) % (2 * 2 ^ k') →
      ((2 ^ (k' + 1) ≤ 4 * v ∧ 4 * v < 3 * 2 ^ (k' + 1)) ↔ β = 1) := by
    intro v hv
    have hvz : ((2 : ℤ) * 2 ^ k' ≤ 4 * v ∧ 4 * (v : ℤ) < 3 * (2 * 2 ^ k')) ↔ β = 1 := by
      interval_cases β
      · simp only [Nat.cast_zero, mul_zero, zero_add] at hv
        by_cases h0 : 0 ≤ ε
        · rw [Int.emod_eq_of_lt h0 (by omega)] at hv
          constructor
          · rintro ⟨h1, -⟩; omega
          · intro h; omega
        · have : ε % (2 * 2 ^ k') = ε + 2 * 2 ^ k' := by
            rw [← Int.add_mul_emod_self_left ε (2 * 2 ^ k') 1, mul_one]
            exact Int.emod_eq_of_lt (by omega) (by omega)
          rw [this] at hv
          constructor
          · rintro ⟨-, h2⟩; omega
          · intro h; omega
      · simp only [Nat.cast_one, mul_one] at hv
        rw [Int.emod_eq_of_lt (by omega) (by omega)] at hv
        constructor
        · intro _; rfl
        · intro _; constructor <;> omega
    have e1 : (2 ^ (k' + 1) ≤ 4 * v) ↔ (2 : ℤ) * 2 ^ k' ≤ 4 * v := by
      rw [← hQ]; norm_cast
    have e2 : (4 * v < 3 * 2 ^ (k' + 1)) ↔ 4 * (v : ℤ) < 3 * (2 * 2 ^ k') := by
      rw [← hQ]; norm_cast
    rw [e1, e2]; exact hvz
  exact decide_eq_decide.mpr (key _ hval)

lemma s_decPartial {k : ℕ} (s : Zq k) (c e : Fin k → Zq k)
    (hc : ∀ j : Fin k, c j = (2 : Zq k) ^ (j : ℕ) * s + e j)
    (he : ∀ j, 4 * (e j).valMinAbs.natAbs < 2 ^ k) :
    ∀ t : ℕ, t ≤ k → decPartial c t = s.val % 2 ^ t
  | 0, _ => by simp [decPartial, Nat.mod_one]
  | t + 1, ht => by
    have ih := s_decPartial s c e hc he t (by omega)
    have htk : t < k := by omega
    rw [decPartial]
    simp only [ih, htk, dite_true]
    rw [Nat.mod_pow_succ]
    congr 1
    congr 1
    set m := s.val / 2 ^ t with hm
    have hs : s = ((2 ^ t * m + s.val % 2 ^ t : ℕ) : Zq k) := by
      rw [hm, Nat.div_add_mod, ZMod.natCast_zmod_val]
    have hpow : (2 : ℕ) ^ (k - 1 - t) * 2 ^ t = 2 ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hk2 : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have hx : c ⟨k - 1 - t, by omega⟩ - (2 : Zq k) ^ (k - 1 - t) * ((s.val % 2 ^ t : ℕ) : Zq k)
        = ((2 ^ (k - 1) * (m % 2) : ℕ) : Zq k) + e ⟨k - 1 - t, by omega⟩ := by
      rw [hc]
      simp only
      have h1 : (2 : Zq k) ^ (k - 1 - t) * s - (2 : Zq k) ^ (k - 1 - t) * ((s.val % 2 ^ t : ℕ) : Zq k)
          = ((2 ^ (k - 1) * (m % 2) : ℕ) : Zq k) := by
        have : (2 : Zq k) ^ (k - 1 - t) * s - (2 : Zq k) ^ (k - 1 - t) * ((s.val % 2 ^ t : ℕ) : Zq k)
            = ((2 ^ (k - 1 - t) * 2 ^ t * m : ℕ) : Zq k) := by
          have key : ∀ r : ℕ, s = ((2 ^ t * m + r : ℕ) : Zq k) →
              (2 : Zq k) ^ (k - 1 - t) * s - (2 : Zq k) ^ (k - 1 - t) * ((r : ℕ) : Zq k)
                = ((2 ^ (k - 1 - t) * 2 ^ t * m : ℕ) : Zq k) := by
            intro r hr; rw [hr]; push_cast; ring
          exact key _ hs
        rw [this, hpow]
        have h2 : 2 ^ (k - 1) * m = 2 ^ (k - 1) * (m % 2) + 2 ^ k * (m / 2) := by
          rw [hk2, mul_assoc, ← mul_add, Nat.mod_add_div]
        rw [h2, Nat.cast_add, Nat.cast_mul (2 ^ k), ZMod.natCast_self, zero_mul, add_zero]
      rw [← h1]; ring
    rw [hx, s_isHigh (by omega) (m % 2) (Nat.mod_lt _ (by norm_num)) _ (he _)]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]

lemma s_vecMul_G {n k : ℕ} (s : Fin n → Zq k) (i : Fin n) (j : Fin k) :
    (s ᵥ* G n k) (i, j) = (2 : Zq k) ^ (j : ℕ) * s i := by
  simp [Matrix.vecMul, dotProduct, G, gvec, mul_comm]

lemma s_gadget_decode {n k : ℕ} (s : Fin n → Zq k) (e : Fin n × Fin k → Zq k)
    (he : ∀ p, 4 * (e p).valMinAbs.natAbs < 2 ^ k) :
    gDecode (s ᵥ* G n k + e) = s := by
  ext i
  unfold gDecode
  rw [s_decPartial (s i) _ (fun j => e (i, j)) (fun j => by simp [s_vecMul_G])
    (fun j => he (i, j)) k le_rfl, Nat.mod_eq_of_lt (ZMod.val_lt (s i)), ZMod.natCast_zmod_val]

lemma s_valMinAbs_le {k : ℕ} (z : ℤ) (hz : 4 * z.natAbs < 2 ^ k) :
    ((z : Zq k)).valMinAbs = z := by
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have : ((4 * z.natAbs : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hz
  push_cast at this
  have h1 := neg_abs_le z
  have h2 := le_abs_self z
  rw [Set.mem_Ioc]; push_cast
  constructor <;> omega

lemma s_trapdoor_invert_lwe {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H Hinv : Matrix (Fin n) (Fin n) (Zq k))
    (hH : H * Hinv = 1) (w B : ℕ)
    (hR : ∀ p, ∑ i, (R i p).natAbs ≤ w)
    (s : Fin n → Zq k) (e : Fin mbar ⊕ (Fin n × Fin k) → Zq k)
    (he : ∀ c, (e c).valMinAbs.natAbs ≤ B)
    (hq : 4 * ((w + 1) * B) < 2 ^ k) :
    trapInvert R Hinv (s ᵥ* trapA Abar R H + e) = s := by
  unfold trapInvert
  rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, s_trapdoor_identity, ← Matrix.vecMul_vecMul]
  rw [s_gadget_decode, Matrix.vecMul_vecMul, hH, Matrix.vecMul_one]
  intro p
  set z : ℤ := ∑ i, (e (Sum.inl i)).valMinAbs * R i p + (e (Sum.inr p)).valMinAbs with hz
  have hcast : (e ᵥ* castMat k (trapT R)) p = (z : Zq k) := by
    rw [s_castMat_trapT]
    simp [Matrix.vecMul, dotProduct, hz, castMat, Matrix.one_apply, ZMod.coe_valMinAbs]
  have hzb : z.natAbs ≤ (w + 1) * B := by
    have h1 : (∑ i, (e (Sum.inl i)).valMinAbs * R i p).natAbs ≤ B * w := by
      calc (∑ i, (e (Sum.inl i)).valMinAbs * R i p).natAbs
          ≤ ∑ i, ((e (Sum.inl i)).valMinAbs * R i p).natAbs := by
            have := Finset.abs_sum_le_sum_abs (fun i => (e (Sum.inl i)).valMinAbs * R i p)
              Finset.univ
            zify; simpa using this
        _ ≤ ∑ i, B * (R i p).natAbs := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul_right _ (he _)
        _ = B * ∑ i, (R i p).natAbs := by rw [Finset.mul_sum]
        _ ≤ B * w := Nat.mul_le_mul_left _ (hR p)
    calc z.natAbs ≤ (∑ i, (e (Sum.inl i)).valMinAbs * R i p).natAbs
          + (e (Sum.inr p)).valMinAbs.natAbs := Int.natAbs_add_le _ _
      _ ≤ B * w + B := Nat.add_le_add h1 (he _)
      _ = (w + 1) * B := by ring
  rw [hcast, s_valMinAbs_le z (by omega)]
  omega

end CityGadget

open CityGadget Matrix in
theorem solution {n k mbar : ℕ} (Abar : Matrix (Fin n) (Fin mbar) (Zq k))
    (R : Matrix (Fin mbar) (Fin n × Fin k) ℤ) (H Hinv : Matrix (Fin n) (Fin n) (Zq k))
    (hH : H * Hinv = 1) (w B : ℕ)
    (hR : ∀ p, ∑ i, (R i p).natAbs ≤ w)
    (s : Fin n → Zq k) (e : Fin mbar ⊕ (Fin n × Fin k) → Zq k)
    (he : ∀ c, (e c).valMinAbs.natAbs ≤ B)
    (hq : 4 * ((w + 1) * B) < 2 ^ k) :
    trapInvert R Hinv (s ᵥ* trapA Abar R H + e) = s :=
  CityGadget.s_trapdoor_invert_lwe Abar R H Hinv hH w B hR s e he hq
