-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.hopf_row_tv_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:31:42.570566+00:00
-- url     : https://prove2.me/submissions/2e21fb79-f198-4a56-a5ab-bf998791b9f0

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_b4.hex_33.Thm_HypercubeBirkhoffGapV3_birkhoff_hopf_quadratic_core
import Theorems.hex_a3.hex_3d.Thm_HypercubeBirkhoffGapV3_sumFin_add
import Theorems.hex_22.hex_15.Thm_HypercubeBirkhoffGapV3_sumFin_double_factor
import Theorems.hex_0c.hex_8d.Thm_HypercubeBirkhoffGapV3_sumFin_le_sumFin
import Theorems.hex_15.hex_a4.Thm_HypercubeBirkhoffGapV3_sumFin_lt_sumFin
import Theorems.hex_db.hex_af.Thm_HypercubeBirkhoffGapV3_sumFin_nonneg
import Theorems.hex_d1.hex_f5.Thm_HypercubeBirkhoffGapV3_sumFin_scale

open HypercubeBirkhoffGapV3

theorem solution
    (P : Nat → Nat → Int) (N r s : Nat) (R kn kd : Int)
    (hR : 0 < R) (hkd : 0 < kd) (hk : kd ≤ kn)
    (hpos : ∀ i j, j < N → 0 ≤ P i j)
    (hsumR : sumFin (fun j => P r j) N = R)
    (hsumS : sumFin (fun j => P s j) N = R)
    (hcr : ∀ j k, j < N → k < N → kd * kd * P r j * P s k ≤ kn * kn * P r k * P s j) :
    let x := posPartSum P N r s
    let y := posPartSumOther P N r s
    (kn + kd) * (x - y) ≤ (kn - kd) * R ∧
    ((∃ j0 k0, j0 < N ∧ k0 < N ∧ P s j0 ≤ P r j0 ∧ P r k0 < P s k0 ∧
        kd * kd * P r j0 * P s k0 < kn * kn * P r k0 * P s j0) →
      (kn + kd) * (x - y) < (kn - kd) * R) := by
  intro x y
  have hpartR : x + negPartSum P N r s = R := by
    rw [← hsumR]
    unfold x posPartSum negPartSum
    rw [← sumFin_add]
    have hfun : (fun j => (if P s j ≤ P r j then P r j else 0) + (if P s j ≤ P r j then 0 else P r j)) =
        (fun j => P r j) := by
      funext j; by_cases h : P s j ≤ P r j <;> simp [h]
    rw [hfun]
  have hpartS : y + negPartSumOther P N r s = R := by
    rw [← hsumS]
    unfold y posPartSumOther negPartSumOther
    rw [← sumFin_add]
    have hfun : (fun j => (if P s j ≤ P r j then P s j else 0) + (if P s j ≤ P r j then 0 else P s j)) =
        (fun j => P s j) := by
      funext j; by_cases h : P s j ≤ P r j <;> simp [h]
    rw [hfun]
  have hy0 : 0 ≤ y := sumFin_nonneg _ N (fun j hj => by
    by_cases h : P s j ≤ P r j
    · simp only [h, ↓reduceIte]; exact hpos s j hj
    · simp only [h, ↓reduceIte]; omega)
  have hyx : y ≤ x := sumFin_le_sumFin _ _ N (fun j _ => by
    by_cases h : P s j ≤ P r j <;> simp [h])
  have hnegR_nn : 0 ≤ negPartSum P N r s := sumFin_nonneg _ N (fun j hj => by
    by_cases h : P s j ≤ P r j
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; exact hpos r j hj)
  have hxR : x ≤ R := by omega
  have hRx : R - x = negPartSum P N r s := by omega
  have hRy : R - y = negPartSumOther P N r s := by omega
  -- Sum the cross-ratio inequality over all (j, k) in S_+ × S_-
  let fL : Nat → Nat → Int := fun j k =>
    (if P s j ≤ P r j then P r j else 0) * (if P s k ≤ P r k then 0 else P s k)
  let fR : Nat → Nat → Int := fun j k =>
    (if P s j ≤ P r j then P s j else 0) * (if P s k ≤ P r k then 0 else P r k)
  have hprodL : sumFin (fun j => sumFin (fun k => fL j k) N) N = x * (R - y) := by
    rw [hRy]; exact sumFin_double_factor _ _ N
  have hprodR : sumFin (fun j => sumFin (fun k => fR j k) N) N = y * (R - x) := by
    rw [hRx]; exact sumFin_double_factor _ _ N
  have hpair_le : ∀ j k, j < N → k < N → kd * kd * fL j k ≤ kn * kn * fR j k := by
    intro j k hj hk'
    dsimp only [fL, fR]
    by_cases h1 : P s j ≤ P r j
    · by_cases h2 : P s k ≤ P r k
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        have h := hcr j k hj hk'
        have e1 : kd * kd * (P r j * P s k) = kd * kd * P r j * P s k := by grind
        have e2 : kn * kn * (P s j * P r k) = kn * kn * P r k * P s j := by grind
        omega
    · simp [h1]
  have hsum_le : kd * kd * x * (R - y) ≤ kn * kn * (R - x) * y := by
    have hle := sumFin_le_sumFin
      (fun j => sumFin (fun k => kd * kd * fL j k) N)
      (fun j => sumFin (fun k => kn * kn * fR j k) N) N
      (fun j hj => sumFin_le_sumFin _ _ N (fun k hk' => hpair_le j k hj hk'))
    have hs1 : sumFin (fun j => sumFin (fun k => kd * kd * fL j k) N) N = kd * kd * (x * (R - y)) := by
      have : (fun j => sumFin (fun k => kd * kd * fL j k) N) = (fun j => kd * kd * sumFin (fun k => fL j k) N) :=
        funext (fun j => sumFin_scale (kd * kd) (fL j) N)
      rw [this, sumFin_scale, hprodL]
    have hs2 : sumFin (fun j => sumFin (fun k => kn * kn * fR j k) N) N = kn * kn * (y * (R - x)) := by
      have : (fun j => sumFin (fun k => kn * kn * fR j k) N) = (fun j => kn * kn * sumFin (fun k => fR j k) N) :=
        funext (fun j => sumFin_scale (kn * kn) (fR j) N)
      rw [this, sumFin_scale, hprodR]
    rw [hs1, hs2] at hle
    have e1 : kd * kd * x * (R - y) = kd * kd * (x * (R - y)) := by grind
    have e2 : kn * kn * (R - x) * y = kn * kn * (y * (R - x)) := by grind
    omega
  have ⟨_, hcore_le, hcore_lt⟩ := birkhoff_hopf_quadratic_core kn kd R x y hkd hk hR hy0 hyx hxR
  refine ⟨hcore_le hsum_le, ?_⟩
  rintro ⟨j0, k0, hj0, hk0, hSplus, hSminus, hstrict⟩
  have hsum_lt : kd * kd * x * (R - y) < kn * kn * (R - x) * y := by
    have hnot_k0 : ¬ (P s k0 ≤ P r k0) := by omega
    have hpair_lt : kd * kd * fL j0 k0 < kn * kn * fR j0 k0 := by
      dsimp only [fL, fR]
      simp only [hSplus, hnot_k0, ↓reduceIte]
      have e1 : kd * kd * (P r j0 * P s k0) = kd * kd * P r j0 * P s k0 := by grind
      have e2 : kn * kn * (P s j0 * P r k0) = kn * kn * P r k0 * P s j0 := by grind
      omega
    have hinner_lt : sumFin (fun k => kd * kd * fL j0 k) N < sumFin (fun k => kn * kn * fR j0 k) N :=
      sumFin_lt_sumFin _ _ N k0 hk0 (fun k hk' => hpair_le j0 k hj0 hk') hpair_lt
    have hlt := sumFin_lt_sumFin
      (fun j => sumFin (fun k => kd * kd * fL j k) N)
      (fun j => sumFin (fun k => kn * kn * fR j k) N) N j0 hj0
      (fun j hj => sumFin_le_sumFin _ _ N (fun k hk' => hpair_le j k hj hk'))
      hinner_lt
    have hs1 : sumFin (fun j => sumFin (fun k => kd * kd * fL j k) N) N = kd * kd * (x * (R - y)) := by
      have : (fun j => sumFin (fun k => kd * kd * fL j k) N) = (fun j => kd * kd * sumFin (fun k => fL j k) N) :=
        funext (fun j => sumFin_scale (kd * kd) (fL j) N)
      rw [this, sumFin_scale, hprodL]
    have hs2 : sumFin (fun j => sumFin (fun k => kn * kn * fR j k) N) N = kn * kn * (y * (R - x)) := by
      have : (fun j => sumFin (fun k => kn * kn * fR j k) N) = (fun j => kn * kn * sumFin (fun k => fR j k) N) :=
        funext (fun j => sumFin_scale (kn * kn) (fR j) N)
      rw [this, sumFin_scale, hprodR]
    rw [hs1, hs2] at hlt
    have e1 : kd * kd * x * (R - y) = kd * kd * (x * (R - y)) := by grind
    have e2 : kn * kn * (R - x) * y = kn * kn * (y * (R - x)) := by grind
    omega
  exact hcore_lt hsum_lt
