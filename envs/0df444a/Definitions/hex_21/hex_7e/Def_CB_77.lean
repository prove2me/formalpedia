-- Prove2me | Definitions.hex_21.hex_7e.Def_CB_77
-- name    : CB_77
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:29:23.019076+00:00
-- url     : https://prove2.me/theorems/217ef50d-2ff5-5451-99d6-07df5af28437
-- title:
--   Coordinating Boundaries library, part 77
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.CC.Prob3` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_75`, `Definitions.Def_CB_76`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_8c.hex_a3.Def_CB_75
import Definitions.hex_32.hex_22.Def_CB_76

section
open Classical
namespace CoordBoundaries.Throughput.CC
open Alg Smp
def Ev (k r n : ℕ) (A : List ℕ) (l : List ℕ) : Prop :=
  ∃ ℓ < r, (A.map (colr k (colsOf l n ℓ))).Nodup ∧ ∀ j ∈ A, colr k (colsOf l n ℓ) j < k
def Phi (r n k : ℕ) : (Fin r → Fin n → Fin k) ≃ (Fin (r * n) → Fin k) :=
  (Equiv.curry (Fin r) (Fin n) (Fin k)).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))
theorem Phi_apply (r n k : ℕ) (d : Fin r → Fin n → Fin k) (ℓ : Fin r) (j : Fin n) (h : ℓ * n + j < r * n) :
    Phi r n k d ⟨ℓ * n + j, h⟩ = d ℓ j := by
  have he : finProdFinEquiv (ℓ, j) = (⟨ℓ * n + j, h⟩ : Fin (r * n)) := by
    apply Fin.ext; rw [finProdFinEquiv_apply_val]; simp only; ring
  simp only [Phi, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
  rw [← he, Equiv.symm_apply_apply]
  rfl
theorem colsOf_getD (r n k : ℕ) (c : Fin (r * n) → Fin k) (ℓ : ℕ) (hℓ : ℓ < r) (j : ℕ) (hj : j < n) :
    (colsOf (List.ofFn (fun i => (c i : ℕ))) n ℓ).getD j 0 =
      (c ⟨ℓ * n + j, by nlinarith⟩ : ℕ) := by
  have hlt : ℓ * n + j < r * n := by nlinarith
  unfold colsOf
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp [List.getElem_take, List.getElem_drop]
theorem Ev_Phi (r n k : ℕ) (A : List ℕ) (hAn : ∀ j ∈ A, j < n) (d : Fin r → Fin n → Fin k) :
    Ev k r n A (List.ofFn (fun i => (Phi r n k d i : ℕ))) ↔ ∃ ℓ : Fin r, (A.map (gF (d ℓ))).Nodup := by
  have key : ∀ ℓ : Fin r, ∀ j ∈ A, colr k (colsOf (List.ofFn (fun i => (Phi r n k d i : ℕ))) n ℓ) j =
      gF (d ℓ) j := by
    intro ℓ j hj
    have hjn := hAn j hj
    unfold colr
    rw [colsOf_getD r n k _ ℓ ℓ.2 j hjn, Phi_apply r n k d ℓ ⟨j, hjn⟩]
    simp [gF, hjn, (d ℓ ⟨j, hjn⟩).2.le]
  have hlt : ∀ ℓ : Fin r, ∀ j ∈ A, colr k (colsOf (List.ofFn (fun i => (Phi r n k d i : ℕ))) n ℓ) j < k := by
    intro ℓ j hj; rw [key ℓ j hj]; simp [gF, hAn j hj]
  unfold Ev
  constructor
  · rintro ⟨ℓ, hℓ, hnd, -⟩
    refine ⟨⟨ℓ, hℓ⟩, ?_⟩
    rw [List.map_congr_left (fun j hj => (key ⟨ℓ, hℓ⟩ j hj).symm)]; exact hnd
  · rintro ⟨ℓ, hnd⟩
    refine ⟨ℓ, ℓ.2, ?_, hlt ℓ⟩
    rw [List.map_congr_left (fun j hj => key ℓ j hj)]; exact hnd
theorem prob_good (n k r : ℕ) (hk : 1 ≤ k) (A : List ℕ) (hA : A.Nodup) (hAn : ∀ j ∈ A, j < n)
    (hsk : A.length ≤ k) :
    (A.length : ℝ) * (1 - (1 - 1 / 3 ^ k) ^ r) ≤
      idealSeq (wtC k) (fun l => if Ev k r n A l then (A.length : ℝ) else 0) (r * n) [] := by
  rw [idealSeq_unif k hk]
  simp only [List.nil_append]
  rw [← (Phi r n k).sum_comp]
  set N := ((Finset.univ.filter (fun f : Fin n → Fin k => (A.map (gF f)).Nodup)).card : ℝ) with hN
  set s := (A.length : ℝ)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hind : ∀ d : Fin r → Fin n → Fin k,
      (if Ev k r n A (List.ofFn (fun i => (Phi r n k d i : ℕ))) then s else 0) =
        s - s * ∏ ℓ, (if (A.map (gF (d ℓ))).Nodup then (0 : ℝ) else 1) := by
    intro d
    rw [if_congr (Ev_Phi r n k A hAn d) rfl rfl]
    by_cases h : ∃ ℓ : Fin r, (A.map (gF (d ℓ))).Nodup
    · rw [if_pos h]
      obtain ⟨ℓ, hℓ⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp [hℓ])]; ring
    · rw [if_neg h]
      push Not at h
      rw [Finset.prod_eq_one (fun ℓ _ => by simp [h ℓ])]; ring
  simp only [hind]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hprod : ∑ d : Fin r → Fin n → Fin k, ∏ ℓ, (if (A.map (gF (d ℓ))).Nodup then (0 : ℝ) else 1) =
      (∑ f : Fin n → Fin k, (if (A.map (gF f)).Nodup then (0 : ℝ) else 1)) ^ r := by
    rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hsumf : (∑ f : Fin n → Fin k, (if (A.map (gF f)).Nodup then (0 : ℝ) else 1)) = (k : ℝ) ^ n - N := by
    have h1 : (∑ f : Fin n → Fin k, (if (A.map (gF f)).Nodup then (0 : ℝ) else 1)) +
        ∑ f : Fin n → Fin k, (if (A.map (gF f)).Nodup then (1 : ℝ) else 0) = (k : ℝ) ^ n := by
      rw [← Finset.sum_add_distrib]
      simp only [show ∀ f : Fin n → Fin k, ((if (A.map (gF f)).Nodup then (0 : ℝ) else 1) +
        (if (A.map (gF f)).Nodup then (1 : ℝ) else 0)) = 1 from fun f => by split_ifs <;> ring]
      simp [Finset.card_univ, Fintype.card_fun]
    have h2 : ∑ f : Fin n → Fin k, (if (A.map (gF f)).Nodup then (1 : ℝ) else 0) = N := by
      rw [Finset.sum_boole]
    linarith
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hprod, hsumf]
  have hcard : ((Fintype.card (Fin r → Fin n → Fin k) : ℕ) : ℝ) = ((k : ℝ) ^ n) ^ r := by
    simp [Fintype.card_fun, ← pow_mul, mul_comm]
  rw [hcard, show (k : ℝ) ^ (r * n) = ((k : ℝ) ^ n) ^ r by rw [← pow_mul, mul_comm]]
  have hkn : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hNle : N ≤ (k : ℝ) ^ n := by
    have : (Finset.univ.filter (fun f : Fin n → Fin k => (A.map (gF f)).Nodup)).card ≤ k ^ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n → Fin k)).card := Finset.card_filter_le _ _
        _ = k ^ n := by simp [Finset.card_univ, Fintype.card_fun]
    rw [hN]; exact_mod_cast this
  have hcnt := count_inj n k hk A hA hAn hsk
  rw [← hN] at hcnt
  set x := ((k : ℝ) ^ n - N) / (k : ℝ) ^ n with hx
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hkn.le
  have hx1 : x ≤ 1 - 1 / 3 ^ k := by
    rw [hx, div_le_iff₀ hkn]
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    have : (k : ℝ) ^ n / 3 ^ k ≤ N := by rw [div_le_iff₀ h3]; linarith
    have : (1 - 1 / 3 ^ k) * (k : ℝ) ^ n = (k : ℝ) ^ n - (k : ℝ) ^ n / 3 ^ k := by ring
    linarith
  have hpow : x ^ r ≤ (1 - 1 / 3 ^ k) ^ r := pow_le_pow_left₀ hx0 hx1 r
  have hrw : (((k : ℝ) ^ n) ^ r * s - s * ((k : ℝ) ^ n - N) ^ r) / ((k : ℝ) ^ n) ^ r = s * (1 - x ^ r) := by
    rw [hx, div_pow]; field_simp
  rw [hrw]
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  nlinarith
end CoordBoundaries.Throughput.CC
end


