-- Prove2me | solution 1 for NSWUGHard.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:51.159244+00:00
-- url     : https://prove2.me/submissions/5e71ffa3-7716-465f-81e7-5e92fcf757a1

import Mathlib
import Definitions.hex_77.hex_d7.Def_NSWUGHard_Eta
import Definitions.hex_33.hex_eb.Def_NSWUGHard_Family1
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence
import Theorems.hex_7d.hex_4b.Thm_NSWUGHard_DT_completeness
import Theorems.hex_66.hex_89.Thm_NSWUGHard_MS_mossel_lower

noncomputable section
open Classical

namespace NSWUGHard.DT34

open NSWUGHard

def P (w : Fin 4 → Fin 3) : Prop := w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1

instance : DecidablePred P := fun w => by unfold P; infer_instance

lemma sum_eta (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, eta w = ((s.filter P).card : ℝ) / 9 := by
  unfold eta
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [div_eq_mul_one_div]
  have : s.filter (fun w : Fin 4 → Fin 3 => w 2 = w 0 + w 1 ∧ w 3 = w 0 + 2 * w 1) = s.filter P := by
    ext w; simp [P]
  rw [this]; ring

lemma card_pair : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).filter P).card = 1 := by
  decide

lemma card_single : ∀ (i : Fin 4) (j : Fin 3),
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).filter P).card = 3 := by
  decide

lemma card_univ : ((Finset.univ : Finset (Fin 4 → Fin 3)).filter P).card = 9 := by decide

lemma card_zero :
    ((Finset.univ.filter (fun w : Fin 4 → Fin 3 => ∃ t, w t = 0)).filter P).card = 9 := by decide



lemma card_pair_all : ∀ (i₁ i₂ : Fin 4), i₁ ≠ i₂ → ∀ (j₁ j₂ : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i₁ = j₁ ∧ w i₂ = j₂)).card = 9 := by
  decide

lemma card_single_all : ∀ (i : Fin 4) (j : Fin 3),
    (Finset.univ.filter (fun w : Fin 4 → Fin 3 => w i = j)).card = 27 := by
  decide

lemma sum_etaPrime (ε : ℝ) (s : Finset (Fin 4 → Fin 3)) :
    ∑ w ∈ s, etaPrime ε w = (1 - ε) * (((s.filter P).card : ℝ) / 9) + ε * ((s.card : ℝ) / 81) := by
  unfold etaPrime mu4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_eta]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

lemma eta_nonneg (w : Fin 4 → Fin 3) : 0 ≤ eta w := by unfold eta; split_ifs <;> norm_num



lemma etaPrime_nonneg (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (w : Fin 4 → Fin 3) : 0 ≤ etaPrime ε w := by
  unfold etaPrime mu4
  have := eta_nonneg w
  nlinarith

lemma etaPrime_sum (ε : ℝ) : ∑ w, etaPrime ε w = 1 := by
  rw [sum_etaPrime, card_univ]; simp [Finset.card_univ]

lemma pEps_nonneg (R : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (x : Fin 4 → Fin R → Fin 3) :
    0 ≤ pEps R ε x := by
  unfold pEps; exact Finset.prod_nonneg fun i _ => etaPrime_nonneg ε hε0 hε1 _

lemma pEps_sum (R : ℕ) (ε : ℝ) : ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x = 1 := by
  unfold pEps
  rw [← (Equiv.piComm (fun (_ : Fin 4) (_ : Fin R) => Fin 3)).symm.sum_comp]
  have : ∀ W : Fin R → Fin 4 → Fin 3,
      (∏ i : Fin R, etaPrime ε (fun t => (Equiv.piComm (fun (_ : Fin 4) (_ : Fin R) => Fin 3)).symm W t i))
        = ∏ i : Fin R, etaPrime ε (W i) := fun W => rfl
  simp only [this]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (w : Fin 4 → Fin 3) => etaPrime ε w)]
  simp [etaPrime_sum]

end NSWUGHard.DT34

open NSWUGHard NSWUGHard.DT34 in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ R : ℕ, 0 < R → ∀ X : Allocation (Agent1 R) (Good1 R),
        (largeRecipients X).card = 2 * 3 ^ (R - 1) →
        ∀ i : Fin R, (∀ x, fX X x = if 0 < x i then 1 else 0) →
        ∃ X' : Allocation (Agent1 R) (Good1 R), fX X' = fX X ∧
          ∀ u, u ∉ largeRecipients X →
            (1 - ε) / (3 : ℝ) ^ (R - 1) ≤ bundleValue (fam1Val R ε) X' u) ∧
    (∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ R : ℕ, 0 < R → ∀ X : Allocation (Agent1 R) (Good1 R),
        (largeRecipients X).card = 2 * 3 ^ (R - 1) →
        (∀ i : Fin R, degInfluence (q := 2) (fX X) d i ≤ τ) →
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipients X),
            bundleValue (fam1Val R ε) X u ≤ 65 / 81 + ε) := by
  refine ⟨NSWUGHard.DT.completeness ε hε0 hε1, ?_⟩
  obtain ⟨d, hd, τ, hτ, hM⟩ := NSWUGHard.MS.mossel_lower ε hε0 hε1
  refine ⟨d, hd, τ, hτ, fun R hR X hcard hinf => ?_⟩
  have hf01 : ∀ x, 0 ≤ fX X x ∧ fX X x ≤ 1 := fun x => by
    unfold fX; split_ifs <;> norm_num
  have hmean : cubeExp (q := 2) (fX X) = 2 / 3 := by
    unfold cubeExp
    have hs : ∑ x, fX X x = ((largeRecipients X).card : ℝ) := by
      unfold fX; rw [Finset.sum_ite_mem]; simp
    have hc : (Fintype.card (Cube 2 R) : ℝ) = 3 ^ R := by
      simp [Cube]
    rw [hs, hc, hcard]
    obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
    simp [pow_succ]; field_simp
  have hMR := hM R (fX X) hf01 hinf
  rw [hmean] at hMR
  -- bound the sum
  have key : ∑ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipients X),
      bundleValue (fam1Val R ε) X u ≤
      ∑ t : Fin 4 → Agent1 R, pEps R ε t * (1 - ∏ j : Fin 4, fX X (t j)) := by
    have h1 : ∀ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipients X),
        bundleValue (fam1Val R ε) X u =
        ∑ t : Fin 4 → Agent1 R, (if X (Sum.inl t) = some u then fam1Val R ε u (Sum.inl t) else 0) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      unfold bundleValue
      rw [Fintype.sum_sum_type]
      convert (add_zero (∑ t : Fin 4 → Agent1 R,
        (if X (Sum.inl t) = some u then fam1Val R ε u (Sum.inl t) else (0:ℝ)))) using 2
      · congr 1; funext t; by_cases h : X (Sum.inl t) = some u <;> simp [h]
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with hk
      · exact absurd (by unfold largeRecipients; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨k, hk⟩) hu
      · rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    have hp := pEps_nonneg R ε hε0 hε1 t
    have hprod_le : ∏ j : Fin 4, fX X (t j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (hf01 _).1) (fun j _ => (hf01 _).2)
    have hnn : 0 ≤ pEps R ε t * (1 - ∏ j : Fin 4, fX X (t j)) := mul_nonneg hp (by linarith)
    rcases hX : X (Sum.inl t) with _ | u0
    · simpa using hnn
    · simp only [Option.some.injEq]
      rw [Finset.sum_ite_eq]
      split_ifs with hu0
      · simp only [fam1Val]
        by_cases hex : ∃ j, t j = u0
        · obtain ⟨j, hj⟩ := hex
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu0
          have : ∏ j : Fin 4, fX X (t j) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by unfold fX; rw [hj, if_neg hu0])
          rw [if_pos ⟨j, hj⟩, this]; simp
        · rw [if_neg hex]; exact hnn
      · exact hnn
  calc _ ≤ _ := key
    _ = ∑ t : Fin 4 → Agent1 R, pEps R ε t - ∑ t : Fin 4 → Agent1 R, pEps R ε t * ∏ j : Fin 4, fX X (t j) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 65 / 81 + ε := by
        rw [pEps_sum]
        have : ∑ t : Fin 4 → Agent1 R, pEps R ε t * ∏ j : Fin 4, fX X (t j) =
            ∑ x : Fin 4 → Fin R → Fin 3, pEps R ε x * ∏ j : Fin 4, fX X (x j) := rfl
        rw [this]; norm_num at hMR ⊢; linarith
