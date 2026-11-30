-- Prove2me | Definitions.hex_58.hex_3f.Def_KCF_Norm_N
-- name    : KCF_Norm_N
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:23:43.651151+00:00
-- url     : https://prove2.me/theorems/583f3086-5515-4ebc-a8ab-876c879349e3
-- title:
--   Normalization in deterministic polynomial time
-- statement:
--   The normalization of Lemma 3.2 (ii) is computable in deterministic polynomial time:
--
--   $$\mathrm{DetPolyComputes}\big(\mathrm{encList},\ \top,\ (I, \mathrm{out}) \mapsto \exists m\, t,\ \mathrm{Reach}_G(\mathrm{init}(L), m, t) \wedge t \text{ terminal} \wedge \mathrm{out} = \mathrm{encOutcome}(t)\big).$$
--
--   The running time is at most $1000(\sigma + 1)^3$ plus linear terms, where $\sigma$ is the bit size of the input, and the word size is linear in $\sigma$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_96.hex_ca.Def_KCF_Norm_M

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance)

theorem forCost1 (N Tb : ℕ) : forCost N 1 Tb = N * (Tb + 10) + 8 := by unfold forCost; ring

theorem NC_le : NC I ≤ 1000 * (σx I + 1) ^ 3 := by
  have hL := LL_le_σ I
  have hn := n_le_LL I
  obtain ⟨s, hs⟩ : ∃ s, s = σx I + 1 := ⟨_, rfl⟩
  rw [← hs]
  have hLs : LL I ≤ s := by omega
  have hns : I.n ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have eA : forCost (LL I) 1 100 ≤ 118 * s := by
    rw [forCost1]; have := Nat.mul_le_mul_right 110 hLs; omega
  have eUB : UBc I ≤ 158 * s := by unfold UBc; omega
  have e60 : forCost (LL I) 1 60 ≤ 78 * s := by
    rw [forCost1]; have := Nat.mul_le_mul_right 70 hLs; omega
  have eFU : forCost I.n 1 (UBc I) ≤ 168 * (s * s) + 8 := by
    rw [forCost1]
    have := Nat.mul_le_mul hns (show UBc I + 10 ≤ 168 * s by omega)
    have e : s * (168 * s) = 168 * (s * s) := by ring
    omega
  have hss : s ≤ s * s := Nat.le_mul_of_pos_left s (by omega)
  have eST : STc I ≤ 270 * (s * s) := by unfold STc; omega
  have eSC : SCc I ≤ 128 * s := by
    unfold SCc; rw [forCost1]; have := Nat.mul_le_mul_right 110 hns; omega
  have eP1 : P1c I ≤ 600 * (s * s * s) := by
    unfold P1c
    have := Nat.mul_le_mul hns (show STc I + SCc I + 4 ≤ 402 * (s * s) by omega)
    have e : s * (402 * (s * s)) = 402 * (s * s * s) := by ring
    have hsss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have eOB : OBc I ≤ 168 * s := by unfold OBc; omega
  have eP2 : P2c I ≤ 250 * (s * s) := by
    unfold P2c; rw [forCost1]
    have := Nat.mul_le_mul hns (show OBc I + 10 ≤ 178 * s by omega)
    have e : s * (178 * s) = 178 * (s * s) := by ring
    omega
  have e0 : phase0pre.cost + forCost I.n 1 initBody.cost ≤ 100 * s := by
    rw [forCost1, show phase0pre.cost = 23 by decide, show initBody.cost = 27 by decide]
    have := Nat.mul_le_mul_right 37 hns; omega
  have hsss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : s ^ 3 = s * s * s := by ring
  unfold NC; rw [e3]; omega

theorem norm_detPoly : DetPolyComputes encList (fun _ => True) (fun I out =>
    ∃ m t, PropReach I.G (PropState.init I.L) m t ∧ t.IsTerminal ∧ out = encOutcome t) := by
  have hBgW : ∀ I : ListInstance, Bg I < 2 ^ ((bitSize (encList I) + 8) * 2 ^ 55 + 1) := by
    intro I; unfold Bg σx
    apply Nat.pow_lt_pow_right (by norm_num)
    have : 1 ≤ 2 ^ 55 := Nat.one_le_two_pow
    nlinarith
  refine detPoly_of_SHT encList (fun _ => True) _ normProg (fun I => encOutcome (tfin I))
    (fun I => (bitSize (encList I) + 8) * 2 ^ 55 + 1) NC
    (Polynomial.C 3000 * (Polynomial.X + 1) ^ 3)
    (Polynomial.C (2 ^ 55) * Polynomial.X + Polynomial.C (8 * 2 ^ 55 + 1))
    (fun I _ => ?_) (fun I _ => normProg_ht I _ (hBgW I)) (fun I _ => ?_) (fun I _ => ?_)
    (fun I _ => ?_) (fun I _ => ⟨_, _, tfin_reach I, tfin_terminal I, rfl⟩)
  · exact one_le_LL I
  · have h := growL_le_pow proPre (2 ^ (bitSize (encList I) + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    ring_nf; omega
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have h1 := NC_le I
    have h2 := len_out I (tfin I) (tfin_sub I)
    have h3 := LL_le_σ I
    have hpro : proCost (encList I).length ≤ 7 * LL I + 60 := by unfold proCost LL; omega
    have hem : emCost (encOutcome (tfin I)).length ≤ 6 * (1 + 2 * LL I) + 23 := by unfold emCost; omega
    have hs : (σx I + 1) ≤ (σx I + 1) ^ 3 := by
      calc σx I + 1 = (σx I + 1) ^ 1 := (pow_one _).symm
        _ ≤ (σx I + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    unfold σx at h1 h3 hs
    omega

end KColoringFaster.ListBootstrap.Norm


