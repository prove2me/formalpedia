-- Prove2me | solution 1 for CatalyticLib.transducer_virtual_input
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:43:59.808982+00:00
-- url     : https://prove2.me/submissions/83046f65-0b2c-4fdd-83cf-47eda74167b1

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_46.hex_1c.Def_CatalyticNC2_Uniform
import Definitions.hex_46.hex_c7.Def_CatalyticNC2_Virtual
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction
import Theorems.hex_18.hex_dc.Thm_CatalyticNC2_l1_virtual_input
import Theorems.hex_38.hex_cb.Thm_CatalyticNC2_l1_transducer_reader

namespace TrVI

open CatalyticMatching.General CatalyticMatching.Impl CatalyticNC2

theorem toList_len (o : Option Bool) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem step_out (M : Machine) (x : List Bool) (c c' : Configuration M)
    (h : M.step x c = some c') : c'.output.length ≤ c.output.length + 1 := by
  unfold Machine.step at h
  split at h
  · cases h; omega
  · dsimp only at h
    split_ifs at h <;>
      (cases h; rw [List.length_append]; exact Nat.add_le_add_left (toList_len _) _)

theorem run_out_len (M : Machine) (x τ : List Bool) :
    ∀ (t : ℕ) (c : Configuration M), M.run x τ t = some c → c.output.length ≤ t := by
  intro t
  induction t with
  | zero =>
    intro c h
    change some (M.initial τ) = some c at h
    cases h
    simp [Machine.initial]
  | succ t ih =>
    intro c h
    cases hr : M.run x τ t with
    | none =>
      rw [Machine.run, hr] at h
      cases h
    | some c0 =>
      rw [Machine.run, hr] at h
      change M.step x c0 = some c at h
      have := step_out M x c0 c h
      have := ih c0 hr
      omega

theorem eval_out_len (U : Machine) (w y : List Bool) (S T : ℕ)
    (h : Evaluates U w [] y S T) : y.length ≤ T := by
  obtain ⟨t, ht, c, hrun, -, -, hout, -⟩ := h
  rw [← hout]
  exact (run_out_len U w [] t c hrun).trans ht

theorem pow_bound (m k : ℕ) : (m + 2) ^ k + 2 ≤ 2 ^ ((k + 1) * logBudget m) := by
  have h1 : m + 2 < 2 ^ logBudget m := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 1 ≤ (m + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have h3 : (m + 2) ^ k ≤ (m + 3) ^ k := Nat.pow_le_pow_left (by omega) k
  have h4 : (m + 3) ^ k ≤ (2 ^ logBudget m) ^ k := Nat.pow_le_pow_left (by omega) k
  calc (m + 2) ^ k + 2 ≤ 3 * (m + 2) ^ k := by omega
    _ ≤ (m + 3) * (m + 3) ^ k := Nat.mul_le_mul (by omega) h3
    _ ≤ 2 ^ logBudget m * (2 ^ logBudget m) ^ k := Nat.mul_le_mul (by omega) h4
    _ = 2 ^ ((k + 1) * logBudget m) := by
      rw [mul_comm (k + 1), pow_mul, pow_succ']

theorem time_bound (N A q : ℕ) (hN : 2 ≤ N) : A * (N ^ q + 1) ≤ N ^ (q + A + 1) := by
  have hA2 : A < 2 ^ A := Nat.lt_two_pow_self
  have hA : A ≤ N ^ A := le_trans hA2.le (Nat.pow_le_pow_left hN A)
  have hq : N ^ q + 1 ≤ N ^ (q + 1) := by
    have : 1 ≤ N ^ q := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  calc A * (N ^ q + 1) ≤ N ^ A * N ^ (q + 1) := Nat.mul_le_mul hA hq
    _ = N ^ (q + A + 1) := by rw [← pow_add]; congr 1; omega

end TrVI

theorem solution (U : CatalyticMatching.General.Machine) (k R : ℕ)
    (P : CatalyticMatching.Impl.Prog R) :
    ∃ (E c q : ℕ) (P' : CatalyticMatching.Impl.Prog (R + (E + 2))),
      ∀ (w y : List Bool),
        CatalyticNC2.Evaluates U w [] y (k * CatalyticMatching.General.logBudget w.length)
          ((w.length + 2) ^ k) →
        ∀ W : ℕ, c * CatalyticMatching.General.logBudget w.length ≤ W →
          ∀ (s s' : CatalyticMatching.Impl.St R) (t : ℕ)
            (ŝ : CatalyticMatching.Impl.St (R + (E + 2))),
            CatalyticNC2.VRel w W s ŝ → s.ih ≤ y.length + 1 →
            CatalyticMatching.Impl.Exec y W P s s' t →
            ∃ (ŝ' : CatalyticMatching.Impl.St (R + (E + 2))) (t' : ℕ),
              CatalyticMatching.Impl.Exec w W P' ŝ ŝ' t' ∧ CatalyticNC2.VRel w W s' ŝ' ∧
              t' ≤ (w.length + 2) ^ q * (t + 1) := by
  obtain ⟨E, c, q, Rd, hRd⟩ := CatalyticNC2.l1_transducer_reader U k R
  obtain ⟨P', A, hP'⟩ := CatalyticNC2.l1_virtual_input R E P Rd
  refine ⟨E, c + k + 1, q + A + 1, P', ?_⟩
  intro w y hEv W hW s s' t ŝ hV hih hE
  have hRO : CatalyticNC2.ReaderOK R E Rd w y W ((w.length + 2) ^ q) :=
    hRd w y hEv W (le_trans (Nat.mul_le_mul_right _ (by omega)) hW)
  have hy : y.length + 2 ≤ 2 ^ W := by
    have h1 := TrVI.eval_out_len U w y _ _ hEv
    have h2 := TrVI.pow_bound w.length k
    have h3 : (k + 1) * CatalyticMatching.General.logBudget w.length ≤ W :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hW
    have h4 := Nat.pow_le_pow_right (by norm_num : 0 < 2) h3
    omega
  obtain ⟨ŝ', t', hE', hV', ht'⟩ := hP' w y W _ hy hRO s s' t ŝ hV hih hE
  refine ⟨ŝ', t', hE', hV', ht'.trans ?_⟩
  exact Nat.mul_le_mul_right _ (TrVI.time_bound (w.length + 2) A q (by omega))
