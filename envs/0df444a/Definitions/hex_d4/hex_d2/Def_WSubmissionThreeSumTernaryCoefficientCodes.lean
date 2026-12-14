-- Prove2me | Definitions.hex_d4.hex_d2.Def_WSubmissionThreeSumTernaryCoefficientCodes
-- name    : WSubmissionThreeSumTernaryCoefficientCodes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:13:21.413553+00:00
-- url     : https://prove2.me/theorems/d4d28a81-2e0c-58c3-8ec8-d58153e9d9a8
-- title:
--   W module Submission.ThreeSum.TernaryCoefficientCodes
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b9.hex_19.Def_WSubmissionThreeSumTernaryExtensionDecoded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Literal base-p coefficient codes enumerate every polynomial candidate. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 3000000

def coefficientCode {d : ℕ} (a : Fin d → ZMod p) : ℕ :=
  Nat.ofDigits p (List.ofFn fun i => (a i).val)

def coefficientVector (d code : ℕ) : Fin d → ZMod p :=
  fun i => ((code/p^i.val%p : ℕ) : ZMod p)

theorem coefficientCode_lt {d : ℕ} (a : Fin d → ZMod p) : coefficientCode a<p^d := by
  have h := Nat.ofDigits_lt_base_pow_length (Fact.out : p.Prime).one_lt
    (l := List.ofFn fun i => (a i).val) (by
      intro n hn
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hn
      exact ZMod.val_lt _)
  simpa only [coefficientCode,List.length_ofFn] using h

theorem coefficientCode_digit {d : ℕ} (a : Fin d → ZMod p) (i : Fin d) :
    coefficientCode a/p^i.val%p=(a i).val := by
  let xs := List.ofFn fun j => (a j).val
  have hb : ∀ n∈xs, n<p := by
    intro n hn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hn
    exact ZMod.val_lt _
  have hh : (xs.drop i.val).head?=some ((a i).val) := by
    simp [xs,List.head?_drop,i.isLt]
  change Nat.ofDigits p xs/p^i.val%p=_
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (Fact.out : p.Prime).pos xs hb,
    Nat.ofDigits_mod_eq_head!,List.head!_of_head? hh,Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem coefficientVector_code {d : ℕ} (a : Fin d → ZMod p) :
    coefficientVector d (coefficientCode a)=a := by
  funext i
  simp only [coefficientVector,coefficientCode_digit,ZMod.natCast_zmod_val]

theorem coefficientCode_injective (d : ℕ) :
    Function.Injective (coefficientCode (p := p) (d := d)) := by
  intro a b h
  rw [← coefficientVector_code a,← coefficientVector_code b,h]

def coefficientEquiv (d : ℕ) : (Fin d → ZMod p) ≃ Fin (p^d) :=
  Equiv.ofBijective (fun a => ⟨coefficientCode a,coefficientCode_lt a⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => coefficientCode_injective d (congrArg Fin.val h),by simp⟩)

theorem code_coefficientVector {d code : ℕ} (hc : code<p^d) :
    coefficientCode (coefficientVector (p := p) d code)=code := by
  obtain ⟨a,ha⟩ := (coefficientEquiv (p := p) d).surjective ⟨code,hc⟩
  have he : coefficientCode a=code := congrArg Fin.val ha
  rw [← he,coefficientVector_code]

theorem code_high_digit_zero {d code k : ℕ} (hc : code<p^d) (hk : d≤k) :
    code/p^k%p=0 := by
  have hpow : p^d≤p^k := Nat.pow_le_pow_right (by have := (Fact.out : p.Prime).one_lt; omega) hk
  rw [Nat.div_eq_of_lt (hc.trans_le hpow)]
  simp

def monicOfCode (d code : ℕ) : (ZMod p)[X] := monicCandidate (coefficientVector d code)

theorem exists_irreducible_code (d : ℕ) (hd : 0<d) :
    ∃ code<p^d, Irreducible (monicOfCode (p := p) d code) := by
  obtain ⟨a,ha⟩ := exists_irreducible_candidate (p := p) d hd
  refine ⟨coefficientCode a,coefficientCode_lt a,?_⟩
  simpa only [monicOfCode,coefficientVector_code] using ha

end ThreeSum.TernaryExtensionEncoding
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


