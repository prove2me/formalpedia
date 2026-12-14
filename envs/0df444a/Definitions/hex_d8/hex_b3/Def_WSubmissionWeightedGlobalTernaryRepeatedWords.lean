-- Prove2me | Definitions.hex_d8.hex_b3.Def_WSubmissionWeightedGlobalTernaryRepeatedWords
-- name    : WSubmissionWeightedGlobalTernaryRepeatedWords
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:25:05.50528+00:00
-- url     : https://prove2.me/theorems/d8b36899-ca42-5640-a575-e845792de9c9
-- title:
--   W module Submission.Weighted.Global.TernaryRepeatedWords
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_94.hex_b2.Def_WSubmissionThreeSumTernaryBankEnumeration
import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_a3.hex_c4.Def_WSubmissionThreeSumTernaryWantedFactorial
import Definitions.hex_5c.hex_57.Def_WSubmissionWeightedGlobalTernaryNativeCoverWitness
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalRepeatedWords
open TernaryJointType Finset
open scoped BigOperators
set_option maxHeartbeats 3000000

def word {r L : ℕ} (blocks : Fin r → TritWord L) : TritWord (r*L) :=
  fun i => blocks (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem word_at {r L : ℕ} (blocks : Fin r → TritWord L) (i : Fin r) (j : Fin L) :
    word blocks (finProdFinEquiv (i,j))=blocks i j := by
  simp [word]

theorem typed {r L : ℕ} (blocks : Fin r → TritWord L) (π : DigitType)
    (h : ∀ i, HasType (blocks i) π) : HasType (word blocks) (fun d => r*π d) := by
  intro d
  unfold digitCount
  calc
    _ = ∑ ij : Fin r × Fin L, if blocks ij.1 ij.2=d then 1 else 0 := by
      simpa only [word,Equiv.symm_apply_apply] using
        (Equiv.sum_comp finProdFinEquiv (fun i : Fin (r*L) => if word blocks i=d then (1 : ℕ) else 0)).symm
    _ = ∑ i : Fin r, digitCount (blocks i) d := by rw [Fintype.sum_prod_type]; rfl
    _ = ∑ _i : Fin r, π d := sum_congr rfl (fun i _ => h i d)
    _ = _ := by simp

theorem adds {r L : ℕ} (a b q : Fin r → TritWord L)
    (h : ∀ i, PointwiseSum (a i) (b i) (q i)) : PointwiseSum (word a) (word b) (word q) := by
  intro i
  exact h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem wordList {r L : ℕ} (blocks : Fin r → TritWord L) :
    TernaryBankEnumeration.wordList (word blocks)=
      (List.ofFn (fun i => TernaryBankEnumeration.wordList (blocks i))).flatten := by
  unfold TernaryBankEnumeration.wordList
  rw [List.ofFn_mul]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext i
  apply List.ofFn_inj.mpr
  funext j
  simpa only [finProdFinEquiv,Equiv.coe_fn_mk,Nat.add_comm,Nat.mul_comm] using
    congrArg Fin.val (word_at blocks i j)

/-- Canonical little-endian tuple codes reverse block order in physical word
addresses. Reversal does not change the exact repeated digit type. -/
def canonical {r L : ℕ} (blocks : Fin r → TritWord L) : TritWord (r*L) :=
  word (fun i => blocks i.rev)


theorem ofFn_rev {A : Type*} {r : ℕ} (f : Fin r → A) :
    List.ofFn (fun i => f i.rev)=(List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_ofFn,List.getElem_reverse] 
  congr 1
  apply Fin.ext
  simp [Fin.rev]
  omega

theorem canonical_wordList {r L : ℕ} (blocks : Fin r → TritWord L) :
    TernaryBankEnumeration.wordList (canonical blocks)=
      (List.ofFn blocks).reverse.flatMap TernaryBankEnumeration.wordList := by
  rw [canonical,wordList]
  simp only [List.flatMap,List.map_reverse,List.map_ofFn]
  exact congrArg List.flatten (ofFn_rev (fun i => TernaryBankEnumeration.wordList (blocks i)))

theorem canonical_typed {r L : ℕ} (blocks : Fin r → TritWord L) (π : DigitType)
    (h : ∀ i, HasType (blocks i) π) : HasType (canonical blocks) (fun d => r*π d) :=
  typed _ π (fun i => h i.rev)

theorem canonical_adds {r L : ℕ} (a b q : Fin r → TritWord L)
    (h : ∀ i, PointwiseSum (a i) (b i) (q i)) :
    PointwiseSum (canonical a) (canonical b) (canonical q) :=
  adds _ _ _ (fun i => h i.rev)

theorem canonical_factorial {r L : ℕ} (blocks : Fin r → TritWord L) (π : DigitType)
    (h : ∀ i, HasType (blocks i) π) :
    TernaryConvolution.factorial (canonical blocks)=(2 : ℤ)^(r*π 2) := by
  rw [TernaryConvolution.factorial_eq_power_two,canonical_typed blocks π h 2]

end ThreeSum.WeightedGlobalRepeatedWords
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


