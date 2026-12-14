-- Prove2me | Definitions.hex_f0.hex_51.Def_RNotes_PartI_Chapter17_Entry_17_2_5_Coeff
-- name    : RNotes_PartI_Chapter17_Entry_17_2_5_Coeff
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T18:55:59.796461+00:00
-- url     : https://prove2.me/theorems/f051634f-2303-5a64-b862-2fbf9bc2b2ca
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_5_Coeff
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_5_Coeff` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_5_Coeff of the rnote repository at 61546221.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 17.2.5: fast coefficient certificates

The `powCoeff0..8` lemmas of `Entry_17_2_5.lean` are the bottleneck of its
compilation (a 33-way `interval_cases` with `norm_num` on each coefficient).
This module proves the same facts by a single convolution identity per power,
so that the old module can import them instead of recomputing them.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_5_Coeff

open RNotes RNotes.PartI.Chapter17

open scoped BigOperators Topology

noncomputable def basePSC : PowerSeries ℂ :=
  RNotesQseries.PartIV.Ch19.qPochInfPS ℂ

lemma coeffMulJetC (p r : PowerSeries ℂ) (a b : ℕ → ℤ) (n : ℕ) (hn : n ≤ 32)
    (hp : ∀ j ≤ 32, PowerSeries.coeff j p = (a j : ℂ))
    (hr : ∀ j ≤ 32, PowerSeries.coeff j r = (b j : ℂ)) :
    PowerSeries.coeff n (p*r) =
      ((∑ i ∈ Finset.range (n+1), (a i * b (n-i))) : ℂ) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hp i (by omega), hr (n-i) (by omega)]

def jetPow0C (n : ℕ) : ℤ := if n=0 then 1 else 0

lemma powCoeff0C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^0) = (jetPow0C n : ℂ) := by
  by_cases h : n=0 <;> simp [jetPow0C,h]

def jetPow1C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => 1
  | 7 => 1
  | 12 => -1
  | 15 => -1
  | 22 => 1
  | 26 => 1
  | _ => 0

lemma powCoeff1C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^1) = (jetPow1C n : ℂ) := by
  rw [pow_one, basePSC, RNotesQseries.PartIV.Ch19.coeff_qPochInfPS_eq_pentagonalSign]
  apply congrArg (fun x : ℤ => (x : ℂ))
  interval_cases n <;> decide

def jetPow2C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -2
  | 2 => -1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => -2
  | 8 => -2
  | 9 => -2
  | 10 => 1
  | 13 => 2
  | 14 => 3
  | 15 => -2
  | 16 => 2
  | 19 => -2
  | 20 => -2
  | 23 => -2
  | 24 => -1
  | 26 => 2
  | 27 => 2
  | 28 => -2
  | 29 => 2
  | 30 => 1
  | 31 => 2
  | _ => 0

lemma powCoeff2C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^2) = (jetPow2C n : ℂ) := by
  have hpow : basePSC^2 = basePSC^1 * basePSC^1 := by
    simpa only [pow_one] using (pow_succ basePSC 1)
  rw [hpow, coeffMulJetC _ _ jetPow1C jetPow1C n hn powCoeff1C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow1C i * jetPow1C (n-i)) = jetPow2C n := by
    interval_cases n <;> decide
  exact_mod_cast h

def jetPow3C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -3
  | 3 => 5
  | 6 => -7
  | 10 => 9
  | 15 => -11
  | 21 => 13
  | 28 => -15
  | _ => 0

lemma powCoeff3C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^3) = (jetPow3C n : ℂ) := by
  have hpow : basePSC^3 = basePSC^2 * basePSC^1 := by rw [pow_one, ← pow_succ]
  rw [hpow, coeffMulJetC _ _ jetPow2C jetPow1C n hn powCoeff2C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow2C i * jetPow1C (n-i)) = jetPow3C n := by
    interval_cases n <;> decide
  exact_mod_cast h

def jetPow4C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -4
  | 2 => 2
  | 3 => 8
  | 4 => -5
  | 5 => -4
  | 6 => -10
  | 7 => 8
  | 8 => 9
  | 10 => 14
  | 11 => -16
  | 12 => -10
  | 13 => -4
  | 15 => -8
  | 16 => 14
  | 17 => 20
  | 18 => 2
  | 20 => -11
  | 21 => 20
  | 22 => -32
  | 23 => -16
  | 25 => -4
  | 26 => 14
  | 27 => 8
  | 28 => -9
  | 29 => 20
  | 30 => 26
  | 32 => 2
  | _ => 0

lemma powCoeff4C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^4) = (jetPow4C n : ℂ) := by
  have hpow : basePSC^4 = basePSC^3 * basePSC^1 := by rw [pow_one, ← pow_succ]
  rw [hpow, coeffMulJetC _ _ jetPow3C jetPow1C n hn powCoeff3C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow3C i * jetPow1C (n-i)) = jetPow4C n := by
    interval_cases n <;> decide
  exact_mod_cast h

def jetPow5C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -5
  | 2 => 5
  | 3 => 10
  | 4 => -15
  | 5 => -6
  | 6 => -5
  | 7 => 25
  | 8 => 15
  | 9 => -20
  | 10 => 9
  | 11 => -45
  | 12 => -5
  | 13 => 25
  | 14 => 20
  | 15 => 10
  | 16 => 15
  | 17 => 20
  | 18 => -50
  | 19 => -35
  | 20 => -30
  | 21 => 55
  | 22 => -50
  | 23 => 15
  | 24 => 80
  | 25 => 1
  | 26 => 50
  | 27 => -35
  | 28 => -45
  | 29 => -15
  | 30 => 5
  | 31 => -50
  | 32 => -25
  | _ => 0

lemma powCoeff5C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^5) = (jetPow5C n : ℂ) := by
  have hpow : basePSC^5 = basePSC^4 * basePSC^1 := by rw [pow_one, ← pow_succ]
  rw [hpow, coeffMulJetC _ _ jetPow4C jetPow1C n hn powCoeff4C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow4C i * jetPow1C (n-i)) = jetPow5C n := by
    interval_cases n <;> decide
  exact_mod_cast h

def jetPow6C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -6
  | 2 => 9
  | 3 => 10
  | 4 => -30
  | 6 => 11
  | 7 => 42
  | 9 => -70
  | 10 => 18
  | 11 => -54
  | 12 => 49
  | 13 => 90
  | 15 => -22
  | 16 => -60
  | 18 => -110
  | 20 => 81
  | 21 => 180
  | 22 => -78
  | 24 => 130
  | 25 => -198
  | 27 => -182
  | 28 => -30
  | 29 => 90
  | 30 => 121
  | 31 => 84
  | _ => 0

lemma powCoeff6C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^6) = (jetPow6C n : ℂ) := by
  have hpow : basePSC^6 = basePSC^5 * basePSC^1 := by rw [pow_one, ← pow_succ]
  rw [hpow, coeffMulJetC _ _ jetPow5C jetPow1C n hn powCoeff5C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow5C i * jetPow1C (n-i)) = jetPow6C n := by
    interval_cases n <;> decide
  exact_mod_cast h

def jetPow7C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -7
  | 2 => 14
  | 3 => 7
  | 4 => -49
  | 5 => 21
  | 6 => 35
  | 7 => 41
  | 8 => -49
  | 9 => -133
  | 10 => 98
  | 11 => -21
  | 12 => 126
  | 13 => 112
  | 14 => -176
  | 15 => -105
  | 16 => -126
  | 17 => 140
  | 18 => -35
  | 19 => 147
  | 20 => 259
  | 21 => 98
  | 22 => -420
  | 23 => -224
  | 24 => 238
  | 25 => -455
  | 26 => 273
  | 27 => -14
  | 28 => 322
  | 29 => 406
  | 30 => -35
  | 31 => -7
  | 32 => -637
  | _ => 0

lemma powCoeff7C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^7) = (jetPow7C n : ℂ) := by
  have hpow : basePSC^7 = basePSC^6 * basePSC^1 := by rw [pow_one, ← pow_succ]
  rw [hpow, coeffMulJetC _ _ jetPow6C jetPow1C n hn powCoeff6C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow6C i * jetPow1C (n-i)) = jetPow7C n := by
    interval_cases n <;> decide
  exact_mod_cast h

def jetPow8C (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -8
  | 2 => 20
  | 4 => -70
  | 5 => 64
  | 6 => 56
  | 8 => -125
  | 9 => -160
  | 10 => 308
  | 12 => 110
  | 14 => -520
  | 16 => 57
  | 17 => 560
  | 20 => 182
  | 21 => -512
  | 22 => -880
  | 24 => 1190
  | 25 => -448
  | 26 => 884
  | 30 => -1400
  | 32 => -1330
  | _ => 0

lemma powCoeff8C (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePSC^8) = (jetPow8C n : ℂ) := by
  have hpow : basePSC^8 = basePSC^7 * basePSC^1 := by rw [pow_one, ← pow_succ]
  rw [hpow, coeffMulJetC _ _ jetPow7C jetPow1C n hn powCoeff7C powCoeff1C]
  have h : (∑ i ∈ Finset.range (n+1), jetPow7C i * jetPow1C (n-i)) = jetPow8C n := by
    interval_cases n <;> decide
  exact_mod_cast h

end RNotes.PartI.Chapter17.Entry_17_2_5_Coeff


