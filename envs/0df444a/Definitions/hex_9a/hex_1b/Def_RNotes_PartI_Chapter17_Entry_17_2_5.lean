-- Prove2me | Definitions.hex_9a.hex_1b.Def_RNotes_PartI_Chapter17_Entry_17_2_5
-- name    : RNotes_PartI_Chapter17_Entry_17_2_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T19:04:32.254075+00:00
-- url     : https://prove2.me/theorems/9a1bd468-dac4-5027-ac9b-5c13bbaac291
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Entry_17_2_5
-- statement:
--   Support module `RNotes.PartI.Chapter17.Entry_17_2_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 145 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Entry_17_2_5 of the rnote repository at 61546221.

import Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_0a.hex_4e.Def_RNotes_PartIII_Chapter06_EtaQuotientModularity
import Definitions.hex_4a.hex_a0.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_EulerTaylor
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_f0.hex_51.Def_RNotes_PartI_Chapter17_Entry_17_2_5_Coeff
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part I, Entry 17.2.5

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, Entry 17.2.5.
The statement is the proposition `RNotes.PartI.Chapter17.e17205` of the chapter's
statement layer (`Statements.lean`, which records the printed and PDF pages);
this file asserts that it holds.
-/

namespace RNotes.PartI.Chapter17.Entry_17_2_5

open RNotes RNotes.PartI.Chapter17


open RNotes.PartIII.Chapter06.EtaQuotientModularity
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
open UpperHalfPlane
open scoped BigOperators Topology MatrixGroups ModularForm Manifold


/-! The modular-form calculation uses the common denominator
(eta(z) eta(5z) eta(7z) eta(35z))^4. -/

private lemma divisors35 : (35 : ℕ).divisors = {1, 5, 7, 35} := by decide

private noncomputable def nomeC (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

private noncomputable def phaseC (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * z / 12)

private lemma nome_disk (τ : ℍ) : ‖nomeC (τ : ℂ)‖ < 1 :=
  UpperHalfPlane.norm_exp_two_pi_I_lt_one τ

private lemma nome_scale (d : ℕ) (z : ℂ) :
    nomeC ((d : ℂ) * z) = nomeC z ^ d := by
  unfold nomeC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase_scale (d : ℕ) (z : ℂ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * ((d : ℂ) * z) / 12) =
      phaseC z ^ d := by
  unfold phaseC
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

private lemma phase_power (s : ℕ) (z : ℂ) :
    phaseC z ^ (24*s) = nomeC z ^ s := by
  unfold phaseC nomeC
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma eta_scale (d : ℕ) (z : ℂ) :
    ModularForm.eta ((d : ℂ) * z) = phaseC z ^ d * eulerDisk643 (nomeC z ^ d) := by
  rw [RNotes.PartIII.Chapter06.EtaSTTransform.eta_eq_etaProduct]
  unfold RNotes.PartIII.Chapter06.EtaProductPhase.etaProduct
  change Complex.exp ((Real.pi : ℂ) * Complex.I * ((d : ℂ)*z) / 12) *
    eulerDisk643 (nomeC ((d : ℂ)*z)) = _
  rw [phase_scale, nome_scale]

private noncomputable def rowValue (a b c d s : ℕ) (q : ℂ) : ℂ :=
  eulerDisk643 q ^ a * eulerDisk643 (q^5) ^ b *
    eulerDisk643 (q^7) ^ c * eulerDisk643 (q^35) ^ d * q^s

private noncomputable def basePS : PowerSeries ℂ :=
  RNotesQseries.PartIV.Ch19.qPochInfPS ℂ

private noncomputable def lanePS (d : ℕ) (hd : d ≠ 0) (e : ℕ) : PowerSeries ℂ :=
  PowerSeries.expand d hd (basePS ^ e)

private noncomputable def pairPS (a b : ℕ) : PowerSeries ℂ :=
  basePS^a * lanePS 5 (by decide) b

private noncomputable def triplePS (a b c : ℕ) : PowerSeries ℂ :=
  pairPS a b * lanePS 7 (by decide) c

private noncomputable def rowPS (a b c d s : ℕ) : PowerSeries ℂ :=
  (triplePS a b c * lanePS 35 (by decide) d) * PowerSeries.X^s

private lemma monomialHasSum (q : ℂ) (s : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n ((PowerSeries.X : PowerSeries ℂ)^s) * q^n)
      (q^s) := by
  refine (hasSum_ite_eq s (q^s)).congr_fun ?_
  intro n
  by_cases hn : n=s <;> simp [PowerSeries.coeff_X_pow, hn]

private lemma mulHasSum {p r : PowerSeries ℂ} {q A B : ℂ}
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q^n) A)
    (hr : HasSum (fun n : ℕ => PowerSeries.coeff n r * q^n) B) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p*r) * q^n) (A*B) :=
  hasSum_coeff_mul643 p r q A B hp hr

private lemma powHasSum {p : PowerSeries ℂ} {q A : ℂ}
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q^n) A) (e : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p^e) * q^n) (A^e) := by
  induction e with
  | zero => simpa only [pow_zero] using monomialHasSum q 0
  | succ e ih =>
    simp only [pow_succ]
    exact mulHasSum ih hp

private lemma baseHasSum (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => PowerSeries.coeff n basePS * q^n) (eulerDisk643 q) :=
  hasSum_qPochInfPS_complex643 q hq

private lemma laneHasSum (q : ℂ) (hq : ‖q‖ < 1) (d : ℕ) (hd : d ≠ 0) (e : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (lanePS d hd e) * q^n)
      (eulerDisk643 (q^d)^e) := by
  have hqd : ‖q^d‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq hd
  have h := powHasSum (baseHasSum (q^d) hqd) e
  let g : ℕ → ℂ := fun n => PowerSeries.coeff n (lanePS d hd e) * q^n
  have hinj : Function.Injective (fun n : ℕ => d*n) := by
    intro i j hij
    exact mul_left_cancel₀ hd hij
  have hz : ∀ n, n ∉ Set.range (fun m : ℕ => d*m) → g n = 0 := by
    intro n hn
    have hnd : ¬ d ∣ n := by
      rintro ⟨m, hm⟩
      exact hn ⟨m, hm.symm⟩
    change PowerSeries.coeff n (PowerSeries.expand d hd (basePS ^ e)) * q^n = 0
    have hcoeff : PowerSeries.coeff n (PowerSeries.expand d hd (basePS ^ e)) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd d hd (basePS ^ e) hnd
    simp only [hcoeff, zero_mul]
  have hc : HasSum (g ∘ fun m : ℕ => d*m) (eulerDisk643 (q^d)^e) := by
    refine h.congr_fun ?_
    intro n
    change PowerSeries.coeff (d*n) (lanePS d hd e) * q^(d*n) = _
    unfold lanePS
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  exact (hinj.hasSum_iff hz).mp hc

private lemma rowHasSum (q : ℂ) (hq : ‖q‖ < 1) (a b c d s : ℕ) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (rowPS a b c d s) * q^n)
      (rowValue a b c d s q) := by
  unfold rowPS triplePS pairPS rowValue
  exact mulHasSum (mulHasSum (mulHasSum (mulHasSum
    (powHasSum (baseHasSum q hq) a) (laneHasSum q hq 5 (by decide) b))
    (laneHasSum q hq 7 (by decide) c)) (laneHasSum q hq 35 (by decide) d))
    (monomialHasSum q s)

private lemma qParam_one (τ : ℍ) :
    Function.Periodic.qParam (1:ℝ) (τ:ℂ) = nomeC (τ:ℂ) := by
  simp [Function.Periodic.qParam, nomeC, mul_comm, mul_left_comm, mul_assoc]

private lemma rowExpansion (a b c d s : ℕ) (F : ModularForm (Gamma0Real 35) 8)
    (hF : ∀ τ : ℍ, F τ = rowValue a b c d s (nomeC (τ:ℂ))) :
    gamma0QExpansion F = rowPS a b c d s := by
  ext n
  symm
  unfold gamma0QExpansion
  refine ModularFormClass.qExpansion_coeff_unique (f := F)
    (c := fun m : ℕ => PowerSeries.coeff m (rowPS a b c d s))
    (by norm_num : (0:ℝ) < 1) (gamma0_one_mem_strictPeriods 35) ?_ n
  intro τ
  rw [hF τ]
  simpa only [qParam_one, smul_eq_mul] using rowHasSum (nomeC (τ:ℂ)) (nome_disk τ) a b c d s

/-! Finite coefficient certificates. Each convolution is checked over integers;
the complex coefficient equality follows by the ordinary integer cast. -/

private lemma coeffMulJet (p r : PowerSeries ℂ) (a b : ℕ → ℤ) (n : ℕ) (hn : n ≤ 32)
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

private def stretchJet (d : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if d ∣ n then a (n/d) else 0

private lemma laneCoeff (d : ℕ) (hd : d ≠ 0) (e : ℕ) (a : ℕ → ℤ)
    (ha : ∀ j ≤ 32, PowerSeries.coeff j (basePS^e) = (a j : ℂ))
    (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (lanePS d hd e) = (stretchJet d a n : ℂ) := by
  unfold lanePS stretchJet
  rw [PowerSeries.coeff_expand]
  split_ifs with h
  · exact ha _ ((Nat.div_le_self n d).trans hn)
  · simp

private lemma lane35_small (e n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (lanePS 35 (by decide) e) = if n=0 then 1 else 0 := by
  have h0 : PowerSeries.coeff 0 (basePS^e) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [basePS, RNotesQseries.PartIV.Ch19.constantCoeff_qPochInfPS]
  unfold lanePS
  rw [PowerSeries.coeff_expand]
  by_cases h : n=0
  · subst n
    simp [h0]
  · have hnd : ¬ 35 ∣ n := by
      rintro ⟨k,hk⟩
      omega
    simp [h,hnd]

private lemma coeffMul35 (p : PowerSeries ℂ) (e n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (p * lanePS 35 (by decide) e) = PowerSeries.coeff n p := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_single n]
  · rw [Nat.sub_self, lane35_small e 0 (by decide)]
    simp
  · intro i hi hine
    have hi' := Finset.mem_range.mp hi
    rw [lane35_small e (n-i) (by omega), if_neg (by omega), mul_zero]
  · simp

private def shiftJet (s : ℕ) (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  if s ≤ n then a (n-s) else 0

private lemma rowCoeff (a b c d s : ℕ) (j : ℕ → ℤ)
    (hj : ∀ n ≤ 32, PowerSeries.coeff n (triplePS a b c) = (j n : ℂ))
    (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (rowPS a b c d s) = (shiftJet s j n : ℂ) := by
  unfold rowPS shiftJet
  rw [PowerSeries.coeff_mul_X_pow']
  split_ifs with h
  · rw [coeffMul35 _ d (n-s) (by omega)]
    exact hj _ (by omega)
  · simp

private def jetPow0 (n : ℕ) : ℤ := if n=0 then 1 else 0

private lemma powCoeff0 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^0) = (jetPow0 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff0C n hn

private def jetPow1 (n : ℕ) : ℤ :=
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

private lemma powCoeff1 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^1) = (jetPow1 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff1C n hn

private def jetPow2 (n : ℕ) : ℤ :=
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

private lemma powCoeff2 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^2) = (jetPow2 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff2C n hn

private def jetPow3 (n : ℕ) : ℤ :=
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

private lemma powCoeff3 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^3) = (jetPow3 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff3C n hn

private def jetPow4 (n : ℕ) : ℤ :=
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

private lemma powCoeff4 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^4) = (jetPow4 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff4C n hn

private def jetPow5 (n : ℕ) : ℤ :=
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

private lemma powCoeff5 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^5) = (jetPow5 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff5C n hn

private def jetPow6 (n : ℕ) : ℤ :=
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

private lemma powCoeff6 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^6) = (jetPow6 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff6C n hn

private def jetPow7 (n : ℕ) : ℤ :=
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

private lemma powCoeff7 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^7) = (jetPow7 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff7C n hn

private def jetPow8 (n : ℕ) : ℤ :=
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

private lemma powCoeff8 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (basePS^8) = (jetPow8 n : ℂ) :=
  RNotes.PartI.Chapter17.Entry_17_2_5_Coeff.powCoeff8C n hn

private def jetPair0 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -7
  | 2 => 14
  | 3 => 7
  | 4 => -49
  | 5 => 20
  | 6 => 42
  | 7 => 27
  | 8 => -56
  | 9 => -84
  | 10 => 76
  | 11 => -49
  | 12 => 71
  | 13 => 154
  | 14 => 6
  | 15 => -224
  | 16 => -140
  | 17 => -27
  | 18 => -98
  | 19 => 456
  | 20 => 266
  | 21 => 245
  | 22 => -686
  | 23 => -301
  | 24 => 267
  | 25 => -608
  | 26 => 294
  | 27 => 280
  | 28 => 588
  | 29 => -28
  | 30 => 182
  | 31 => -343
  | 32 => -162
  | _ => 0

private lemma pairCoeff0 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 7 1) = (jetPair0 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow7 (stretchJet 5 jetPow1) n hn powCoeff7
    (laneCoeff 5 (by decide) 1 jetPow1 powCoeff1)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow7 i * stretchJet 5 jetPow1 (n-i)) = jetPair0 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple0 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -7
  | 2 => 14
  | 3 => 7
  | 4 => -49
  | 5 => 20
  | 6 => 42
  | 7 => 20
  | 8 => -7
  | 9 => -182
  | 10 => 27
  | 11 => 294
  | 12 => -69
  | 13 => -140
  | 14 => -169
  | 15 => 70
  | 16 => 644
  | 17 => -461
  | 18 => -441
  | 19 => 239
  | 20 => -224
  | 21 => 588
  | 22 => 49
  | 23 => -399
  | 24 => 1569
  | 25 => -951
  | 26 => -1764
  | 27 => 868
  | 28 => -903
  | 29 => 1589
  | 30 => -945
  | 31 => -2401
  | 32 => 4780
  | _ => 0

private lemma tripleCoeff0 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 7 1 7) = (jetTriple0 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair0 (stretchJet 7 jetPow7) n hn pairCoeff0
    (laneCoeff 7 (by decide) 7 jetPow7 powCoeff7)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair0 i * stretchJet 7 jetPow7 (n-i)) = jetTriple0 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair1 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => -6
  | 6 => 7
  | 7 => 8
  | 10 => 7
  | 11 => -14
  | 12 => -22
  | 15 => 20
  | 16 => -7
  | 17 => 14
  | 20 => -35
  | 21 => 49
  | 22 => 43
  | 25 => -42
  | 26 => -20
  | 27 => -84
  | 30 => 49
  | 31 => -42
  | 32 => 49
  | _ => 0

private lemma pairCoeff1 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 1 7) = (jetPair1 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow1 (stretchJet 5 jetPow7) n hn powCoeff1
    (laneCoeff 5 (by decide) 7 jetPow7 powCoeff7)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow1 i * stretchJet 5 jetPow7 (n-i)) = jetPair1 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple1 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => -6
  | 6 => 7
  | 7 => 7
  | 8 => 1
  | 9 => 1
  | 10 => 7
  | 11 => -14
  | 12 => -16
  | 13 => -7
  | 14 => -9
  | 15 => 21
  | 16 => -6
  | 17 => 7
  | 18 => 14
  | 19 => 28
  | 20 => -42
  | 21 => 41
  | 22 => 23
  | 23 => 7
  | 24 => -21
  | 25 => -28
  | 26 => 2
  | 27 => -49
  | 28 => -49
  | 29 => -63
  | 30 => 56
  | 31 => -56
  | 32 => 91
  | _ => 0

private lemma tripleCoeff1 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 1 7 1) = (jetTriple1 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair1 (stretchJet 7 jetPow1) n hn pairCoeff1
    (laneCoeff 7 (by decide) 1 jetPow1 powCoeff1)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair1 i * stretchJet 7 jetPow1 (n-i)) = jetTriple1 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair2 (n : ℕ) : ℤ :=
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

private lemma pairCoeff2 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 8 0) = (jetPair2 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow8 (stretchJet 5 jetPow0) n hn powCoeff8
    (laneCoeff 5 (by decide) 0 jetPow0 powCoeff0)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow8 i * stretchJet 5 jetPow0 (n-i)) = jetPair2 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple2 (n : ℕ) : ℤ :=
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

private lemma tripleCoeff2 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 8 0 0) = (jetTriple2 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair2 (stretchJet 7 jetPow0) n hn pairCoeff2
    (laneCoeff 7 (by decide) 0 jetPow0 powCoeff0)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair2 i * stretchJet 7 jetPow0 (n-i)) = jetTriple2 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair3 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 5 => -8
  | 10 => 20
  | 20 => -70
  | 25 => 64
  | 30 => 56
  | _ => 0

private lemma pairCoeff3 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 0 8) = (jetPair3 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow0 (stretchJet 5 jetPow8) n hn powCoeff0
    (laneCoeff 5 (by decide) 8 jetPow8 powCoeff8)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow0 i * stretchJet 5 jetPow8 (n-i)) = jetPair3 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple3 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 5 => -8
  | 7 => -8
  | 10 => 20
  | 12 => 64
  | 14 => 20
  | 17 => -160
  | 19 => -160
  | 20 => -70
  | 24 => 400
  | 25 => 64
  | 27 => 560
  | 28 => -70
  | 30 => 56
  | 32 => -512
  | _ => 0

private lemma tripleCoeff3 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 0 8 8) = (jetTriple3 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair3 (stretchJet 7 jetPow8) n hn pairCoeff3
    (laneCoeff 7 (by decide) 8 jetPow8 powCoeff8)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair3 i * stretchJet 7 jetPow8 (n-i)) = jetTriple3 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair4 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -7
  | 2 => 14
  | 3 => 7
  | 4 => -49
  | 5 => 20
  | 6 => 42
  | 7 => 27
  | 8 => -56
  | 9 => -84
  | 10 => 76
  | 11 => -49
  | 12 => 71
  | 13 => 154
  | 14 => 6
  | 15 => -224
  | 16 => -140
  | 17 => -27
  | 18 => -98
  | 19 => 456
  | 20 => 266
  | 21 => 245
  | 22 => -686
  | 23 => -301
  | 24 => 267
  | 25 => -608
  | 26 => 294
  | 27 => 280
  | 28 => 588
  | 29 => -28
  | 30 => 182
  | 31 => -343
  | 32 => -162
  | _ => 0

private lemma pairCoeff4 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 7 1) = (jetPair4 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow7 (stretchJet 5 jetPow1) n hn powCoeff7
    (laneCoeff 5 (by decide) 1 jetPow1 powCoeff1)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow7 i * stretchJet 5 jetPow1 (n-i)) = jetPair4 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple4 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -7
  | 2 => 14
  | 3 => 7
  | 4 => -49
  | 5 => 20
  | 6 => 42
  | 7 => 26
  | 8 => -49
  | 9 => -98
  | 10 => 69
  | 12 => 51
  | 13 => 112
  | 14 => -22
  | 15 => -161
  | 16 => -70
  | 17 => -110
  | 19 => 365
  | 20 => 70
  | 21 => 212
  | 22 => -406
  | 23 => -77
  | 24 => 218
  | 25 => -461
  | 26 => -233
  | 27 => -140
  | 28 => 337
  | 29 => 882
  | 30 => 623
  | 31 => -583
  | 32 => 544
  | _ => 0

private lemma tripleCoeff4 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 7 1 1) = (jetTriple4 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair4 (stretchJet 7 jetPow1) n hn pairCoeff4
    (laneCoeff 7 (by decide) 1 jetPow1 powCoeff1)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair4 i * stretchJet 7 jetPow1 (n-i)) = jetTriple4 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair5 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => -6
  | 6 => 7
  | 7 => 8
  | 10 => 7
  | 11 => -14
  | 12 => -22
  | 15 => 20
  | 16 => -7
  | 17 => 14
  | 20 => -35
  | 21 => 49
  | 22 => 43
  | 25 => -42
  | 26 => -20
  | 27 => -84
  | 30 => 49
  | 31 => -42
  | 32 => 49
  | _ => 0

private lemma pairCoeff5 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 1 7) = (jetPair5 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow1 (stretchJet 5 jetPow7) n hn powCoeff1
    (laneCoeff 5 (by decide) 7 jetPow7 powCoeff7)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow1 i * stretchJet 5 jetPow7 (n-i)) = jetPair5 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple5 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 5 => -6
  | 6 => 7
  | 7 => 1
  | 8 => 7
  | 9 => 7
  | 10 => 7
  | 11 => -14
  | 12 => 20
  | 13 => -49
  | 14 => -42
  | 15 => 6
  | 16 => -21
  | 17 => -35
  | 18 => 98
  | 19 => 70
  | 20 => 63
  | 21 => 168
  | 22 => -104
  | 23 => 42
  | 25 => -238
  | 26 => -370
  | 27 => 210
  | 28 => -336
  | 29 => 28
  | 31 => 203
  | 32 => 245
  | _ => 0

private lemma tripleCoeff5 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 1 7 7) = (jetTriple5 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair5 (stretchJet 7 jetPow7) n hn pairCoeff5
    (laneCoeff 7 (by decide) 7 jetPow7 powCoeff7)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair5 i * stretchJet 7 jetPow7 (n-i)) = jetTriple5 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair6 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -6
  | 2 => 9
  | 3 => 10
  | 4 => -30
  | 5 => -2
  | 6 => 23
  | 7 => 24
  | 8 => -20
  | 9 => -10
  | 10 => 17
  | 11 => -70
  | 12 => -44
  | 13 => 80
  | 14 => 170
  | 15 => -56
  | 16 => 25
  | 17 => -122
  | 18 => -270
  | 19 => 10
  | 20 => 108
  | 21 => 370
  | 22 => -34
  | 23 => 140
  | 24 => -40
  | 25 => -300
  | 26 => -409
  | 27 => 132
  | 28 => 280
  | 29 => -300
  | 30 => 408
  | 31 => -236
  | 32 => 557
  | _ => 0

private lemma pairCoeff6 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 6 2) = (jetPair6 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow6 (stretchJet 5 jetPow2) n hn powCoeff6
    (laneCoeff 5 (by decide) 2 jetPow2 powCoeff2)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow6 i * stretchJet 5 jetPow2 (n-i)) = jetPair6 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple6 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -6
  | 2 => 9
  | 3 => 10
  | 4 => -30
  | 5 => -2
  | 6 => 23
  | 7 => 22
  | 8 => -8
  | 9 => -28
  | 10 => -3
  | 11 => -10
  | 12 => -40
  | 13 => 34
  | 14 => 121
  | 15 => -10
  | 16 => 36
  | 17 => -166
  | 18 => -100
  | 19 => 100
  | 20 => -75
  | 21 => 8
  | 22 => 86
  | 23 => 118
  | 24 => 207
  | 25 => 250
  | 26 => -389
  | 27 => -118
  | 28 => -581
  | 29 => -222
  | 30 => 92
  | 31 => 10
  | 32 => 1257
  | _ => 0

private lemma tripleCoeff6 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 6 2 2) = (jetTriple6 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair6 (stretchJet 7 jetPow2) n hn pairCoeff6
    (laneCoeff 7 (by decide) 2 jetPow2 powCoeff2)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair6 i * stretchJet 7 jetPow2 (n-i)) = jetTriple6 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair7 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -2
  | 2 => -1
  | 3 => 2
  | 4 => 1
  | 5 => -4
  | 6 => 10
  | 7 => 6
  | 8 => -14
  | 9 => -8
  | 10 => -2
  | 11 => -6
  | 12 => -9
  | 13 => 32
  | 14 => 24
  | 15 => 20
  | 16 => -36
  | 17 => -10
  | 18 => -10
  | 19 => -28
  | 20 => 9
  | 21 => 28
  | 22 => 30
  | 23 => -64
  | 24 => -12
  | 25 => -56
  | 26 => 80
  | 27 => 2
  | 28 => 90
  | 29 => 80
  | 30 => -56
  | 31 => -12
  | 32 => -23
  | _ => 0

private lemma pairCoeff7 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 2 6) = (jetPair7 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow2 (stretchJet 5 jetPow6) n hn powCoeff2
    (laneCoeff 5 (by decide) 6 jetPow6 powCoeff6)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow2 i * stretchJet 5 jetPow6 (n-i)) = jetPair7 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple7 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -2
  | 2 => -1
  | 3 => 2
  | 4 => 1
  | 5 => -4
  | 6 => 10
  | 8 => -2
  | 9 => -2
  | 10 => -14
  | 11 => -12
  | 12 => 15
  | 13 => -28
  | 14 => -3
  | 15 => 86
  | 16 => 3
  | 17 => 20
  | 18 => 35
  | 19 => -10
  | 20 => -93
  | 21 => -52
  | 22 => -236
  | 23 => 70
  | 24 => 50
  | 25 => -40
  | 26 => 127
  | 27 => 336
  | 28 => 168
  | 30 => -46
  | 31 => -110
  | 32 => 133
  | _ => 0

private lemma tripleCoeff7 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 2 6 6) = (jetTriple7 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair7 (stretchJet 7 jetPow6) n hn pairCoeff7
    (laneCoeff 7 (by decide) 6 jetPow6 powCoeff6)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair7 i * stretchJet 7 jetPow6 (n-i)) = jetTriple7 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair8 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -5
  | 2 => 5
  | 3 => 10
  | 4 => -15
  | 5 => -9
  | 6 => 10
  | 7 => 10
  | 8 => -15
  | 9 => 25
  | 10 => 27
  | 11 => -30
  | 12 => -80
  | 13 => -20
  | 14 => 80
  | 15 => -12
  | 16 => 125
  | 17 => 60
  | 18 => -75
  | 19 => -170
  | 20 => -90
  | 21 => -15
  | 22 => 15
  | 23 => 240
  | 24 => 85
  | 25 => 136
  | 26 => -340
  | 27 => 90
  | 28 => 35
  | 29 => -155
  | 30 => 45
  | 31 => -90
  | 32 => 145
  | _ => 0

private lemma pairCoeff8 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 5 3) = (jetPair8 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow5 (stretchJet 5 jetPow3) n hn powCoeff5
    (laneCoeff 5 (by decide) 3 jetPow3 powCoeff3)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow5 i * stretchJet 5 jetPow3 (n-i)) = jetPair8 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple8 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -5
  | 2 => 5
  | 3 => 10
  | 4 => -15
  | 5 => -9
  | 6 => 10
  | 7 => 7
  | 9 => 10
  | 10 => -3
  | 11 => 15
  | 12 => -53
  | 13 => -50
  | 14 => 50
  | 15 => 33
  | 16 => 50
  | 17 => -21
  | 18 => 15
  | 19 => 70
  | 20 => -30
  | 21 => -250
  | 22 => 26
  | 23 => -110
  | 24 => -45
  | 25 => 286
  | 26 => 125
  | 27 => 410
  | 28 => 130
  | 29 => -275
  | 30 => -550
  | 31 => -210
  | 32 => -413
  | _ => 0

private lemma tripleCoeff8 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 5 3 3) = (jetTriple8 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair8 (stretchJet 7 jetPow3) n hn pairCoeff8
    (laneCoeff 7 (by decide) 3 jetPow3 powCoeff3)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair8 i * stretchJet 7 jetPow3 (n-i)) = jetTriple8 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetPair9 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -3
  | 3 => 5
  | 5 => -5
  | 6 => 8
  | 8 => -25
  | 10 => 14
  | 11 => 20
  | 13 => 25
  | 15 => -46
  | 16 => -65
  | 18 => 50
  | 20 => 85
  | 21 => -12
  | 23 => -75
  | 25 => 29
  | 26 => 58
  | 28 => -45
  | 30 => -250
  | 31 => 122
  | _ => 0

private lemma pairCoeff9 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (pairPS 3 5) = (jetPair9 n : ℂ) := by
  unfold pairPS
  rw [coeffMulJet _ _ jetPow3 (stretchJet 5 jetPow5) n hn powCoeff3
    (laneCoeff 5 (by decide) 5 jetPow5 powCoeff5)]
  have h : (∑ i ∈ Finset.range (n+1), jetPow3 i * stretchJet 5 jetPow5 (n-i)) = jetPair9 n := by
    interval_cases n <;> decide
  exact_mod_cast h

private def jetTriple9 (n : ℕ) : ℤ :=
  match n with
  | 0 => 1
  | 1 => -3
  | 3 => 5
  | 5 => -5
  | 6 => 8
  | 7 => -5
  | 8 => -10
  | 10 => -11
  | 11 => 20
  | 12 => 25
  | 13 => -15
  | 14 => 5
  | 15 => 64
  | 16 => -65
  | 17 => -45
  | 18 => -50
  | 19 => -25
  | 21 => -2
  | 22 => 75
  | 23 => 250
  | 24 => 120
  | 25 => -121
  | 26 => 8
  | 27 => -220
  | 29 => -435
  | 30 => -200
  | 31 => 187
  | 32 => 305
  | _ => 0

private lemma tripleCoeff9 (n : ℕ) (hn : n ≤ 32) :
    PowerSeries.coeff n (triplePS 3 5 5) = (jetTriple9 n : ℂ) := by
  unfold triplePS
  rw [coeffMulJet _ _ jetPair9 (stretchJet 7 jetPow5) n hn pairCoeff9
    (laneCoeff 7 (by decide) 5 jetPow5 powCoeff5)]
  have h : (∑ i ∈ Finset.range (n+1), jetPair9 i * stretchJet 7 jetPow5 (n-i)) = jetTriple9 n := by
    interval_cases n <;> decide
  exact_mod_cast h

/-! The ten rows, all weight eight. The modularity tests use the
existing proved eta-quotient criterion. -/

private def etaRow0 (j : ℕ) : ℤ :=
  if j=1 then 7 else if j=5 then 1 else if j=7 then 7 else if j=35 then 1 else 0

private lemma etaCriterion0 : EtaQuotientCriterion 35 etaRow0 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨12005, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow0, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow0, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow0
    split_ifs <;> norm_num

private lemma etaMon0 (z : ℂ) :
    etaQuotient 35 etaRow0 z =
      (ModularForm.eta z)^7 * (ModularForm.eta (5*z))^1 * (ModularForm.eta (7*z))^7 * (ModularForm.eta (35*z))^1 := by
  norm_num [etaQuotient, divisors35, etaRow0, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue0 (τ : ℍ) :
    etaQuotient 35 etaRow0 (τ:ℂ) = rowValue 7 1 7 1 4 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow0 z = rowValue 7 1 7 1 4 (nomeC z)
  simp only [etaMon0,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^96 *
        (eulerDisk643 (nomeC z)^7 * eulerDisk643 (nomeC z^5)^1 *
         eulerDisk643 (nomeC z^7)^7 * eulerDisk643 (nomeC z^35)^1) := by ring
    _ = _ := by
      rw [show phaseC z^96 = nomeC z^4 from phase_power 4 z]
      ring

private def etaRow1 (j : ℕ) : ℤ :=
  if j=1 then 1 else if j=5 then 7 else if j=7 then 1 else if j=35 then 7 else 0

private lemma etaCriterion1 : EtaQuotientCriterion 35 etaRow1 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨187578125, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow1, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow1, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow1
    split_ifs <;> norm_num

private lemma etaMon1 (z : ℂ) :
    etaQuotient 35 etaRow1 z =
      (ModularForm.eta z)^1 * (ModularForm.eta (5*z))^7 * (ModularForm.eta (7*z))^1 * (ModularForm.eta (35*z))^7 := by
  norm_num [etaQuotient, divisors35, etaRow1, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue1 (τ : ℍ) :
    etaQuotient 35 etaRow1 (τ:ℂ) = rowValue 1 7 1 7 12 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow1 z = rowValue 1 7 1 7 12 (nomeC z)
  simp only [etaMon1,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^288 *
        (eulerDisk643 (nomeC z)^1 * eulerDisk643 (nomeC z^5)^7 *
         eulerDisk643 (nomeC z^7)^1 * eulerDisk643 (nomeC z^35)^7) := by ring
    _ = _ := by
      rw [show phaseC z^288 = nomeC z^12 from phase_power 12 z]
      ring

private def etaRow2 (j : ℕ) : ℤ :=
  if j=1 then 8 else if j=5 then 0 else if j=7 then 0 else if j=35 then 8 else 0

private lemma etaCriterion2 : EtaQuotientCriterion 35 etaRow2 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow2, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow2, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow2
    split_ifs <;> norm_num

private lemma etaMon2 (z : ℂ) :
    etaQuotient 35 etaRow2 z =
      (ModularForm.eta z)^8 * (ModularForm.eta (5*z))^0 * (ModularForm.eta (7*z))^0 * (ModularForm.eta (35*z))^8 := by
  norm_num [etaQuotient, divisors35, etaRow2, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue2 (τ : ℍ) :
    etaQuotient 35 etaRow2 (τ:ℂ) = rowValue 8 0 0 8 12 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow2 z = rowValue 8 0 0 8 12 (nomeC z)
  simp only [etaMon2,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^288 *
        (eulerDisk643 (nomeC z)^8 * eulerDisk643 (nomeC z^5)^0 *
         eulerDisk643 (nomeC z^7)^0 * eulerDisk643 (nomeC z^35)^8) := by ring
    _ = _ := by
      rw [show phaseC z^288 = nomeC z^12 from phase_power 12 z]
      ring

private def etaRow3 (j : ℕ) : ℤ :=
  if j=1 then 0 else if j=5 then 8 else if j=7 then 8 else if j=35 then 0 else 0

private lemma etaCriterion3 : EtaQuotientCriterion 35 etaRow3 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow3, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow3, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow3
    split_ifs <;> norm_num

private lemma etaMon3 (z : ℂ) :
    etaQuotient 35 etaRow3 z =
      (ModularForm.eta z)^0 * (ModularForm.eta (5*z))^8 * (ModularForm.eta (7*z))^8 * (ModularForm.eta (35*z))^0 := by
  norm_num [etaQuotient, divisors35, etaRow3, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue3 (τ : ℍ) :
    etaQuotient 35 etaRow3 (τ:ℂ) = rowValue 0 8 8 0 4 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow3 z = rowValue 0 8 8 0 4 (nomeC z)
  simp only [etaMon3,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^96 *
        (eulerDisk643 (nomeC z)^0 * eulerDisk643 (nomeC z^5)^8 *
         eulerDisk643 (nomeC z^7)^8 * eulerDisk643 (nomeC z^35)^0) := by ring
    _ = _ := by
      rw [show phaseC z^96 = nomeC z^4 from phase_power 4 z]
      ring

private def etaRow4 (j : ℕ) : ℤ :=
  if j=1 then 7 else if j=5 then 1 else if j=7 then 1 else if j=35 then 7 else 0

private lemma etaCriterion4 : EtaQuotientCriterion 35 etaRow4 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow4, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow4, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow4
    split_ifs <;> norm_num

private lemma etaMon4 (z : ℂ) :
    etaQuotient 35 etaRow4 z =
      (ModularForm.eta z)^7 * (ModularForm.eta (5*z))^1 * (ModularForm.eta (7*z))^1 * (ModularForm.eta (35*z))^7 := by
  norm_num [etaQuotient, divisors35, etaRow4, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue4 (τ : ℍ) :
    etaQuotient 35 etaRow4 (τ:ℂ) = rowValue 7 1 1 7 11 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow4 z = rowValue 7 1 1 7 11 (nomeC z)
  simp only [etaMon4,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^264 *
        (eulerDisk643 (nomeC z)^7 * eulerDisk643 (nomeC z^5)^1 *
         eulerDisk643 (nomeC z^7)^1 * eulerDisk643 (nomeC z^35)^7) := by ring
    _ = _ := by
      rw [show phaseC z^264 = nomeC z^11 from phase_power 11 z]
      ring

private def etaRow5 (j : ℕ) : ℤ :=
  if j=1 then 1 else if j=5 then 7 else if j=7 then 7 else if j=35 then 1 else 0

private lemma etaCriterion5 : EtaQuotientCriterion 35 etaRow5 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow5, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow5, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow5
    split_ifs <;> norm_num

private lemma etaMon5 (z : ℂ) :
    etaQuotient 35 etaRow5 z =
      (ModularForm.eta z)^1 * (ModularForm.eta (5*z))^7 * (ModularForm.eta (7*z))^7 * (ModularForm.eta (35*z))^1 := by
  norm_num [etaQuotient, divisors35, etaRow5, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue5 (τ : ℍ) :
    etaQuotient 35 etaRow5 (τ:ℂ) = rowValue 1 7 7 1 5 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow5 z = rowValue 1 7 7 1 5 (nomeC z)
  simp only [etaMon5,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^120 *
        (eulerDisk643 (nomeC z)^1 * eulerDisk643 (nomeC z^5)^7 *
         eulerDisk643 (nomeC z^7)^7 * eulerDisk643 (nomeC z^35)^1) := by ring
    _ = _ := by
      rw [show phaseC z^120 = nomeC z^5 from phase_power 5 z]
      ring

private def etaRow6 (j : ℕ) : ℤ :=
  if j=1 then 6 else if j=5 then 2 else if j=7 then 2 else if j=35 then 6 else 0

private lemma etaCriterion6 : EtaQuotientCriterion 35 etaRow6 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow6, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow6, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow6
    split_ifs <;> norm_num

private lemma etaMon6 (z : ℂ) :
    etaQuotient 35 etaRow6 z =
      (ModularForm.eta z)^6 * (ModularForm.eta (5*z))^2 * (ModularForm.eta (7*z))^2 * (ModularForm.eta (35*z))^6 := by
  norm_num [etaQuotient, divisors35, etaRow6, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue6 (τ : ℍ) :
    etaQuotient 35 etaRow6 (τ:ℂ) = rowValue 6 2 2 6 10 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow6 z = rowValue 6 2 2 6 10 (nomeC z)
  simp only [etaMon6,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^240 *
        (eulerDisk643 (nomeC z)^6 * eulerDisk643 (nomeC z^5)^2 *
         eulerDisk643 (nomeC z^7)^2 * eulerDisk643 (nomeC z^35)^6) := by ring
    _ = _ := by
      rw [show phaseC z^240 = nomeC z^10 from phase_power 10 z]
      ring

private def etaRow7 (j : ℕ) : ℤ :=
  if j=1 then 2 else if j=5 then 6 else if j=7 then 6 else if j=35 then 2 else 0

private lemma etaCriterion7 : EtaQuotientCriterion 35 etaRow7 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow7, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow7, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow7
    split_ifs <;> norm_num

private lemma etaMon7 (z : ℂ) :
    etaQuotient 35 etaRow7 z =
      (ModularForm.eta z)^2 * (ModularForm.eta (5*z))^6 * (ModularForm.eta (7*z))^6 * (ModularForm.eta (35*z))^2 := by
  norm_num [etaQuotient, divisors35, etaRow7, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue7 (τ : ℍ) :
    etaQuotient 35 etaRow7 (τ:ℂ) = rowValue 2 6 6 2 6 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow7 z = rowValue 2 6 6 2 6 (nomeC z)
  simp only [etaMon7,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^144 *
        (eulerDisk643 (nomeC z)^2 * eulerDisk643 (nomeC z^5)^6 *
         eulerDisk643 (nomeC z^7)^6 * eulerDisk643 (nomeC z^35)^2) := by ring
    _ = _ := by
      rw [show phaseC z^144 = nomeC z^6 from phase_power 6 z]
      ring

private def etaRow8 (j : ℕ) : ℤ :=
  if j=1 then 5 else if j=5 then 3 else if j=7 then 3 else if j=35 then 5 else 0

private lemma etaCriterion8 : EtaQuotientCriterion 35 etaRow8 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow8, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow8, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow8
    split_ifs <;> norm_num

private lemma etaMon8 (z : ℂ) :
    etaQuotient 35 etaRow8 z =
      (ModularForm.eta z)^5 * (ModularForm.eta (5*z))^3 * (ModularForm.eta (7*z))^3 * (ModularForm.eta (35*z))^5 := by
  norm_num [etaQuotient, divisors35, etaRow8, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue8 (τ : ℍ) :
    etaQuotient 35 etaRow8 (τ:ℂ) = rowValue 5 3 3 5 9 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow8 z = rowValue 5 3 3 5 9 (nomeC z)
  simp only [etaMon8,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^216 *
        (eulerDisk643 (nomeC z)^5 * eulerDisk643 (nomeC z^5)^3 *
         eulerDisk643 (nomeC z^7)^3 * eulerDisk643 (nomeC z^35)^5) := by ring
    _ = _ := by
      rw [show phaseC z^216 = nomeC z^9 from phase_power 9 z]
      ring

private def etaRow9 (j : ℕ) : ℤ :=
  if j=1 then 3 else if j=5 then 5 else if j=7 then 5 else if j=35 then 3 else 0

private lemma etaCriterion9 : EtaQuotientCriterion 35 etaRow9 8 := by
  refine ⟨by decide, by decide, ?_, ⟨4, by norm_num⟩, by decide, by decide, ⟨1500625, ?_⟩, ?_⟩
  · norm_num [etaQuotientWeight, divisors35, etaRow9, Finset.sum_insert]
  · norm_num [etaCharacterArgument, divisors35, etaRow9, Finset.prod_insert, zpow_natCast]
  · intro j hj
    apply etaQuotientCuspOrder_nonneg_of_nonneg
    intro t ht
    unfold etaRow9
    split_ifs <;> norm_num

private lemma etaMon9 (z : ℂ) :
    etaQuotient 35 etaRow9 z =
      (ModularForm.eta z)^3 * (ModularForm.eta (5*z))^5 * (ModularForm.eta (7*z))^5 * (ModularForm.eta (35*z))^3 := by
  norm_num [etaQuotient, divisors35, etaRow9, Finset.prod_insert, zpow_natCast] <;> ring

private lemma etaValue9 (τ : ℍ) :
    etaQuotient 35 etaRow9 (τ:ℂ) = rowValue 3 5 5 3 7 (nomeC (τ:ℂ)) := by
  let z : ℂ := τ
  have h1 : ModularForm.eta z = phaseC z * eulerDisk643 (nomeC z) := by
    simpa using eta_scale 1 z
  have h5 : ModularForm.eta (5*z) = phaseC z^5 * eulerDisk643 (nomeC z^5) := eta_scale 5 z
  have h7 : ModularForm.eta (7*z) = phaseC z^7 * eulerDisk643 (nomeC z^7) := eta_scale 7 z
  have h35 : ModularForm.eta (35*z) = phaseC z^35 * eulerDisk643 (nomeC z^35) := eta_scale 35 z
  change etaQuotient 35 etaRow9 z = rowValue 3 5 5 3 7 (nomeC z)
  simp only [etaMon9,h1,h5,h7,h35]
  unfold rowValue
  calc
    _ = phaseC z^168 *
        (eulerDisk643 (nomeC z)^3 * eulerDisk643 (nomeC z^5)^5 *
         eulerDisk643 (nomeC z^7)^5 * eulerDisk643 (nomeC z^35)^3) := by ring
    _ = _ := by
      rw [show phaseC z^168 = nomeC z^7 from phase_power 7 z]
      ring

private lemma qexp_add (F G : ModularForm (Gamma0Real 35) 8) :
    gamma0QExpansion (F+G) = gamma0QExpansion F + gamma0QExpansion G := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_add] using ModularForm.qExpansion_add
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 35) F G

private lemma qexp_sub (F G : ModularForm (Gamma0Real 35) 8) :
    gamma0QExpansion (F-G) = gamma0QExpansion F - gamma0QExpansion G := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_sub] using ModularForm.qExpansion_sub
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 35) F G

private lemma qexp_smul (c : ℂ) (F : ModularForm (Gamma0Real 35) 8) :
    gamma0QExpansion (c • F) = c • gamma0QExpansion F := by
  unfold gamma0QExpansion
  simpa only [FunLike.coe_smul] using ModularForm.qExpansion_smul
    (by norm_num : (0:ℝ)<1) (gamma0_one_mem_strictPeriods 35) c F

private lemma bound35 : SturmBound 35 8 = 32 := by
  rw [SturmBound, Gamma0_index_35] <;> norm_num

private def clearedPolynomial {K : Type*} [CommRing K] (a b c d : K) : K :=
  (a^7 * b^1 * c^7 * d^1) + 125 * (a^1 * b^7 * c^1 * d^7) + (a^8 * b^0 * c^0 * d^8) - (a^0 * b^8 * c^8 * d^0) + 7 * (a^7 * b^1 * c^1 * d^7) + 7 * (a^1 * b^7 * c^7 * d^1) + 7 * (a^6 * b^2 * c^2 * d^6) - 7 * (a^2 * b^6 * c^6 * d^2) - 14 * (a^5 * b^3 * c^3 * d^5) - 14 * (a^3 * b^5 * c^5 * d^3)

private lemma etaIdentity (τ : ℍ) :
    clearedPolynomial (ModularForm.eta (τ:ℂ)) (ModularForm.eta (5*(τ:ℂ)))
      (ModularForm.eta (7*(τ:ℂ))) (ModularForm.eta (35*(τ:ℂ))) = 0 := by
  obtain ⟨F0,h0⟩ := etaQuotientModularCriterion 35 etaRow0 8 etaCriterion0
  obtain ⟨F1,h1⟩ := etaQuotientModularCriterion 35 etaRow1 8 etaCriterion1
  obtain ⟨F2,h2⟩ := etaQuotientModularCriterion 35 etaRow2 8 etaCriterion2
  obtain ⟨F3,h3⟩ := etaQuotientModularCriterion 35 etaRow3 8 etaCriterion3
  obtain ⟨F4,h4⟩ := etaQuotientModularCriterion 35 etaRow4 8 etaCriterion4
  obtain ⟨F5,h5⟩ := etaQuotientModularCriterion 35 etaRow5 8 etaCriterion5
  obtain ⟨F6,h6⟩ := etaQuotientModularCriterion 35 etaRow6 8 etaCriterion6
  obtain ⟨F7,h7⟩ := etaQuotientModularCriterion 35 etaRow7 8 etaCriterion7
  obtain ⟨F8,h8⟩ := etaQuotientModularCriterion 35 etaRow8 8 etaCriterion8
  obtain ⟨F9,h9⟩ := etaQuotientModularCriterion 35 etaRow9 8 etaCriterion9
  have he0 := rowExpansion 7 1 7 1 4 F0 (fun w => (h0 w).trans (etaValue0 w))
  have he1 := rowExpansion 1 7 1 7 12 F1 (fun w => (h1 w).trans (etaValue1 w))
  have he2 := rowExpansion 8 0 0 8 12 F2 (fun w => (h2 w).trans (etaValue2 w))
  have he3 := rowExpansion 0 8 8 0 4 F3 (fun w => (h3 w).trans (etaValue3 w))
  have he4 := rowExpansion 7 1 1 7 11 F4 (fun w => (h4 w).trans (etaValue4 w))
  have he5 := rowExpansion 1 7 7 1 5 F5 (fun w => (h5 w).trans (etaValue5 w))
  have he6 := rowExpansion 6 2 2 6 10 F6 (fun w => (h6 w).trans (etaValue6 w))
  have he7 := rowExpansion 2 6 6 2 6 F7 (fun w => (h7 w).trans (etaValue7 w))
  have he8 := rowExpansion 5 3 3 5 9 F8 (fun w => (h8 w).trans (etaValue8 w))
  have he9 := rowExpansion 3 5 5 3 7 F9 (fun w => (h9 w).trans (etaValue9 w))
  let F : ModularForm (Gamma0Real 35) 8 := F0 + (125 : ℂ) • F1 + F2 - F3 + (7 : ℂ) • F4 + (7 : ℂ) • F5 + (7 : ℂ) • F6 - (7 : ℂ) • F7 - (14 : ℂ) • F8 - (14 : ℂ) • F9
  have hz : F = 0 := by
    apply sturm_theorem 35 8 (by norm_num)
    intro n hn
    rw [bound35] at hn
    dsimp only [F]
    simp only [qexp_add, qexp_sub, qexp_smul, he0, he1, he2, he3, he4, he5, he6, he7, he8, he9,
      map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    rw [rowCoeff 7 1 7 1 4 jetTriple0 tripleCoeff0 n hn]
    rw [rowCoeff 1 7 1 7 12 jetTriple1 tripleCoeff1 n hn]
    rw [rowCoeff 8 0 0 8 12 jetTriple2 tripleCoeff2 n hn]
    rw [rowCoeff 0 8 8 0 4 jetTriple3 tripleCoeff3 n hn]
    rw [rowCoeff 7 1 1 7 11 jetTriple4 tripleCoeff4 n hn]
    rw [rowCoeff 1 7 7 1 5 jetTriple5 tripleCoeff5 n hn]
    rw [rowCoeff 6 2 2 6 10 jetTriple6 tripleCoeff6 n hn]
    rw [rowCoeff 2 6 6 2 6 jetTriple7 tripleCoeff7 n hn]
    rw [rowCoeff 5 3 3 5 9 jetTriple8 tripleCoeff8 n hn]
    rw [rowCoeff 3 5 5 3 7 jetTriple9 tripleCoeff9 n hn]
    have h : shiftJet 4 jetTriple0 n + 125 * shiftJet 12 jetTriple1 n + shiftJet 12 jetTriple2 n - shiftJet 4 jetTriple3 n + 7 * shiftJet 11 jetTriple4 n + 7 * shiftJet 5 jetTriple5 n + 7 * shiftJet 10 jetTriple6 n - 7 * shiftJet 6 jetTriple7 n - 14 * shiftJet 9 jetTriple8 n - 14 * shiftJet 7 jetTriple9 n = 0 := by
      interval_cases n <;> decide
    exact_mod_cast h
  have h := congrArg (fun G : ModularForm (Gamma0Real 35) 8 => G τ) hz
  change F0 τ + 125 * F1 τ + F2 τ - F3 τ + 7 * F4 τ + 7 * F5 τ + 7 * F6 τ - 7 * F7 τ - 14 * F8 τ - 14 * F9 τ = 0 at h
  rw [h0 τ, h1 τ, h2 τ, h3 τ, h4 τ, h5 τ, h6 τ, h7 τ, h8 τ, h9 τ] at h
  rw [etaMon0, etaMon1, etaMon2, etaMon3, etaMon4, etaMon5, etaMon6, etaMon7, etaMon8, etaMon9] at h
  unfold clearedPolynomial
  linear_combination h

/-! Real-nome bridge and removal of the common denominator. -/

private lemma f_eq_real (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    f q = RNotes.PartI.Chapter02.T1RRAnalytic.E q := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast q q
    (by simpa [abs_of_pos hq0] using hq1)
  simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm

private lemma f_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : 0 < f q := by
  rw [f_eq_real q hq0 hq1]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.E_pos q hq0 hq1

private lemma f_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (f q : ℂ) = eulerDisk643 (q:ℂ) := by
  rw [f_eq_real q hq0 hq1]
  calc
    _ = qPochhammerInfinity (q:ℂ) (q:ℂ) :=
      RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast q q
        (by simpa [abs_of_pos hq0] using hq1)
    _ = _ := by
      unfold qPochhammerInfinity eulerDisk643
      apply tprod_congr
      intro n
      simp [qPochhammerFactor, pow_succ']

private lemma real_tau (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ τ : ℍ, 2*(Real.pi:ℂ)*Complex.I*(τ:ℂ) = (Real.log q:ℂ) := by
  let y : ℝ := -Real.log q/(2*Real.pi)
  have hy : 0 < y := div_pos (neg_pos.mpr (Real.log_neg hq0 hq1)) (by positivity)
  let τ : ℍ := ⟨(y:ℂ)*Complex.I, by simpa [Complex.mul_im] using hy⟩
  refine ⟨τ, ?_⟩
  change 2*(Real.pi:ℂ)*Complex.I*((y:ℂ)*Complex.I) = _
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  calc
    _ = 2*(Real.pi:ℂ)*(y:ℂ)*Complex.I^2 := by ring
    _ = _ := by
      rw [Complex.I_sq]
      dsimp [y]
      push_cast
      field_simp [hπ] <;> ring

private lemma real_phase (q : ℝ) (τ : ℍ)
    (hτ : 2*(Real.pi:ℂ)*Complex.I*(τ:ℂ) = (Real.log q:ℂ)) :
    phaseC (τ:ℂ) = (Real.exp (Real.log q/24):ℂ) := by
  unfold phaseC
  have he : (Real.pi:ℂ)*Complex.I*(τ:ℂ)/12 = (Real.log q:ℂ)/24 := by
    linear_combination (1/24:ℂ)*hτ
  rw [he, Complex.ofReal_exp]
  push_cast <;> rfl

private lemma real_nome (q : ℝ) (hq0 : 0 < q) (τ : ℍ)
    (hτ : 2*(Real.pi:ℂ)*Complex.I*(τ:ℂ) = (Real.log q:ℂ)) :
    nomeC (τ:ℂ) = (q:ℂ) := by
  unfold nomeC
  rw [hτ, ← Complex.ofReal_exp, Real.exp_log hq0]

private lemma real_eta (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (τ : ℍ)
    (hτ : 2*(Real.pi:ℂ)*Complex.I*(τ:ℂ) = (Real.log q:ℂ)) (d : ℕ) (hd : d ≠ 0) :
    ModularForm.eta ((d:ℂ)*(τ:ℂ)) =
      ((Real.exp (Real.log q/24))^d * f (q^d) : ℝ) := by
  have hpow : q^d < 1 := pow_lt_one₀ hq0.le hq1 hd
  rw [eta_scale, real_phase q τ hτ, real_nome q hq0 τ hτ]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, f_cast (q^d) (pow_pos hq0 d) hpow,
    Complex.ofReal_pow]

private lemma phase_real_power (q : ℝ) (hq0 : 0 < q) (m : ℕ) :
    Real.exp (Real.log q/24)^m = rp q ((m:ℝ)/24) := by
  unfold rp
  calc
    _ = Real.exp ((m:ℝ) * (Real.log q/24)) := by
      rw [← Real.exp_nat_mul]
    _ = Real.exp (Real.log q * ((m:ℝ)/24)) := by
      congr 1
      ring
    _ = Real.rpow q ((m:ℝ)/24) := by
      exact (Real.rpow_def_of_pos hq0 _).symm

private lemma quotientFinish (a b c d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (h : clearedPolynomial a b c d = 0) :
    let u := a/b
    let v := c/d
    (u*v)^3+(5/(u*v))^3 =
      -((u/v)^4-(v/u)^4)-7*((u/v)^3+(v/u)^3)-7*((u/v)^2-(v/u)^2)+14*(u/v+v/u) := by
  dsimp only
  have he : (a^4*b^4*c^4*d^4) *
      (((a/b)*(c/d))^3+(5/((a/b)*(c/d)))^3 -
        (-(((a/b)/(c/d))^4-((c/d)/(a/b))^4)
         -7*(((a/b)/(c/d))^3+((c/d)/(a/b))^3)
         -7*(((a/b)/(c/d))^2-((c/d)/(a/b))^2)
         +14*((a/b)/(c/d)+(c/d)/(a/b)))) = clearedPolynomial a b c d := by
    unfold clearedPolynomial
    field_simp [ha,hb,hc,hd] <;> ring
  have hm : a^4*b^4*c^4*d^4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
      (pow_ne_zero _ hc)) (pow_ne_zero _ hd)
  rw [h] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)

/-- Entry 17.2.5: `e17205` holds for all parameters. -/
theorem entry_17_2_5 (q : ℝ) : RNotes.PartI.Chapter17.e17205 q := by
  unfold e17205
  rintro ⟨hq0,hq1⟩
  obtain ⟨τ,hτ⟩ := real_tau q hq0 hq1
  let p : ℝ := Real.exp (Real.log q/24)
  let a : ℝ := p*f q
  let b : ℝ := p^5*f (q^5)
  let c : ℝ := p^7*f (q^7)
  let d : ℝ := p^35*f (q^35)
  have hp : 0 < p := Real.exp_pos _
  have hf1 : 0 < f q := f_pos q hq0 hq1
  have hf5 : 0 < f (q^5) := f_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide))
  have hf7 : 0 < f (q^7) := f_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide))
  have hf35 : 0 < f (q^35) := f_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by decide))
  have ha : a ≠ 0 := (mul_pos hp hf1).ne'
  have hb : b ≠ 0 := (mul_pos (pow_pos hp _) hf5).ne'
  have hc : c ≠ 0 := (mul_pos (pow_pos hp _) hf7).ne'
  have hd : d ≠ 0 := (mul_pos (pow_pos hp _) hf35).ne'
  have h1 : ModularForm.eta (τ:ℂ) = (a:ℂ) := by
    simpa [a,p] using real_eta q hq0 hq1 τ hτ 1 (by decide)
  have h5 : ModularForm.eta (5*(τ:ℂ)) = (b:ℂ) := real_eta q hq0 hq1 τ hτ 5 (by decide)
  have h7 : ModularForm.eta (7*(τ:ℂ)) = (c:ℂ) := real_eta q hq0 hq1 τ hτ 7 (by decide)
  have h35 : ModularForm.eta (35*(τ:ℂ)) = (d:ℂ) := real_eta q hq0 hq1 τ hτ 35 (by decide)
  have h := etaIdentity τ
  rw [h1,h5,h7,h35] at h
  have hr : clearedPolynomial a b c d = 0 := by
    unfold clearedPolynomial at h ⊢
    exact_mod_cast h
  have hp4 : p^4 = rp q (1/6) := by
    have h := phase_real_power q hq0 4
    change p^4 = rp q ((4:ℝ)/24) at h
    rw [show (4:ℝ)/24 = 1/6 by norm_num] at h
    exact h
  have hp28 : p^28 = rp q (7/6) := by
    have h := phase_real_power q hq0 28
    change p^28 = rp q ((28:ℝ)/24) at h
    rw [show (28:ℝ)/24 = 7/6 by norm_num] at h
    exact h
  have hu : set1u q = a/b := by
    unfold set1u
    rw [← hp4]
    dsimp only [a,b]
    field_simp [hp.ne',hf5.ne'] <;> ring
  have hv : set1v q 7 = c/d := by
    change f (q^7)/(rp q (7/6)*f (q^35)) = c/d
    rw [← hp28]
    dsimp only [c,d]
    field_simp [hp.ne',hf35.ne'] <;> ring
  change (set1u q*set1v q 7)^3+(5/(set1u q*set1v q 7))^3 =
    -((set1u q/set1v q 7)^4-(set1v q 7/set1u q)^4) -
    7*((set1u q/set1v q 7)^3+(set1v q 7/set1u q)^3) -
    7*((set1u q/set1v q 7)^2-(set1v q 7/set1u q)^2) +
    14*(set1u q/set1v q 7+set1v q 7/set1u q)
  rw [hu,hv]
  exact quotientFinish a b c d ha hb hc hd hr

private lemma quotientFinishComplex (a b c d : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (h : clearedPolynomial a b c d = 0) :
    let u := a/b
    let v := c/d
    (u*v)^3+(5/(u*v))^3 =
      -((u/v)^4-(v/u)^4)-7*((u/v)^3+(v/u)^3)-7*((u/v)^2-(v/u)^2)+14*(u/v+v/u) := by
  dsimp only
  have he : (a^4*b^4*c^4*d^4) *
      (((a/b)*(c/d))^3+(5/((a/b)*(c/d)))^3 -
        (-(((a/b)/(c/d))^4-((c/d)/(a/b))^4)
         -7*(((a/b)/(c/d))^3+((c/d)/(a/b))^3)
         -7*(((a/b)/(c/d))^2-((c/d)/(a/b))^2)
         +14*((a/b)/(c/d)+(c/d)/(a/b)))) = clearedPolynomial a b c d := by
    unfold clearedPolynomial
    field_simp [ha,hb,hc,hd] <;> ring
  have hm : a^4*b^4*c^4*d^4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
      (pow_ne_zero _ hc)) (pow_ne_zero _ hd)
  rw [h] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hm)

/-- The same modular identity on the full upper half-plane, with its
complex eta values and the original phases retained. -/
theorem entry_17_2_5_eta (τ : ℍ) :
    let u := ModularForm.eta (τ : ℂ) / ModularForm.eta (5 * (τ : ℂ))
    let v := ModularForm.eta (7 * (τ : ℂ)) / ModularForm.eta (35 * (τ : ℂ))
    (u*v)^3+(5/(u*v))^3 =
      -((u/v)^4-(v/u)^4)-7*((u/v)^3+(v/u)^3)-7*((u/v)^2-(v/u)^2)+14*(u/v+v/u) := by
  have hτ : (τ : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := τ.im_pos
  have hscale (d : ℝ) (hd : 0 < d) :
      (d : ℂ)*(τ : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((d : ℂ)*(τ : ℂ)).im
    simpa [Complex.mul_im] using mul_pos hd τ.im_pos
  have h1 : ModularForm.eta (τ : ℂ) ≠ 0 :=
    ModularForm.eta_ne_zero hτ
  have h5 : ModularForm.eta (5*(τ : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (hscale 5 (by norm_num))
  have h7 : ModularForm.eta (7*(τ : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (hscale 7 (by norm_num))
  have h35 : ModularForm.eta (35*(τ : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (hscale 35 (by norm_num))
  exact quotientFinishComplex _ _ _ _ h1 h5 h7 h35 (etaIdentity τ)

end RNotes.PartI.Chapter17.Entry_17_2_5


