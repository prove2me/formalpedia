-- Prove2me | Definitions.hex_5b.hex_3e.Def_DSubmissionAdaptiveNativeLinearCoverPlanRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverPlanRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:42:02.376231+00:00
-- url     : https://prove2.me/theorems/5b3e9a70-7a64-5cf5-93ed-861c9f2576a3
-- title:
--   D module Submission.AdaptiveNative.LinearCoverPlanRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7e.hex_cc.Def_DSubmissionAdaptiveNativeLinearCoverFamilyRAM
import Definitions.hex_84.hex_17.Def_DSubmissionAdaptiveNativeLinearCoverCompactRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Compile the deterministic linear-colour family from the sizes -/

namespace AdaptiveDFT.LinearCoverPlanRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLinearCondition (Difference rounds roundBudget)
open LinearCoverFamilyRAM (Sizes Colours history)
open LinearCoverScoreRAM (pendingTape)
noncomputable section

def ordering (s b : ℕ) :
    (n : ℕ) → Fin (rounds (Finset.univ : Finset (Difference s b)) n).card ≃
      rounds (Finset.univ : Finset (Difference s b)) n
  | 0 => LinearCoverInitialRAM.order s b
  | n+1 => LinearCoverCompactRAM.nextOrder (ordering s b n)

/-- Generate the initial difference bank, then compact and record one
colouring at each step of the integer round budget. -/
def compile : Prog false Sizes Colours :=
  (Code.fork (.atom .id) LinearCoverInitialRAM.enumerate).comp
    (LinearCoverFamilyRAM.iterate LinearCoverCompactRAM.advance)

def initialWork (s b : ℕ) :=
  (((2^b-1)^s+1)*((s+1)*(20*(s+1)+70*(b+1)^2+60)+8)+20*(s+b+2)+37)

def work (s b : ℕ) :=
  let R := roundBudget b s
  let N := (2^b-1)^s
  initialWork s b + R * (LinearCoverCompactRAM.roundWork s b N+60*(R+2)+37)+20*(s+1)+64

def peak (s b : ℕ) :=
  max (s+b+2^b+(2^b-1)^s+6)
    (LinearCoverChoiceRAM.fillCap s b ((2^b-1)^s)+roundBudget b s+s+4)

/-- A common bound for the initial tape lengths and round counters. -/
def sizeEnvelope (s b : ℕ) := s+b+(2^b-1)^s+roundBudget b s+2^s+2^b+10

/-- All cover setup for a given number of differing coordinates is
polynomial in the full label count. -/
theorem sizeEnvelope_le (s b L : ℕ) (hs : s ≤ L) (hb : 0 < b) (hL : 0 < L) :
    sizeEnvelope s b ≤ 16 * ((2^b)^L)^2 := by
  let W := (2^b)^L
  have hq : 1 < 2^b := Nat.one_lt_two_pow hb.ne'
  have hW : 0 < W := Nat.pow_pos (Nat.two_pow_pos _)
  have hS : 2^s ≤ W := (Nat.pow_le_pow_left hq s).trans (Nat.pow_le_pow_right (by omega) hs)
  have hB : 2^b ≤ W := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.two_pow_pos b) (show 1≤L from hL)
  have hn : (2^b-1)^s ≤ W :=
    (Nat.pow_le_pow_left (Nat.sub_le ..) s).trans (Nat.pow_le_pow_right (by omega) hs)
  have hBits : s*b+1 ≤ W := by
    apply (Nat.lt_two_pow_self (n := s*b)).trans_le
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos b) hs
  have hRound : roundBudget b s ≤ W^2 := by
    simpa only [roundBudget,pow_two] using Nat.mul_le_mul hS hBits
  have hst := (Nat.lt_two_pow_self (n := s)).le.trans hS
  have hbt := (Nat.lt_two_pow_self (n := b)).le.trans hB
  have hSq : W ≤ W^2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hW (show 1≤(2:ℕ) by decide))
  have hp : 1 ≤ W^2 := Nat.succ_le_of_lt (Nat.pow_pos hW)
  change s+b+(2^b-1)^s+roundBudget b s+2^s+2^b+10 ≤ 16*W^2
  omega

/-- The measured setup expression is polynomial in the short template
sizes, independent of the physical transform volume. -/
theorem polynomial_budget (s b : ℕ) :
    work s b ≤ 5000 * (sizeEnvelope s b)^6 ∧ peak s b ≤ 20 * (sizeEnvelope s b)^2 := by
  let d := sizeEnvelope s b
  let N := (2^b-1)^s
  let R := roundBudget b s
  have part (x y : ℕ) (e : d=x+y+10) : x+6 ≤ d := by
    rw [e, Nat.add_assoc]
    exact Nat.add_le_add_left (by omega) x
  have hs6 := part s (b+N+R+2^s+2^b) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
  have hb6 := part b (s+N+R+2^s+2^b) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
  have hn6 := part N (s+b+R+2^s+2^b) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
  have hr6 := part R (s+b+N+2^s+2^b) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
  have ht6 := part (2^s) (s+b+N+R+2^b) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
  have hsb6 := part (s+b) (N+R+2^s+2^b) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
  have hsix : 6 ≤ d := (Nat.le_add_left ..).trans hs6
  have de (i j : ℕ) (h : i ≤ j) : d^i ≤ d^j := Nat.pow_le_pow_right (by omega) h
  have hS : s+1 ≤ d := (Nat.add_le_add_left (by decide) s).trans hs6
  have hB : b+1 ≤ d := (Nat.add_le_add_left (by decide) b).trans hb6
  have hN : N+1 ≤ d := (Nat.add_le_add_left (by decide) N).trans hn6
  have hR : R+2 ≤ d := (Nat.add_le_add_left (by decide) R).trans hr6
  have hT : 2^s ≤ d := (Nat.le_add_right ..).trans ht6
  have hsb : s*b+1 ≤ d^2 := by
    have hb := Nat.mul_le_mul hS hB
    rw [← pow_two] at hb
    nlinarith
  have hi : initialWork s b ≤ d*(d*(20*d+70*d^2+60)+8)+20*d+37 := by
    change (N+1)*((s+1)*(20*(s+1)+70*(b+1)^2+60)+8)+20*(s+b+2)+37 ≤ _
    have hSB : s+b+2 ≤ d := (Nat.add_le_add_left (by decide) (s+b)).trans hsb6
    gcongr
  have hr : LinearCoverCompactRAM.roundWork s b N ≤
        d^2*(400*d*d*d+300*d+220*d+280)+30*d*d+d*(150*d*d+35)+100*d^2+40 := by
    unfold LinearCoverCompactRAM.roundWork LinearCoverChoiceRAM.passWork
    gcongr
  have h45 : d^4 ≤ d^5 := de 4 5 (by decide)
  have h35 : d^3 ≤ d^5 := de 3 5 (by decide)
  have h25 : d^2 ≤ d^5 := de 2 5 (by decide)
  have h15 : d ≤ d^5 := by simpa only [pow_one] using de 1 5 (by decide)
  have h05 : 1 ≤ d^5 := by simpa only [pow_zero] using de 0 5 (by decide)
  have hInit : initialWork s b ≤ 250 * d^5 := hi.trans (by nlinarith only [h45,h35,h25,h15,h05])
  have hRound : LinearCoverCompactRAM.roundWork s b N ≤ 1600 * d^5 :=
    hr.trans (by nlinarith only [h35,h25,h15,h05])
  have hTimes : R*(LinearCoverCompactRAM.roundWork s b N+60*(R+2)+37) ≤
      d*(1600*d^5+60*d+37) := by gcongr; omega
  have h26 : d^2 ≤ d^6 := de 2 6 (by decide)
  have h16 : d ≤ d^6 := by simpa only [pow_one] using de 1 6 (by decide)
  have h06 : 1 ≤ d^6 := by simpa only [pow_zero] using de 0 6 (by decide)
  have h56 : d^5 ≤ d^6 := de 5 6 (by decide)
  constructor
  · change initialWork s b + R*(LinearCoverCompactRAM.roundWork s b N+60*(R+2)+37)+20*(s+1)+64 ≤ 5000*d^6
    nlinarith only [hTimes,hInit,hS,h26,h16,h06,h56]
  · change max (s+b+2^b+N+6) (LinearCoverChoiceRAM.fillCap s b N+R+s+4) ≤ 20*d^2
    rw [max_le_iff]
    have hBasic : s+b+2^b+N+6 ≤ d :=
      part (s+b+2^b+N) (R+2^s) (by dsimp [d,sizeEnvelope,N,R]; ac_rfl)
    have h12 : d ≤ d^2 := by simpa only [pow_one] using de 1 2 (by decide)
    have h02 : 1 ≤ d^2 := by simpa only [pow_zero] using de 0 2 (by decide)
    have hsm : (N+1)*2^s ≤ d^2 := by simpa only [pow_two] using Nat.mul_le_mul hN hT
    constructor
    · omega
    · change s*b+(s+b+N+(N+1)*2^s+6)+s+b+20+R+s+4 ≤ 20*d^2
      omega

/-- The complete numeric colour planner returns the encoded abstract
family with an explicit bill. All its inputs are integer sizes. -/
theorem compile_ok (s b : ℕ) (hb : 0<b) :
    (run compile (s,b)).OK
      (history (Finset.univ : Finset (Difference s b)) (roundBudget b s))
      (work s b) (peak s b) := by
  let U : Finset (Difference s b) := Finset.univ
  let N := (2^b-1)^s
  let R := roundBudget b s
  let C := LinearCoverCompactRAM.roundWork s b N
  let P := peak s b
  have hP : LinearCoverChoiceRAM.fillCap s b N+R+s+4 ≤ P := le_max_right ..
  have hs : s+2 ≤ P := by omega
  have hr : R+2 ≤ P := by omega
  have hStep (i : ℕ) (_hi : i<R) :
      (run LinearCoverCompactRAM.advance ((s,b),pendingTape (ordering s b i))).OK
        (LinearCoverScoreRAM.tupleCoefficients (AdaptiveLinearCondition.filled (rounds U i)),
          pendingTape (ordering s b (i+1))) C P := by
    have hn : (rounds U i).card ≤ N :=
      (rounds U i).card_le_univ.trans_eq (AdaptiveLinearCondition.difference_count s b)
    have hq : LinearCoverChoiceRAM.fillCap s b (rounds U i).card ≤ P :=
      (LinearCoverCompactRAM.fillCap_mono s b hn).trans (by omega)
    exact (LinearCoverCompactRAM.advance_ok (rounds U i) (ordering s b i)).mono
      (LinearCoverCompactRAM.roundWork_mono s b hn) hq
  have hInitCap : s+b+2^b+N+6 ≤ P := le_max_left ..
  have hi := (LinearCoverInitialRAM.enumerate_ok s b hb).mono le_rfl hInitCap
  have hID : (run (.atom .id : Prog false Sizes Sizes) (s,b)).OK (s,b) 1 P :=
    Bill.one_ok _ _
  have hInit : (run (.fork (.atom .id) LinearCoverInitialRAM.enumerate : Prog false Sizes
      LinearCoverFamilyRAM.FamilyInput) (s,b)).OK ((s,b),pendingTape (ordering s b 0))
      (1+(initialWork s b+1)) P :=
    hID.pass (hi.pass (Bill.one_ok _ _))
  have hLoop := LinearCoverFamilyRAM.iterate_ok U (ordering s b) _ C P hs hr hStep
  exact ((hInit.pass hLoop).pay (t := 1) (Nat.zero_le P)).mono (by
    change 1+(initialWork s b+1) + (R*(C+60*(R+2)+37)+20*(s+1)+60)+1 ≤
      initialWork s b + R*(C+60*(R+2)+37)+20*(s+1)+64
    omega) le_rfl

end
end AdaptiveDFT.LinearCoverPlanRAM


