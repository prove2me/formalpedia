-- Prove2me | solution 1 for APSCounting893.Main.native_positive_coprime_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:34:07.508905+00:00
-- url     : https://prove2.me/submissions/3a72ecff-de49-425c-a36f-9ba67fb5ff67

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.Nat.GCD.Basic
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Cslib.BitString Turing.MultiTapeTM
lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
lemma positive_coprime_iff_bounded_moduli (n m W : ℕ) (hBound : m < 2^W) :
    (0 < m ∧ Nat.Coprime n m) ↔
      0 < m ∧ ∀ d : ℕ,d < 2^W → 2 ≤ d → ¬(n%d=0 ∧ m%d=0) := by
  constructor
  · rintro ⟨hm,hCoprime⟩
    refine ⟨hm,?_⟩
    intro d hd hTwo hMods
    have hDvd : d∣Nat.gcd n m:=Nat.dvd_gcd
      (Nat.dvd_of_mod_eq_zero hMods.1) (Nat.dvd_of_mod_eq_zero hMods.2)
    have hGcd : Nat.gcd n m=1:=hCoprime
    rw [hGcd] at hDvd
    have hOne:=Nat.le_of_dvd (by decide : 0 < 1) hDvd
    omega
  · rintro ⟨hm,hAll⟩
    refine ⟨hm,?_⟩
    change Nat.gcd n m=1
    by_contra hGcd
    have hPos:=Nat.gcd_pos_of_pos_right n hm
    have hLe:=Nat.gcd_le_right n hm
    have hTwo : 2 ≤ Nat.gcd n m:=by omega
    exact hAll (Nat.gcd n m) (hLe.trans_lt hBound) hTwo
      ⟨Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left n m),Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n m)⟩
lemma positive_coprime_iff_fixed_word_moduli (n m W : ℕ) (hBound : m < 2^W) :
    (0 < m ∧ Nat.Coprime n m) ↔
      ∀ w : Word,w.length=W →
        0 < m ∧ (ofBits w ≤ 1 ∨ n%ofBits w≠0 ∨ m%ofBits w≠0) := by
  rw [positive_coprime_iff_bounded_moduli n m W hBound]
  constructor
  · rintro ⟨hm,hAll⟩ w hLength
    refine ⟨hm,?_⟩
    by_cases hSmall : ofBits w ≤ 1
    · exact Or.inl hSmall
    · have hValue : ofBits w < 2^W:=by
        simpa only [ofBits,hLength] using Nat.foldr_bit_lt w
      have hNot:=hAll (ofBits w) hValue (by omega)
      exact Or.inr (not_and_or.mp hNot)
  · intro hAll
    have hZero:=hAll (lowBits W 0) (length_lowBits W 0)
    refine ⟨hZero.1,?_⟩
    intro d hd hTwo hMods
    have hWord:=hAll (lowBits W d) (length_lowBits W d)
    have hValue : ofBits (lowBits W d)=d:=by
      rw [ofBits_eq_lsbValue,lsbValue_lowBits hd]
    rw [hValue] at hWord
    rcases hWord.2 with hSmall|hN|hM
    · omega
    · exact hN hMods.1
    · exact hM hMods.2
end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def positiveCoprimeBitQuery (n m : Word → ℕ) (z : Word) : Word:=
  [true,decide (0 < m (unframe z) ∧
    (ofBits (dropFrame z) ≤ 1 ∨ n (unframe z)%ofBits (dropFrame z)≠0 ∨
      m (unframe z)%ofBits (dropFrame z)≠0))]
lemma native_positive_coprime_bit_query (n m : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hm : ComputableTidilyInPolyTime m encBits encNat) :
    ComputableTidilyInPolyTime (positiveCoprimeBitQuery n m) encBits encBits := by
  have hN:=hn.comp ComputableTidilyInPolyTime.unframe
  have hM:=hm.comp ComputableTidilyInPolyTime.unframe
  have hD:=bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hNotZero (v : Word → ℕ) (hv : ComputableTidilyInPolyTime v encBits encNat) :
      ComputableTidilyInPolyTime (fun x=>decide (v x≠0)) encBits encBool:=by
    have hFunction : (fun x=>decide (v x≠0))=(fun x=> !decide (v x=0)):=by
      funext x
      by_cases hz : v x=0 <;> simp [hz]
    rw [hFunction]
    exact bool_not.comp (decide_eq' hv (const 0))
  have hTest:=decide_and (binary_lt' (const 0) hM)
    (decide_or (binary_le' hD (const 1))
      (decide_or (hNotZero _ (binary_mod' hN hD)) (hNotZero _ (binary_mod' hM hD))))
  exact bitsCons (const true) (bitsCons hTest (const (encMid:=encBits) []))
lemma native_positive_coprime_in_ch_proof (n m : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hm : ComputableTidilyInPolyTime m encBits encNat) :
    AtCHLevel 3 (fun x=>0 < m x ∧ Nat.Coprime (n x) (m x)) := by
  obtain ⟨c,d,hSize⟩:=hm.polyBounded_length.exists_le
  have hBits : ∀ x,(m x).bits.length ≤ polyBound c d x.length:=by
    simpa only [encNat_apply,encBits_apply,polyBound] using hSize
  have hBound (x : Word) : m x < 2^polyBound (c+1) d x.length:=by
    have hClock : polyBound c d x.length ≤ polyBound (c+1) d x.length:=
      Nat.mul_le_mul_right _ (Nat.le_succ c)
    have hh : Nat.size (m x) ≤ polyBound (c+1) d x.length:=by
      simpa only [Nat.size_eq_bits_len] using (hBits x).trans hClock
    exact (Nat.lt_size_self (m x)).trans_le (Nat.pow_le_pow_right (by decide) hh)
  have hFalse : AtCHLevel 0 (fun _ : Word=>False):=by
    simpa only [Bool.false_eq_true] using constant_atCHLevel 0 false
  have hAll:=hFalse.native_tagged_forall (positiveCoprimeBitQuery n m)
    (native_positive_coprime_bit_query n m hn hm).computableInPolyTime (c+1) d (by omega)
  have hLanguage : (fun x=>∀ w : Word,w.length=polyBound (c+1) d x.length →
      taggedOracle (fun _=>False) (positiveCoprimeBitQuery n m (pairWord x w)))=
      (fun x=>0 < m x ∧ Nat.Coprime (n x) (m x)):=by
    funext x
    apply propext
    have hPair (w : Word) : pairWord x w=Turing.MultiTapeTM.frame x++w:=rfl
    simpa only [positiveCoprimeBitQuery,hPair,unframe_frame_append,dropFrame_frame_append,
      taggedOracle,decide_eq_true_eq] using
      (positive_coprime_iff_fixed_word_moduli (n x) (m x) (polyBound (c+1) d x.length) (hBound x)).symm
  rw [hLanguage] at hAll
  exact hAll
end APSCounting893.Main
end Component_7

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (n m : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hm : ComputableTidilyInPolyTime m encBits encNat) :
    AtCHLevel 3 (fun x=>0 < m x ∧ Nat.Coprime (n x) (m x)) := by
  exact native_positive_coprime_in_ch_proof n m hn hm
