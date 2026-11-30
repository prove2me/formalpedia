-- Prove2me | solution 1 for APSCounting893.Main.uniform_selected_crt_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:47:02.123447+00:00
-- url     : https://prove2.me/submissions/a57c521b-de30-424b-a1ee-fec9910d6c3d

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_fc.hex_f9.Def_APSCounting893_Main_CRTIntegerPacking
import Definitions.hex_cd.hex_10.Def_APSCounting893_Main_CRTPrimeProducts
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_08.hex_80.Def_APSCounting893_Main_ExtendedCRTPrimeProducts
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
import Theorems.hex_33.hex_ab.Thm_APSCounting893_Main_bounded_least_witness_graph_in_ch
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_6f.hex_8d.Thm_APSCounting893_Main_implicit_long_integer_sums_in_ch
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_7a.hex_f5.Thm_APSCounting893_Main_scaled_prime_rational_bit_polynomial_time
import Theorems.hex_77.hex_97.Thm_APSCounting893_Main_selected_basis_crt_dyadic_comparison
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_0b.hex_9f.Thm_APSCounting893_Main_uniform_dyadic_margin_comparison
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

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
end Component_0

section Component_1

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
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def crtCertRoot (q : Word) : Word := Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe q)
def crtCertData (q : Word) : Word := (crtCertRoot q).tail
def crtCertValue (q : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe q))
def crtCertWidth (u v : ℕ) (q : Word) : ℕ := polyBound u v (crtCertRoot q).length
def crtCertA (u v : ℕ) (q : Word) : ℕ := crtPackA (crtCertWidth u v q) (crtCertValue q)
def crtCertU (u v : ℕ) (q : Word) : ℕ := crtPackC (crtCertWidth u v q) (crtCertValue q)
def crtCertInv (u v : ℕ) (q : Word) : ℕ := crtPackH (crtCertWidth u v q) (crtCertValue q)

def crtCertGuard (u v : ℕ) (P : Word → ℕ) (check : Word × (ℕ × (ℕ × ℕ)) → Bool) (q : Word) : Bool :=
  let x := crtCertData q
  let p := P x
  decide (crtCertA u v q < p) &&
    (decide (crtCertU u v q < p) &&
      (decide (crtCertInv u v q < p) && check (x,(crtCertA u v q,(crtCertU u v q,crtCertInv u v q)))))

def crtCertQuery (u v : ℕ) (P : Word → ℕ) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) (q : Word) : Word :=
  if (crtCertRoot q).headD false then
    [false,false]++Turing.MultiTapeTM.frame (crtCertData q)++(crtCertValue q).bits
  else if crtCertGuard u v P check q then
    let sel := ofBits (Turing.MultiTapeTM.dropFrame q)
    if sel=0 then queryA (crtCertData q,crtCertA u v q)
    else if sel=1 then queryU (crtCertData q,crtCertU u v q)
    else if sel=2 then queryActive (crtCertData q) else [true,true]
  else [true,false]

def crtCertLanguage (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) : Language := fun root =>
  ∀ sel : Word,sel.length=2 →
    taggedOracle (NaturalGraphLanguage H)
      (crtCertQuery u v P check queryA queryU queryActive (pairWord root sel))

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crtCertQuery_carry (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (x : Word) (n : ℕ) (sel : Word) :
    taggedOracle (NaturalGraphLanguage H) (crtCertQuery u v P check queryA queryU queryActive
      (pairWord (Turing.MultiTapeTM.frame (true::x)++n.bits) sel)) ↔ H x=n := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtCertQuery,crtCertRoot,crtCertData,crtCertValue,unframe_pairWord,dropFrame_pairWord,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,List.tail_cons,ite_true,
    List.append_assoc,List.cons_append,List.nil_append,taggedOracle,NaturalGraphLanguage,hbits]

lemma crt_tagged_select (A : Language) (g : Bool) (s : ℕ) (qA qU qP : Word) :
    taggedOracle A (if g then if s=0 then qA else if s=1 then qU else if s=2 then qP
      else [true,true] else [true,false]) ↔
      g=true ∧ (if s=0 then taggedOracle A qA else if s=1 then taggedOracle A qU
        else if s=2 then taggedOracle A qP else True) := by
  cases g <;> by_cases h0 : s=0 <;> by_cases h1 : s=1 <;> by_cases h2 : s=2 <;>
    simp [h0,h1,h2,taggedOracle]

lemma crtCertQuery_compute_word (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (x : Word) (n : ℕ) (sel : Word) :
    let W := polyBound u v (false::x).length
    let a := crtPackA W n
    let c := crtPackC W n
    let h := crtPackH W n
    crtCertQuery u v P check queryA queryU queryActive
      (pairWord (Turing.MultiTapeTM.frame (false::x)++n.bits) sel)=
      if decide (a < P x) && (decide (c < P x) && (decide (h < P x) && check (x,(a,(c,h)))))
      then if ofBits sel=0 then queryA (x,a)
        else if ofBits sel=1 then queryU (x,c) else if ofBits sel=2 then queryActive x else [true,true]
      else [true,false] := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [crtCertQuery,crtCertGuard,crtCertA,crtCertU,crtCertInv,crtCertWidth,crtCertRoot,
    crtCertData,crtCertValue,unframe_pairWord,dropFrame_pairWord,unframe_frame_append,
    dropFrame_frame_append,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,hbits]

lemma crtCertQuery_compute (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (x : Word) (n : ℕ) (sel : Word) :
    let W := polyBound u v (false::x).length
    let a := crtPackA W n
    let c := crtPackC W n
    let h := crtPackH W n
    taggedOracle (NaturalGraphLanguage H) (crtCertQuery u v P check queryA queryU queryActive
      (pairWord (Turing.MultiTapeTM.frame (false::x)++n.bits) sel)) ↔
      (a < P x ∧ c < P x ∧ h < P x ∧ check (x,(a,(c,h)))=true) ∧
      (if ofBits sel=0 then taggedOracle (NaturalGraphLanguage H) (queryA (x,a))
       else if ofBits sel=1 then taggedOracle (NaturalGraphLanguage H) (queryU (x,c))
       else if ofBits sel=2 then taggedOracle (NaturalGraphLanguage H) (queryActive x) else True) := by
  dsimp only
  rw [crtCertQuery_compute_word,crt_tagged_select]
  simp only [Bool.and_eq_true,decide_eq_true_eq]

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_forall_two_bits (P : Word → Prop) :
    (∀ w : Word,w.length=2 → P w) ↔
      P [false,false] ∧ P [true,false] ∧ P [false,true] ∧ P [true,true] := by
  constructor
  · intro h
    exact ⟨h _ rfl,h _ rfl,h _ rfl,h _ rfl⟩
  · rintro ⟨h00,h10,h01,h11⟩ w hw
    rcases w with _|⟨a,w⟩
    · simp at hw
    rcases w with _|⟨b,w⟩
    · simp at hw
    rcases w with _|⟨c,w⟩
    · cases a <;> cases b <;> assumption
    · simp at hw

lemma crtCertLanguage_carry (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) (x : Word) (n : ℕ) :
    crtCertLanguage H u v P check queryA queryU queryActive
      (Turing.MultiTapeTM.frame (true::x)++n.bits) ↔ H x=n := by
  unfold crtCertLanguage
  constructor
  · intro hall
    exact (crtCertQuery_carry H u v P check queryA queryU queryActive x n [false,false]).mp
      (hall _ rfl)
  · intro he sel _
    exact (crtCertQuery_carry H u v P check queryA queryU queryActive x n sel).mpr he

lemma crtCertLanguage_compute (H : Word → ℕ) (u v : ℕ) (P : Word → ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word) (x : Word) (n : ℕ) :
    let W := polyBound u v (false::x).length
    let a := crtPackA W n
    let c := crtPackC W n
    let h := crtPackH W n
    crtCertLanguage H u v P check queryA queryU queryActive
      (Turing.MultiTapeTM.frame (false::x)++n.bits) ↔
      (a < P x ∧ c < P x ∧ h < P x ∧ check (x,(a,(c,h)))=true) ∧
        taggedOracle (NaturalGraphLanguage H) (queryA (x,a)) ∧
        taggedOracle (NaturalGraphLanguage H) (queryU (x,c)) ∧
        taggedOracle (NaturalGraphLanguage H) (queryActive x) := by
  dsimp only
  unfold crtCertLanguage
  rw [crt_forall_two_bits]
  simp only [crtCertQuery_compute]
  norm_num [ofBits]
  tauto

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w<t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w<t}=
      lowBits s '' {n : ℕ | n<t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n<t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n<t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w<2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t≤ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w<t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t≤ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t≤2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w<t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w<2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def naturalLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let witnessWord := Turing.MultiTapeTM.dropFrame z
  if ofBits (Turing.MultiTapeTM.dropFrame whole)<ofBits witnessWord then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++witnessWord
  else [true,false]

lemma native_naturalLessQuery : ComputableTidilyInPolyTime naturalLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have ht := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hv := bitsToNat.comp hw
  have hcmp := binary_lt' ht hv
  have hdomain := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hyes := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hdomain) hw)
  have hh := ite_decide hcmp hyes (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalLessQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w)) ↔
      ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w ∧
        F (Turing.MultiTapeTM.unframe z)=ofBits w := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalLessQuery,unframe_frame_append,dropFrame_frame_append]
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w
  · simp [h,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp [h,taggedOracle]

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

def smallSumQuery (a b c d : ℕ) (z : Word) : Word :=
  let countInput := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe countInput
  let w := Turing.MultiTapeTM.dropFrame z
  let r := polyBound a b x.length
  let s := polyBound c d x.length
  if r+s≤w.length ∧ (w.drop (r+s)).all (!·)=true then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.frame x++w.take r)++
      (w.drop r).take s
  else [true,false]

lemma native_smallSumQuery (a b c d : ℕ) : ComputableTidilyInPolyTime
    (smallSumQuery a b c d) encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have hn := length_bits.comp hx
  have hr := (native_polyBound_unary a b).comp hn
  have hs := (native_polyBound_unary c d).comp hn
  have htotal := unary_add.comp (hr.prod hs)
  have hlength := length_bits.comp hw
  have hlengthok := unary_le' htotal hlength
  have hpad := bitsDropWithInput hw htotal
  have hbitsok := allWithEncoding (encA:=encBool) (encL:=encBits)
    (bool_not.comp (snd encBits encBool)) (id' (encIn:=encBits)) hpad
  have hguard := decide_and hlengthok (decide_eq' hbitsok (const true))
  have hindex := bitsTakeWithInput hw hr
  have hvalue := bitsTakeWithInput (bitsDropWithInput hw hr) hs
  have hterm := bitsAppend ((bitsFrame encBits).comp hx) hindex
  have hquery := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hterm) hvalue)
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_crtPackA {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackA (W x) (v x)) encA encNat :=
  (binary_mod' hv (binary_two_pow.comp hW)).of_enc_eq
    (fun x => by unfold crtPackA;rfl)

lemma native_crtPackC {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackC (W x) (v x)) encA encNat := by
  have hU := binary_two_pow.comp hW
  exact (binary_mod' (binary_div' hv hU) hU).of_enc_eq
    (fun x => by unfold crtPackC;rfl)

lemma native_crtPackH {α : Type} {encA : α ↪ Word} {W v : α → ℕ}
    (hW : ComputableTidilyInPolyTime W encA encUnary)
    (hv : ComputableTidilyInPolyTime v encA encNat) :
    ComputableTidilyInPolyTime (fun x => crtPackH (W x) (v x)) encA encNat := by
  have hU := binary_two_pow.comp hW
  exact (binary_div' hv (binary_mul' hU hU)).of_enc_eq
    (fun x => by unfold crtPackH;rfl)

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] crtCertRoot crtCertData crtCertValue crtCertWidth crtCertA crtCertU crtCertInv

lemma native_crtCertRoot : ComputableTidilyInPolyTime crtCertRoot encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe).of_enc_eq
    (fun q => by unfold crtCertRoot;rfl)

lemma native_crtCertData : ComputableTidilyInPolyTime crtCertData encBits encBits :=
  (bitsTail.comp native_crtCertRoot).of_enc_eq (fun q => by unfold crtCertData;rfl)

lemma native_crtCertValue : ComputableTidilyInPolyTime crtCertValue encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    ComputableTidilyInPolyTime.unframe)).of_enc_eq (fun q => by unfold crtCertValue;rfl)

lemma native_crtCertWidth (u v : ℕ) :
    ComputableTidilyInPolyTime (crtCertWidth u v) encBits encUnary :=
  ((native_polyBound_unary u v).comp (length_bits.comp native_crtCertRoot)).of_enc_eq
    (fun q => by unfold crtCertWidth;rfl)

lemma native_crtCertA (u v : ℕ) : ComputableTidilyInPolyTime (crtCertA u v) encBits encNat :=
  (native_crtPackA (native_crtCertWidth u v) native_crtCertValue).of_enc_eq
    (fun q => by unfold crtCertA;rfl)

lemma native_crtCertU (u v : ℕ) : ComputableTidilyInPolyTime (crtCertU u v) encBits encNat :=
  (native_crtPackC (native_crtCertWidth u v) native_crtCertValue).of_enc_eq
    (fun q => by unfold crtCertU;rfl)

lemma native_crtCertInv (u v : ℕ) : ComputableTidilyInPolyTime (crtCertInv u v) encBits encNat :=
  (native_crtPackH (native_crtCertWidth u v) native_crtCertValue).of_enc_eq
    (fun q => by unfold crtCertInv;rfl)

lemma native_crtCertGuard (u v : ℕ) (P : Word → ℕ)
    (hP : ComputableTidilyInPolyTime P encBits encNat) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool) :
    ComputableTidilyInPolyTime (crtCertGuard u v P check) encBits encBool := by
  have hp := hP.comp native_crtCertData
  have ha := native_crtCertA u v
  have hu := native_crtCertU u v
  have hh := native_crtCertInv u v
  have hc := hcheck.comp (native_crtCertData.prod (ha.prod (hu.prod hh)))
  exact (bool_and' (binary_lt' ha hp)
    (bool_and' (binary_lt' hu hp) (bool_and' (binary_lt' hh hp) hc))).of_enc_eq
      (fun q => by unfold crtCertGuard;rfl)

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] crtCertRoot crtCertData crtCertValue crtCertGuard crtCertQuery
  crtCertA crtCertU crtCertInv crtCertWidth

lemma native_crtCertQuery (u v : ℕ) (P : Word → ℕ)
    (hP : ComputableTidilyInPolyTime P encBits encNat) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hActive : ComputableTidilyInPolyTime queryActive encBits encBits) :
    ComputableTidilyInPolyTime (crtCertQuery u v P check queryA queryU queryActive) encBits encBits := by
  have hx := native_crtCertData
  have ha := native_crtCertA u v
  have hu := native_crtCertU u v
  have hsel := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hbody := ite_decide (decide_eq' hsel (const 0)) (hA.comp (hx.prod ha))
    (ite_decide (decide_eq' hsel (const 1)) (hU.comp (hx.prod hu))
      (ite_decide (decide_eq' hsel (const 2)) (hActive.comp hx) (const [true,true])))
  have hcarry := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp native_crtCertValue))
  have hmode := (headD (encA:=encBool) (encL:=encBits) false).comp native_crtCertRoot
  exact (hmode.cond hcarry ((native_crtCertGuard u v P hP check hcheck).cond hbody
    (const [true,false]))).of_enc_eq (fun q => by unfold crtCertQuery;rfl)

lemma AtCHLevel.crt_certificate_language {H : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (u v : ℕ) (P : Word → ℕ)
    (hP : ComputableTidilyInPolyTime P encBits encNat) (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hActive : ComputableTidilyInPolyTime queryActive encBits encBits) :
    AtCHLevel (j+3) (crtCertLanguage H u v P check queryA queryU queryActive) := by
  have hh := hG.native_tagged_forall (crtCertQuery u v P check queryA queryU queryActive)
    (native_crtCertQuery u v P hP check hcheck queryA queryU queryActive hA hU hActive).computableInPolyTime
    2 0 (by decide)
  unfold crtCertLanguage
  simpa only [polyBound,pow_zero,mul_one] using hh

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPack_decode (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) :
    crtPackA W (crtPack W a c h)=a ∧
      crtPackC W (crtPack W a c h)=c ∧ crtPackH W (crtPack W a c h)=h := by
  have hu : 0 < 2^W := by positivity
  have hd : crtPack W a c h/2^W=c+2^W*h := by
    unfold crtPack
    rw [Nat.add_mul_div_left a (c+2^W*h) hu,Nat.div_eq_of_lt ha,zero_add]
  refine ⟨?_,?_,?_⟩
  · rw [crtPackA,crtPack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · rw [crtPackC,hd]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  · rw [crtPackH,←Nat.div_div_eq_div_mul,hd,
      Nat.add_mul_div_left c h hu,Nat.div_eq_of_lt hc,zero_add]

lemma crtPack_reconstruct (W v : ℕ) :
    crtPack W (crtPackA W v) (crtPackC W v) (crtPackH W v)=v := by
  unfold crtPack crtPackA crtPackC crtPackH
  rw [←Nat.div_div_eq_div_mul,Nat.mod_add_div,Nat.mod_add_div]

lemma crtPack_fields_injective (W v w : ℕ)
    (ha : crtPackA W v=crtPackA W w) (hc : crtPackC W v=crtPackC W w)
    (hh : crtPackH W v=crtPackH W w) : v=w := by
  rw [←crtPack_reconstruct W v,←crtPack_reconstruct W w,ha,hc,hh]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma crtPack_lt (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) (hh : h < 2^W) :
    crtPack W a c h < 2^(3*W) := by
  let U := 2^W
  have hU : 0 < U := by dsimp [U];positivity
  have hm1 : U*(h+1) ≤ U*U := Nat.mul_le_mul_left U (Nat.succ_le_of_lt hh)
  have hi : c+U*h < U^2 := by dsimp only [U] at *;nlinarith
  have hm2 : U*((c+U*h)+1) ≤ U*U^2 :=
    Nat.mul_le_mul_left U (Nat.succ_le_of_lt hi)
  have ho : a+U*(c+U*h) < U^3 := by dsimp only [U] at *;nlinarith
  have he : U^3=2^(3*W) := by
    dsimp only [U]
    rw [←pow_mul,Nat.mul_comm W 3]
  exact ho.trans_eq he

lemma crtPack_bits_bound (W a c h : ℕ) (ha : a < 2^W) (hc : c < 2^W) (hh : h < 2^W) :
    (crtPack W a c h).bits.length ≤ 3*W := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr (crtPack_lt W a c h ha hc hh)

lemma crtPack_pos_of_inverse (W a c h p : ℕ) (hi : (c*h)%p=1) :
    0 < crtPack W a c h := by
  have hh : 0 < h := by
    by_contra hn
    have he : h=0 := by omega
    rw [he,Nat.mul_zero,Nat.zero_mod] at hi
    omega
  unfold crtPack
  positivity

end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_boundedLeast_lt (A : Language) (a b : ℕ) (x : Word) :
    boundedLeastValue A a b x < 2^polyBound a b x.length := by
  classical
  unfold boundedLeastValue
  split_ifs with h
  · exact (Nat.find_spec h).1
  · positivity

lemma crt_boundedLeast_unique (A : Language) (a b : ℕ) (x : Word) (v : ℕ)
    (hv : v < 2^polyBound a b x.length)
    (hA : A (Turing.MultiTapeTM.frame x++v.bits))
    (huniq : ∀ n : ℕ,A (Turing.MultiTapeTM.frame x++n.bits) → n=v) :
    boundedLeastValue A a b x=v := by
  classical
  have hex : ∃ n : ℕ,n < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++n.bits) := ⟨v,hv,hA⟩
  unfold boundedLeastValue
  rw [dif_pos hex]
  exact huniq _ (Nat.find_spec hex).2

lemma crt_boundedLeast_empty (A : Language) (a b : ℕ) (x : Word)
    (hA : ∀ n : ℕ,¬A (Turing.MultiTapeTM.frame x++n.bits)) :
    boundedLeastValue A a b x=0 := by
  classical
  have hn : ¬∃ n : ℕ,n < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++n.bits) := by
    rintro ⟨n,_,hn⟩
    exact hA n hn
  unfold boundedLeastValue
  rw [dif_neg hn]

lemma crt_selection_search_bound (e f u v n : ℕ) :
    polyBound e f n ≤ polyBound (e+3*u) (max f v) n ∧
    3*polyBound u v n ≤ polyBound (e+3*u) (max f v) n := by
  constructor
  · exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_left f v))
  · simp only [polyBound]
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (le_max_right f v))

end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma crt_certificate_selection_on_promises (H A U P : Word → ℕ) (Active Valid : Word → Prop)
    (u v e f j : ℕ)
    (check : Word × (ℕ × (ℕ × ℕ)) → Bool)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hP : ComputableTidilyInPolyTime P encBits encNat)
    (hcheck : ComputableTidilyInPolyTime check (encPair encBits (encPair encNat (encPair encNat encNat))) encBool)
    (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hQU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hQP : ComputableTidilyInPolyTime queryActive encBits encBits)
    (hG : AtCHLevel j (NaturalGraphLanguage H))
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hWidth : ∀ x,P x < 2^polyBound u v (false::x).length)
    (hA : ∀ x a,taggedOracle (NaturalGraphLanguage H) (queryA (x,a)) ↔ A x=a)
    (hU : ∀ x c,taggedOracle (NaturalGraphLanguage H) (queryU (x,c)) ↔ U x=c)
    (hActive : ∀ x,taggedOracle (NaturalGraphLanguage H) (queryActive x) ↔ Active x)
    (hex : ∀ x,Valid x → Active x → A x < P x ∧ U x < P x ∧
      ∃ h,h < P x ∧ check (x,(A x,(U x,h)))=true)
    (hunique : ∀ x,Valid x → Active x → ∀ h₁ h₂,h₁ < P x → h₂ < P x →
      check (x,(A x,(U x,h₁)))=true → check (x,(A x,(U x,h₂)))=true → h₁=h₂) :
    ∃ K : Word → ℕ,
      AtCHLevel (j+11) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound (e+3*u) (max f v) x.length) ∧
      (∀ x,K (true::x)=H x) ∧
      (∀ x,Valid x → Active x → ∃ h,h < P x ∧ check (x,(A x,(U x,h)))=true ∧
        K (false::x)=crtPack (polyBound u v (false::x).length) (A x) (U x) h) ∧
      (∀ x,¬Active x → K (false::x)=0) := by
  let Lang := crtCertLanguage H u v P check queryA queryU queryActive
  let a := e+3*u
  let b := max f v
  let K := boundedLeastValue Lang a b
  have hLang : AtCHLevel (j+3) Lang :=
    hG.crt_certificate_language u v P hP check hcheck queryA queryU queryActive hQA hQU hQP
  refine ⟨K,?_,?_,?_,?_,?_⟩
  · simpa only [Nat.add_assoc] using bounded_least_witness_graph_in_ch Lang (j+3) a b hLang
  · intro x
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (crt_boundedLeast_lt Lang a b x)
  · intro x
    apply crt_boundedLeast_unique Lang a b (true::x) (H x)
    · apply Nat.size_le.mp
      rw [←Nat.size_eq_bits_len]
      apply (hH x).trans
      apply (Nat.mul_le_mul_left e (Nat.pow_le_pow_left (by simp : x.length+1 ≤ (true::x).length+1) f)).trans
      exact (crt_selection_search_bound e f u v (true::x).length).1
    · exact (crtCertLanguage_carry H u v P check queryA queryU queryActive x (H x)).mpr rfl
    · intro n hn
      exact ((crtCertLanguage_carry H u v P check queryA queryU queryActive x n).mp hn).symm
  · intro x hv hx
    obtain ⟨ha,hc,h,hh,hi⟩ := hex x hv hx
    let W := polyBound u v (false::x).length
    let z := crtPack W (A x) (U x) h
    have hAW : A x < 2^W := ha.trans (hWidth x)
    have hUW : U x < 2^W := hc.trans (hWidth x)
    have hhW : h < 2^W := hh.trans (hWidth x)
    have hdec := crtPack_decode W (A x) (U x) h hAW hUW
    refine ⟨h,hh,hi,?_⟩
    apply crt_boundedLeast_unique Lang a b (false::x) z
    · exact (crtPack_lt W (A x) (U x) h hAW hUW hhW).trans_le
        (Nat.pow_le_pow_right (by decide) (crt_selection_search_bound e f u v (false::x).length).2)
    · apply (crtCertLanguage_compute H u v P check queryA queryU queryActive x z).mpr
      change (crtPackA W z < P x ∧ crtPackC W z < P x ∧ crtPackH W z < P x ∧
        check (x,(crtPackA W z,(crtPackC W z,crtPackH W z)))=true) ∧ _
      change crtPackA W z=A x ∧ _ at hdec
      rw [hdec.1,hdec.2.1,hdec.2.2]
      exact ⟨⟨ha,hc,hh,hi⟩,(hA x _).mpr rfl,(hU x _).mpr rfl,(hActive x).mpr hx⟩
    · intro n hn
      have hn' := (crtCertLanguage_compute H u v P check queryA queryU queryActive x n).mp hn
      have hna : crtPackA W n=A x := ((hA x _).mp hn'.2.1).symm
      have hnu : crtPackC W n=U x := ((hU x _).mp hn'.2.2.1).symm
      have hnc := hn'.1.2.2.2
      rw [hna,hnu] at hnc
      have hnh : crtPackH W n=h := hunique x hv hx _ h hn'.1.2.2.1 hh hnc hi
      rw [←crtPack_reconstruct W n,hna,hnu,hnh]
  · intro x hx
    apply crt_boundedLeast_empty Lang a b (false::x)
    intro n hn
    exact hx ((hActive x).mp
      ((crtCertLanguage_compute H u v P check queryA queryU queryActive x n).mp hn).2.2.2)

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def extendedCRTWord (z : Word) : Word := Turing.MultiTapeTM.unframe z
def extendedCRTBound (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame z))
def extendedCRTExtra (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame z)))
def extendedCRTModulus (z : Word) : ℕ :=
  ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame z)))
def extendedCRTRawExclude (z : Word) : ℕ :=
  if extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z then 0 else extendedCRTModulus z
def extendedCRTFactor (z : Word) : ℕ :=
  if extendedCRTExtra z=0 ∨ extendedCRTModulus z=extendedCRTExtra z then 1 else extendedCRTExtra z

def extendedCRTRawCofactorWord (z : Word) : Word :=
  true::pairWord (true::false::pairWord (extendedCRTBound z).bits (extendedCRTRawExclude z).bits)
    (extendedCRTModulus z).bits

def extendedCRTQueryU (q : Word × ℕ) : Word :=
  [false,false]++Turing.MultiTapeTM.frame (extendedCRTRawCofactorWord q.1)++q.2.bits

def extendedCRTQueryActive (deltaP : ℕ × ℕ → Word) (z : Word) : Word :=
  if extendedCRTExtra z≠0 ∧ extendedCRTModulus z=extendedCRTExtra z then
    if extendedCRTModulus z=2 then [true,true]
    else [false,false]++Turing.MultiTapeTM.frame (deltaP (extendedCRTModulus z,extendedCRTModulus z))++(1 : ℕ).bits
  else [false,false]++Turing.MultiTapeTM.frame (deltaP (extendedCRTBound z,extendedCRTModulus z))++(1 : ℕ).bits

def extendedCRTInverseCheck (q : Word × (ℕ × (ℕ × ℕ))) : Bool :=
  decide ((((q.2.2.1*extendedCRTFactor q.1)%extendedCRTModulus q.1)*q.2.2.2)%extendedCRTModulus q.1=1)

lemma extendedCRT_decode (w : Word) (B q p : ℕ) :
    let z := pairWord w (pairWord B.bits (pairWord q.bits p.bits))
    extendedCRTWord z=w ∧ extendedCRTBound z=B ∧ extendedCRTExtra z=q ∧ extendedCRTModulus z=p := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [extendedCRTWord,extendedCRTBound,extendedCRTExtra,extendedCRTModulus,
    unframe_pairWord,dropFrame_pairWord,hbits,and_self]

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] extendedCRTWord extendedCRTBound extendedCRTExtra extendedCRTModulus
  extendedCRTRawExclude extendedCRTFactor extendedCRTRawCofactorWord extendedCRTQueryU extendedCRTQueryActive extendedCRTInverseCheck

lemma native_extendedCRTWord : ComputableTidilyInPolyTime extendedCRTWord encBits encBits :=
  ComputableTidilyInPolyTime.unframe.of_enc_eq (fun _ => by unfold extendedCRTWord;rfl)
lemma native_extendedCRTBound : ComputableTidilyInPolyTime extendedCRTBound encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.dropFrame)).of_enc_eq
    (fun _ => by unfold extendedCRTBound;rfl)
lemma native_extendedCRTExtra : ComputableTidilyInPolyTime extendedCRTExtra encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp (ComputableTidilyInPolyTime.dropFrame.comp
    ComputableTidilyInPolyTime.dropFrame))).of_enc_eq (fun _ => by unfold extendedCRTExtra;rfl)
lemma native_extendedCRTModulus : ComputableTidilyInPolyTime extendedCRTModulus encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp (ComputableTidilyInPolyTime.dropFrame.comp
    ComputableTidilyInPolyTime.dropFrame))).of_enc_eq (fun _ => by unfold extendedCRTModulus;rfl)

lemma native_extendedCRTRawExclude : ComputableTidilyInPolyTime extendedCRTRawExclude encBits encNat := by
  have hnonzero : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  exact (ite_decide (decide_and hnonzero (decide_eq' native_extendedCRTModulus native_extendedCRTExtra))
    (const 0) native_extendedCRTModulus).of_enc_eq (fun _ => by unfold extendedCRTRawExclude;rfl)

lemma native_extendedCRTFactor : ComputableTidilyInPolyTime extendedCRTFactor encBits encNat :=
  (ite_decide (decide_or (decide_eq' native_extendedCRTExtra (const 0))
    (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)) (const 1) native_extendedCRTExtra).of_enc_eq
      (fun _ => by unfold extendedCRTFactor;rfl)

lemma native_extendedCRTRawCofactorWord : ComputableTidilyInPolyTime extendedCRTRawCofactorWord encBits encBits := by
  have hb := natBits.comp native_extendedCRTBound
  have he := natBits.comp native_extendedCRTRawExclude
  have hp := natBits.comp native_extendedCRTModulus
  have hpair := bitsAppend ((bitsFrame encBits).comp hb) he
  have htag := bitsCons (const true) (bitsCons (const false) hpair)
  exact (bitsCons (const true) (bitsAppend ((bitsFrame encBits).comp htag) hp)).of_enc_eq
    (fun _ => by unfold extendedCRTRawCofactorWord;rfl)

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] extendedCRTQueryU extendedCRTQueryActive extendedCRTInverseCheck

lemma native_extendedCRTQueryU : ComputableTidilyInPolyTime extendedCRTQueryU (encPair encBits encNat) encBits := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hc := native_extendedCRTRawCofactorWord.comp hi.fst'
  exact (bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hc)
    (natBits.comp hi.snd'))).of_enc_eq (fun _ => by unfold extendedCRTQueryU;rfl)

lemma native_extendedCRTQueryActive (deltaP : ℕ × ℕ → Word)
    (hP : ComputableTidilyInPolyTime deltaP (encPair encNat encNat) encBits) :
    ComputableTidilyInPolyTime (extendedCRTQueryActive deltaP) encBits encBits := by
  have hnonzero : ComputableTidilyInPolyTime (fun z => decide (extendedCRTExtra z≠0)) encBits encBool := by
    simpa only [Function.comp_def,decide_not] using bool_not.comp (decide_eq' native_extendedCRTExtra (const 0))
  have hguard := decide_and hnonzero (decide_eq' native_extendedCRTModulus native_extendedCRTExtra)
  have hbase := hP.comp (native_extendedCRTBound.prod native_extendedCRTModulus)
  have hquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hbase) (const (1 : ℕ).bits))
  have hnewbase := hP.comp (native_extendedCRTModulus.prod native_extendedCRTModulus)
  have hnewquery := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hnewbase) (const (1 : ℕ).bits))
  have hnew := ite_decide (decide_eq' native_extendedCRTModulus (const 2)) (const [true,true]) hnewquery
  exact (ite_decide hguard hnew hquery).of_enc_eq
    (fun _ => by unfold extendedCRTQueryActive;rfl)

lemma native_extendedCRTInverseCheck : ComputableTidilyInPolyTime extendedCRTInverseCheck
    (encPair encBits (encPair encNat (encPair encNat encNat))) encBool := by
  have hi := id' (encIn:=encPair encBits (encPair encNat (encPair encNat encNat)))
  have hx := hi.fst'
  have hu := hi.snd'.snd'.fst'
  have hh := hi.snd'.snd'.snd'
  have hp := native_extendedCRTModulus.comp hx
  have hf := native_extendedCRTFactor.comp hx
  have hc := binary_mod' (binary_mul' hu hf) hp
  exact (decide_eq' (binary_mod' (binary_mul' hc hh) hp) (const 1)).of_enc_eq
    (fun _ => by unfold extendedCRTInverseCheck;rfl)

end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma crtOddPrimeModuli_mem {B p : ℕ} :
    p ∈ crtOddPrimeModuli B ↔ p ≤ B ∧ p.Prime ∧ p≠2 := by
  simp only [crtOddPrimeModuli,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

lemma crtOddPrimeCofactor_zero (B : ℕ) : crtOddPrimeCofactor B 0=crtOddPrimeProduct B := by
  unfold crtOddPrimeCofactor crtOddPrimeProduct
  rw [Finset.erase_eq_of_notMem]
  intro h
  exact (show ¬Nat.Prime 0 by decide) (crtOddPrimeModuli_mem.mp h).2.1

lemma crtOddPrimeCofactor_identity {B p : ℕ} (hp : p ∈ crtOddPrimeModuli B) :
    p*crtOddPrimeCofactor B p=crtOddPrimeProduct B :=
  Finset.mul_prod_erase (crtOddPrimeModuli B) (fun q => q) hp

lemma crtOddPrimeCofactor_coprime (B p : ℕ) (hp : p.Prime) :
    p.Coprime (crtOddPrimeCofactor B p) := by
  unfold crtOddPrimeCofactor
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
  have hqp := (crtOddPrimeModuli_mem.mp hmem).2.1
  apply hp.coprime_iff_not_dvd.mpr
  intro hdvd
  have he : p=q := (hqp.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
  exact hne he.symm

lemma crtOddPrimeProduct_large (H : ℕ) :
    2^H ≤ crtOddPrimeProduct (crtPrimeGrid H) := by
  have hc : H ≤ (crtOddPrimeModuli (crtPrimeGrid H)).card := by
    simpa only [crtOddPrimeModuli,crtPrimeGrid,oddPrimeCount] using polynomial_odd_prime_supply H
  apply (Nat.pow_le_pow_right (by decide) hc).trans
  unfold crtOddPrimeProduct
  have hh := Finset.prod_le_prod' (s:=crtOddPrimeModuli (crtPrimeGrid H))
    (f:=fun _ => (2 : ℕ)) (g:=fun p => p)
    (fun p hp => (crtOddPrimeModuli_mem.mp hp).2.1.two_le)
  simpa only [Finset.prod_const] using hh

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def crtPrecision (B : ℕ) : ℕ := 4*(B+2)^2

lemma crtOddPrimeModuli_card_le (B : ℕ) : (crtOddPrimeModuli B).card ≤ B+1 := by
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

lemma crtOddPrimeProduct_pos (B : ℕ) : 0 < crtOddPrimeProduct B := by
  unfold crtOddPrimeProduct
  apply Finset.prod_pos
  intro p hp
  exact (crtOddPrimeModuli_mem.mp hp).2.1.pos

lemma crtOddPrimeProduct_upper (B : ℕ) : crtOddPrimeProduct B ≤ 2^((B+1)^2) := by
  have hb : ∀ p ∈ crtOddPrimeModuli B,p ≤ 2^(B+1) := by
    intro p hp
    exact ((crtOddPrimeModuli_mem.mp hp).1.trans (Nat.le_succ B)).trans Nat.lt_two_pow_self.le
  have hh := Finset.prod_le_pow_card (crtOddPrimeModuli B) (fun p => p) (2^(B+1)) hb
  apply hh.trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [pow_two] using Nat.mul_le_mul_left (B+1) (crtOddPrimeModuli_card_le B)

lemma crtPrecision_sufficient (B : ℕ) :
    2*crtOddPrimeProduct B*((crtOddPrimeModuli B).card+1) < 2^crtPrecision B := by
  have hc : (crtOddPrimeModuli B).card+1 ≤ 2^(B+2) :=
    (Nat.add_le_add_right (crtOddPrimeModuli_card_le B) 1).trans Nat.lt_two_pow_self.le
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (crtOddPrimeProduct_upper B)) hc
  have he : 2*2^((B+1)^2)*2^(B+2)=2^((B+1)^2+B+3) := by
    change (2 : ℕ)^1*2^((B+1)^2)*2^(B+2)=_
    rw [←pow_add,←pow_add]
    congr 1
    omega
  rw [he] at hh
  apply hh.trans_lt
  apply Nat.pow_lt_pow_right (by decide)
  unfold crtPrecision
  nlinarith

lemma native_crtPrecision : ComputableTidilyInPolyTime crtPrecision encNat encNat := by
  have ht := binary_add' (id' (encIn:=encNat)) (const 2)
  exact (binary_mul' (const 4) (binary_mul' ht ht)).of_enc_eq
    (fun B => by unfold crtPrecision;congr 1;ring)

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma extendedCRTPrimeModuli_mem (B q p : ℕ) :
    p ∈ extendedCRTPrimeModuli B q ↔ (q≠0 ∧ p=q) ∨ p ∈ crtOddPrimeModuli B := by
  unfold extendedCRTPrimeModuli
  by_cases hq : q=0 <;> simp [hq,eq_comm]

lemma extendedCRTPrimeModuli_prime (B q : ℕ) (hq : ValidExtendedCRTPrime B q)
    (p : ℕ) (hp : p ∈ extendedCRTPrimeModuli B q) : p.Prime := by
  rcases (extendedCRTPrimeModuli_mem B q p).mp hp with ⟨hq0,rfl⟩|hp
  · exact (hq.resolve_left hq0).1
  · exact (crtOddPrimeModuli_mem.mp hp).2.1

lemma extendedCRTPrimeProduct_formula (B q : ℕ) (hq : ValidExtendedCRTPrime B q) :
    extendedCRTPrimeProduct B q=if q=0 then crtOddPrimeProduct B else q*crtOddPrimeProduct B := by
  unfold extendedCRTPrimeProduct extendedCRTPrimeModuli
  by_cases h0 : q=0
  · simp only [if_pos h0]
    rfl
  · have hn : q ∉ crtOddPrimeModuli B := (hq.resolve_left h0).2
    rw [if_neg h0,if_neg h0,Finset.prod_insert hn]
    rfl

lemma extendedCRTPrimeCofactor_formula (B q p : ℕ) (hq : ValidExtendedCRTPrime B q) :
    extendedCRTPrimeCofactor B q p=
      if q=0 then crtOddPrimeCofactor B p else
        if p=q then crtOddPrimeProduct B else q*crtOddPrimeCofactor B p := by
  unfold extendedCRTPrimeCofactor extendedCRTPrimeModuli
  by_cases h0 : q=0
  · simp only [if_pos h0]
    rfl
  · have hn : q ∉ crtOddPrimeModuli B := (hq.resolve_left h0).2
    rw [if_neg h0,if_neg h0]
    by_cases hpq : p=q
    · subst p
      rw [if_pos rfl,Finset.erase_insert hn]
      rfl
    · rw [if_neg hpq,Finset.erase_insert_of_ne (Ne.symm hpq)]
      rw [Finset.prod_insert (by exact fun h => hn (Finset.mem_of_mem_erase h))]
      rfl

lemma extendedCRTPrimeCofactor_coprime (B q p : ℕ) (hq : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) : Nat.Coprime p (extendedCRTPrimeCofactor B q p) := by
  have hpp := extendedCRTPrimeModuli_prime B q hq p hp
  unfold extendedCRTPrimeCofactor
  apply Nat.Coprime.prod_right
  intro r hr
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
  have hrp := extendedCRTPrimeModuli_prime B q hq r hr
  apply hpp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p=r := (hrp.eq_one_or_self_of_dvd p hd).resolve_left hpp.ne_one
  exact hne he.symm

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma coprime_bounded_inverse (a p : ℕ) (hp : 0 < p) (hc : Nat.Coprime a p) :
    ∃ h : ℕ,h<p ∧ (a*h)%p=1%p := by
  letI : NeZero p := ⟨hp.ne'⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a p).mpr hc
  refine ⟨(↑(u⁻¹) : ZMod p).val,ZMod.val_lt _,?_⟩
  have hh : ((a*(↑(u⁻¹) : ZMod p).val : ℕ) : ZMod p)=(1 : ZMod p) := by
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val]
    rw [←hu]
    exact Units.mul_inv u
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa only [Nat.cast_one] using hh)

lemma coprime_basis_inverses {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i,0 < p i)
    (hco : Pairwise (fun i j => Nat.Coprime (p i) (p j))) :
    ∃ h : ι → ℕ,∀ i,h i<p i ∧
      ((∏ j ∈ Finset.univ.erase i,p j)*h i)%(p i)=1%(p i) := by
  have he (i : ι) : ∃ h : ℕ,h<p i ∧
      ((∏ j ∈ Finset.univ.erase i,p j)*h)%(p i)=1%(p i) := by
    apply coprime_bounded_inverse _ _ (hp i)
    apply Nat.Coprime.prod_left
    intro j hj
    exact hco (Finset.mem_erase.mp hj).1
  exact Classical.axiom_of_choice he

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma extendedCRT_inverse_exists (B q p : ℕ) (hv : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) :
    ∃ h : ℕ,h < p ∧ ((extendedCRTPrimeCofactor B q p%p)*h)%p=1 := by
  have hpp := extendedCRTPrimeModuli_prime B q hv p hp
  obtain ⟨h,hh,he⟩ := coprime_bounded_inverse (extendedCRTPrimeCofactor B q p) p hpp.pos
    (extendedCRTPrimeCofactor_coprime B q p hv hp).symm
  refine ⟨h,hh,?_⟩
  rw [Nat.mod_mul_mod]
  simpa only [Nat.mod_eq_of_lt hpp.one_lt] using he

lemma extendedCRT_inverse_unique (B q p h₁ h₂ : ℕ) (hv : ValidExtendedCRTPrime B q)
    (hp : p ∈ extendedCRTPrimeModuli B q) (h₁p : h₁ < p) (h₂p : h₂ < p)
    (h₁i : ((extendedCRTPrimeCofactor B q p%p)*h₁)%p=1)
    (h₂i : ((extendedCRTPrimeCofactor B q p%p)*h₂)%p=1) : h₁=h₂ := by
  rw [Nat.mod_mul_mod] at h₁i h₂i
  have hm : extendedCRTPrimeCofactor B q p*h₁ ≡ extendedCRTPrimeCofactor B q p*h₂ [MOD p] :=
    h₁i.trans h₂i.symm
  have hg : Nat.gcd p (extendedCRTPrimeCofactor B q p)=1 := extendedCRTPrimeCofactor_coprime B q p hv hp
  exact (Nat.ModEq.cancel_left_of_coprime hg hm).eq_of_lt_of_lt h₁p h₂p

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open scoped BigOperators

lemma selectedCRT_cofactor_coprime (S : Finset ℕ) (hS : ∀ r ∈ S,r.Prime) (p : ℕ) (hp : p.Prime) :
    Nat.Coprime p (∏ r ∈ S.erase p,r) := by
  apply Nat.Coprime.prod_right
  intro r hr
  obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have he : p=r := ((hS r hr).eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one
  exact hne he.symm

lemma selectedCRT_inverse_exists (S : Finset ℕ) (hS : ∀ r ∈ S,r.Prime) (p : ℕ) (hp : p.Prime) :
    ∃ h,h<p ∧ (((∏ r ∈ S.erase p,r)%p)*h)%p=1 := by
  obtain ⟨h,hh,he⟩ := coprime_bounded_inverse (∏ r ∈ S.erase p,r) p hp.pos (selectedCRT_cofactor_coprime S hS p hp).symm
  refine ⟨h,hh,?_⟩
  rw [Nat.mod_mul_mod]
  simpa only [Nat.mod_eq_of_lt hp.one_lt] using he

lemma selectedCRT_inverse_unique (S : Finset ℕ) (hS : ∀ r ∈ S,r.Prime) (p h₁ h₂ : ℕ) (hp : p.Prime)
    (h₁p : h₁<p) (h₂p : h₂<p)
    (h₁i : (((∏ r ∈ S.erase p,r)%p)*h₁)%p=1) (h₂i : (((∏ r ∈ S.erase p,r)%p)*h₂)%p=1) : h₁=h₂ := by
  rw [Nat.mod_mul_mod] at h₁i h₂i
  have hm : Nat.ModEq p ((∏ r ∈ S.erase p,r)*h₁) ((∏ r ∈ S.erase p,r)*h₂) := h₁i.trans h₂i.symm
  exact (Nat.ModEq.cancel_left_of_coprime (selectedCRT_cofactor_coprime S hS p hp) hm).eq_of_lt_of_lt h₁p h₂p

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped BigOperators

abbrev SelectedCRTSet := Word → ℕ → ℕ → Finset ℕ

def selectedCRTSetAt (S : SelectedCRTSet) (z : Word) : Finset ℕ :=
  S (extendedCRTWord z) (extendedCRTBound z) (extendedCRTExtra z)

def selectedCRTInverseCheck (x : Word × (ℕ × (ℕ × ℕ))) : Bool :=
  decide ((x.2.2.1*x.2.2.2)%extendedCRTModulus x.1=1)

lemma native_selectedCRTInverseCheck : ComputableTidilyInPolyTime selectedCRTInverseCheck
    (encPair encBits (encPair encNat (encPair encNat encNat))) encBool := by
  have hi := id' (encIn:=encPair encBits (encPair encNat (encPair encNat encNat)))
  exact (decide_eq' (binary_mod' (binary_mul' hi.snd'.snd'.fst' hi.snd'.snd'.snd')
    (native_extendedCRTModulus.comp hi.fst')) (const 1)).of_enc_eq (fun _ => rfl)

lemma selected_crt_coordinate_oracle (H A U F : Word → ℕ) (S : SelectedCRTSet) (Good : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hS : ∀ z,Good z → ∀ p ∈ selectedCRTSetAt S z,p.Prime)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hQU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hQP : ComputableTidilyInPolyTime queryActive encBits encBits)
    (hAquery : ∀ z a,taggedOracle (NaturalGraphLanguage H) (queryA (z,a)) ↔ A z=a)
    (hUquery : ∀ z a,taggedOracle (NaturalGraphLanguage H) (queryU (z,a)) ↔ U z=a)
    (hActive : ∀ z,taggedOracle (NaturalGraphLanguage H) (queryActive z) ↔
      (extendedCRTModulus z).Prime ∧ extendedCRTModulus z ∈ selectedCRTSetAt S z)
    (hA : ∀ z,Good z → extendedCRTModulus z ∈ selectedCRTSetAt S z → A z=F (extendedCRTWord z)%extendedCRTModulus z)
    (hU : ∀ z,Good z → extendedCRTModulus z ∈ selectedCRTSetAt S z →
      U z=(∏ p ∈ (selectedCRTSetAt S z).erase (extendedCRTModulus z),p)%extendedCRTModulus z) :
    ∃ (K : Word → ℕ) (u v a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage K) ∧
      (∀ x,(K x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,K (true::x)=H x) ∧
      (∀ z,¬(extendedCRTModulus z).Prime → K (false::z)=0) ∧
      (∀ z,extendedCRTModulus z ∉ selectedCRTSetAt S z → K (false::z)=0) ∧
      (∀ z,Good z → extendedCRTModulus z ∈ selectedCRTSetAt S z →
        let W := polyBound u v (false::z).length
        crtPackA W (K (false::z))=F (extendedCRTWord z)%extendedCRTModulus z ∧
        crtPackH W (K (false::z))<extendedCRTModulus z ∧
        (((∏ p ∈ (selectedCRTSetAt S z).erase (extendedCRTModulus z),p)%extendedCRTModulus z)*crtPackH W (K (false::z)))%extendedCRTModulus z=1 ∧
        0<K (false::z)) := by
  obtain ⟨c,d,hlen⟩ := native_extendedCRTModulus.polyBounded_length.exists_le
  have hpBits : ∀ z,(extendedCRTModulus z).bits.length ≤ polyBound c d z.length := by
    simpa only [encBits_apply,encNat_apply,polyBound] using hlen
  let u := c+1
  let v := d
  have hWidth : ∀ z,extendedCRTModulus z < 2^polyBound u v (false::z).length := by
    intro z
    apply (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hpBits z)).trans_le
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (by dsimp [u];omega) (Nat.pow_le_pow_left (by simp) d))
  let Active := fun z => (extendedCRTModulus z).Prime ∧ extendedCRTModulus z ∈ selectedCRTSetAt S z
  have hbounds (z : Word) (hg : Good z) (hp : Active z) : A z<extendedCRTModulus z ∧ U z<extendedCRTModulus z := by
    rw [hA z hg hp.2,hU z hg hp.2]
    exact ⟨Nat.mod_lt _ hp.1.pos,Nat.mod_lt _ hp.1.pos⟩
  have hcheck (z : Word) (hg : Good z) (hp : Active z) (h : ℕ) : selectedCRTInverseCheck (z,(A z,(U z,h)))=true ↔
      (((∏ p ∈ (selectedCRTSetAt S z).erase (extendedCRTModulus z),p)%extendedCRTModulus z)*h)%extendedCRTModulus z=1 := by
    simp only [selectedCRTInverseCheck,decide_eq_true_eq,hU z hg hp.2]
  have hex : ∀ z,Good z → Active z → A z<extendedCRTModulus z ∧ U z<extendedCRTModulus z ∧
      ∃ h,h<extendedCRTModulus z ∧ selectedCRTInverseCheck (z,(A z,(U z,h)))=true := by
    intro z hg hp
    obtain ⟨h,hh,hi⟩ := selectedCRT_inverse_exists (selectedCRTSetAt S z) (hS z hg) (extendedCRTModulus z) hp.1
    exact ⟨(hbounds z hg hp).1,(hbounds z hg hp).2,h,hh,(hcheck z hg hp h).mpr hi⟩
  have huniq : ∀ z,Good z → Active z → ∀ h₁ h₂,h₁<extendedCRTModulus z → h₂<extendedCRTModulus z →
      selectedCRTInverseCheck (z,(A z,(U z,h₁)))=true → selectedCRTInverseCheck (z,(A z,(U z,h₂)))=true → h₁=h₂ := by
    intro z hg hp h₁ h₂ hb₁ hb₂ hi₁ hi₂
    exact selectedCRT_inverse_unique (selectedCRTSetAt S z) (hS z hg) _ _ _ hp.1 hb₁ hb₂
      ((hcheck z hg hp h₁).mp hi₁) ((hcheck z hg hp h₂).mp hi₂)
  obtain ⟨K,hKG,hKbits,hcarry,hcompute,hzero⟩ := crt_certificate_selection_on_promises H A U extendedCRTModulus Active Good u v e f j
    selectedCRTInverseCheck queryA queryU queryActive native_extendedCRTModulus native_selectedCRTInverseCheck hQA hQU hQP hG hH hWidth
    hAquery hUquery hActive hex huniq
  refine ⟨K,u,v,e+3*u,max f v,hKG,hKbits,hcarry,?_,?_,?_⟩
  · intro z hp
    exact hzero z (fun hh => hp hh.1)
  · intro z hp
    exact hzero z (fun hh => hp hh.2)
  · intro z hg hp
    have hact : Active z := ⟨hS z hg _ hp,hp⟩
    obtain ⟨h,hh,hc,hK⟩ := hcompute z hg hact
    let W := polyBound u v (false::z).length
    have hAW := (hbounds z hg hact).1.trans (hWidth z)
    have hUW := (hbounds z hg hact).2.trans (hWidth z)
    have hd := crtPack_decode W (A z) (U z) h hAW hUW
    change crtPackA W (K (false::z))=_ ∧ _
    rw [hK,hd.1,hd.2.2,hA z hg hp]
    refine ⟨rfl,hh,(hcheck z hg hact h).mp hc,?_⟩
    have hp0 := hact.1.pos
    have hnot : h≠0 := by
      intro he
      have hi := (hcheck z hg hact h).mp hc
      rw [he,Nat.mul_zero,Nat.zero_mod] at hi
      omega
    unfold crtPack
    positivity

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def primeScaledBitFunction : ℕ × (ℕ × (ℕ × ℕ)) → Bool :=
  Classical.choose scaled_prime_rational_bit_polynomial_time
lemma native_primeScaledBitFunction : ComputableTidilyInPolyTime primeScaledBitFunction
    (encPair encNat (encPair encNat (encPair encNat encNat))) encBool :=
  (Classical.choose_spec scaled_prime_rational_bit_polynomial_time).1.tidy
lemma primeScaledBitFunction_correct (a p H q : ℕ) (hp : p.Prime) :
    primeScaledBitFunction (a,p,H,q)=(a*2^H/p).testBit q :=
  (Classical.choose_spec scaled_prime_rational_bit_polynomial_time).2 a p H q hp
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

def extendedSumWord (ctx : Word) : Word := Turing.MultiTapeTM.unframe ctx.tail
def extendedSumBound (ctx : Word) : ℕ := ofBits (Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.dropFrame ctx.tail))
def extendedSumExtra (ctx : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.dropFrame ctx.tail))
def extendedSumWidth (ctx : Word) : ℕ := polyBound 2 1 ctx.length
def extendedSumPrecision (ctx : Word) : ℕ :=
  4*(extendedSumBound ctx+extendedSumExtra ctx+3)^2+extendedSumWidth ctx+3

def extendedTermContext (z : Word) : Word := Turing.MultiTapeTM.unframe z
def extendedTermIndex (z : Word) : ℕ := ofBits (Turing.MultiTapeTM.dropFrame z)
def extendedTermData (z : Word) : Word :=
  pairWord (extendedSumWord (extendedTermContext z))
    (pairWord (extendedSumBound (extendedTermContext z)).bits
      (pairWord (extendedSumExtra (extendedTermContext z)).bits (extendedTermIndex z).bits))
def extendedTermSource (z : Word) : Word :=
  if (extendedTermContext z).headD false then (extendedTermContext z).tail else false::extendedTermData z
def extendedTermFieldWidth (u v : ℕ) (z : Word) : ℕ := polyBound u v (false::extendedTermData z).length

def extendedDyadicTerm (K : Word → ℕ) (u v : ℕ) (z : Word) : ℕ :=
  let k := K (extendedTermSource z)
  if (extendedTermContext z).headD false then if extendedTermIndex z=0 then k else 0
  else if k=0 then 0
  else (crtPackA (extendedTermFieldWidth u v z) k*crtPackH (extendedTermFieldWidth u v z) k)*
    2^extendedSumPrecision (extendedTermContext z)/extendedTermIndex z

noncomputable def extendedDyadicBit (u v : ℕ) (q : Word × (ℕ × ℕ)) : Bool :=
  let z := q.1
  let k := q.2.1
  let i := q.2.2
  if (extendedTermContext z).headD false then
    if extendedTermIndex z=0 then k.testBit i else false
  else if k=0 then false
  else primeScaledBitFunction
    (crtPackA (extendedTermFieldWidth u v z) k*crtPackH (extendedTermFieldWidth u v z) k,
      extendedTermIndex z,extendedSumPrecision (extendedTermContext z),i)

lemma extendedDyadicBit_correct (K : Word → ℕ) (u v : ℕ)
    (hprime : ∀ z,(extendedTermContext z).headD false=false →
      K (extendedTermSource z)≠0 → (extendedTermIndex z).Prime) (z : Word) (i : ℕ) :
    extendedDyadicBit u v (z,(K (extendedTermSource z),i))=(extendedDyadicTerm K u v z).testBit i := by
  unfold extendedDyadicBit extendedDyadicTerm
  dsimp only
  cases hm : (extendedTermContext z).headD false
  · simp only [Bool.false_eq_true,ite_false]
    by_cases hk : K (extendedTermSource z)=0
    · simp only [if_pos hk,Nat.zero_testBit]
    · rw [if_neg hk,if_neg hk]
      exact primeScaledBitFunction_correct _ _ _ _ (hprime z hm hk)
  · simp only [ite_true]
    by_cases hi : extendedTermIndex z=0 <;> simp only [hi,ite_true,ite_false,Nat.zero_testBit]

lemma extendedTermData_modulus (z : Word) : extendedCRTModulus (extendedTermData z)=extendedTermIndex z :=
  (extendedCRT_decode _ _ _ _).2.2.2

lemma extendedTerm_prime_of_nonprime_default (K : Word → ℕ)
    (hzero : ∀ z,¬(extendedCRTModulus z).Prime → K (false::z)=0) (z : Word)
    (hm : (extendedTermContext z).headD false=false) (hk : K (extendedTermSource z)≠0) :
    (extendedTermIndex z).Prime := by
  by_contra hp
  have hz := hzero (extendedTermData z) (by simpa only [extendedTermData_modulus] using hp)
  exact hk (by simpa only [extendedTermSource,hm,Bool.false_eq_true,ite_false] using hz)

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM

def extendedDataWord (w : Word) (B q p : ℕ) : Word := pairWord w (pairWord B.bits (pairWord q.bits p.bits))
def extendedInverseAt (K : Word → ℕ) (u v : ℕ) (w : Word) (B q p : ℕ) : ℕ :=
  crtPackH (polyBound u v (false::extendedDataWord w B q p).length) (K (false::extendedDataWord w B q p))

def ExtendedDecodedData (K F : Word → ℕ) (u v : ℕ) (Good : Word → Prop) : Prop :=
  ∀ w B q p,Good (extendedDataWord w B q p) → ValidExtendedCRTPrime B q → p ∈ extendedCRTPrimeModuli B q →
    let z := false::extendedDataWord w B q p
    let W := polyBound u v z.length
    crtPackA W (K z)=F w%p ∧ crtPackH W (K z) < p ∧
      ((extendedCRTPrimeCofactor B q p%p)*crtPackH W (K z))%p=1 ∧ 0 < K z

lemma extendedSum_decode (w : Word) (B q : ℕ) :
    let ctx := false::pairWord w (pairWord B.bits q.bits)
    extendedSumWord ctx=w ∧ extendedSumBound ctx=B ∧ extendedSumExtra ctx=q := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [extendedSumWord,extendedSumBound,extendedSumExtra,List.tail_cons,
    unframe_pairWord,dropFrame_pairWord,hbits,and_self]

lemma extendedDyadicTerm_code (K : Word → ℕ) (u v : ℕ) (w i : Word) (B q p : ℕ) (hi : ofBits i=p) :
    let ctx := false::pairWord w (pairWord B.bits q.bits)
    let z := false::extendedDataWord w B q p
    let W := polyBound u v z.length
    extendedDyadicTerm K u v (Turing.MultiTapeTM.frame ctx++i)=
      if K z=0 then 0 else (crtPackA W (K z)*crtPackH W (K z))*2^extendedSumPrecision ctx/p := by
  have hbits (k : ℕ) : ofBits k.bits=k := Nat.foldr_bit_bits k
  simp only [extendedDyadicTerm,extendedTermSource,extendedTermContext,extendedTermIndex,extendedTermData,
    extendedTermFieldWidth,extendedDataWord,extendedSumWord,extendedSumBound,extendedSumExtra,
    unframe_frame_append,dropFrame_frame_append,unframe_pairWord,dropFrame_pairWord,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,hbits,hi]
  rfl

lemma extendedInverseAt_unique (K F : Word → ℕ) (u v : ℕ) (Good : Word → Prop)
    (hdata : ExtendedDecodedData K F u v Good) (w₁ w₂ : Word) (B q p : ℕ)
    (h₁ : Good (extendedDataWord w₁ B q p)) (h₂ : Good (extendedDataWord w₂ B q p))
    (hv : ValidExtendedCRTPrime B q) (hp : p ∈ extendedCRTPrimeModuli B q) :
    extendedInverseAt K u v w₁ B q p=extendedInverseAt K u v w₂ B q p := by
  have hd₁ := hdata w₁ B q p h₁ hv hp
  have hd₂ := hdata w₂ B q p h₂ hv hp
  exact extendedCRT_inverse_unique B q p _ _ hv hp hd₁.2.1 hd₂.2.1 hd₁.2.2.1 hd₂.2.2.1

lemma extendedSum_width_covers (w : Word) (B q : ℕ) :
    let N := 2^extendedSumWidth (false::pairWord w (pairWord B.bits q.bits))
    B < N ∧ q < N := by
  have houter := length_unframe_add_dropFrame_le (pairWord w (pairWord B.bits q.bits))
  rw [dropFrame_pairWord] at houter
  have hinner := length_unframe_add_dropFrame_le (pairWord B.bits q.bits)
  rw [unframe_pairWord,dropFrame_pairWord] at hinner
  have hsmall (a : ℕ) : a < 2^a.bits.length := by simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt a.bits
  dsimp only
  constructor
  · apply (hsmall B).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [extendedSumWidth,polyBound,pow_one,List.length_cons]
    omega
  · apply (hsmall q).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [extendedSumWidth,polyBound,pow_one,List.length_cons]
    omega

lemma extendedSum_width_same (w₁ w₂ : Word) (B q : ℕ) (hlen : w₁.length=w₂.length) :
    extendedSumWidth (false::pairWord w₁ (pairWord B.bits q.bits))=
      extendedSumWidth (false::pairWord w₂ (pairWord B.bits q.bits)) := by
  have hpair : (pairWord w₁ (pairWord B.bits q.bits)).length=(pairWord w₂ (pairWord B.bits q.bits)).length := by
    change (Turing.MultiTapeTM.frame w₁++pairWord B.bits q.bits).length=
      (Turing.MultiTapeTM.frame w₂++pairWord B.bits q.bits).length
    simp only [List.length_append,length_frame,hlen]
  simp only [extendedSumWidth,List.length_cons,hpair]

lemma extendedSum_precision_same (w₁ w₂ : Word) (B q : ℕ) (hlen : w₁.length=w₂.length) :
    extendedSumPrecision (false::pairWord w₁ (pairWord B.bits q.bits))=
      extendedSumPrecision (false::pairWord w₂ (pairWord B.bits q.bits)) := by
  rw [extendedSumPrecision,extendedSumPrecision,(extendedSum_decode w₁ B q).2.1,
    (extendedSum_decode w₂ B q).2.1,(extendedSum_decode w₁ B q).2.2,(extendedSum_decode w₂ B q).2.2,
    extendedSum_width_same w₁ w₂ B q hlen]

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
attribute [local irreducible] extendedSumWord extendedSumBound extendedSumExtra extendedSumWidth extendedSumPrecision
  extendedTermContext extendedTermIndex extendedTermData extendedTermSource extendedTermFieldWidth extendedDyadicBit

lemma native_extendedSumWord : ComputableTidilyInPolyTime extendedSumWord encBits encBits :=
  (ComputableTidilyInPolyTime.unframe.comp bitsTail).of_enc_eq (fun _ => by unfold extendedSumWord;rfl)
lemma native_extendedSumBound : ComputableTidilyInPolyTime extendedSumBound encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp
    (ComputableTidilyInPolyTime.dropFrame.comp bitsTail))).of_enc_eq (fun _ => by unfold extendedSumBound;rfl)
lemma native_extendedSumExtra : ComputableTidilyInPolyTime extendedSumExtra encBits encNat :=
  (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp
    (ComputableTidilyInPolyTime.dropFrame.comp bitsTail))).of_enc_eq (fun _ => by unfold extendedSumExtra;rfl)
lemma native_extendedSumWidth : ComputableTidilyInPolyTime extendedSumWidth encBits encUnary :=
  ((native_polyBound_unary 2 1).comp length_bits).of_enc_eq (fun _ => by unfold extendedSumWidth;rfl)
lemma native_extendedSumPrecision : ComputableTidilyInPolyTime extendedSumPrecision encBits encNat := by
  have hB := binary_add' (binary_add' native_extendedSumBound native_extendedSumExtra) (const 3)
  have hsq := binary_mul' (const 4) (binary_mul' hB hB)
  have hr := unary_to_binary.comp native_extendedSumWidth
  exact (binary_add' (binary_add' hsq hr) (const 3)).of_enc_eq
    (fun _ => by unfold extendedSumPrecision;dsimp only [Function.comp_apply];congr 2;ring)
lemma native_extendedTermContext : ComputableTidilyInPolyTime extendedTermContext encBits encBits :=
  ComputableTidilyInPolyTime.unframe.of_enc_eq (fun _ => by unfold extendedTermContext;rfl)
lemma native_extendedTermIndex : ComputableTidilyInPolyTime extendedTermIndex encBits encNat :=
  (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame).of_enc_eq (fun _ => by unfold extendedTermIndex;rfl)
lemma native_extendedTermData : ComputableTidilyInPolyTime extendedTermData encBits encBits := by
  have hc := native_extendedTermContext
  have hw := native_extendedSumWord.comp hc
  have hb := natBits.comp (native_extendedSumBound.comp hc)
  have hq := natBits.comp (native_extendedSumExtra.comp hc)
  have hp := natBits.comp native_extendedTermIndex
  have hqp := bitsAppend ((bitsFrame encBits).comp hq) hp
  have hBqp := bitsAppend ((bitsFrame encBits).comp hb) hqp
  exact (bitsAppend ((bitsFrame encBits).comp hw) hBqp).of_enc_eq (fun _ => by unfold extendedTermData;rfl)
lemma native_extendedTermSource : ComputableTidilyInPolyTime extendedTermSource encBits encBits := by
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp native_extendedTermContext
  exact (hm.cond (bitsTail.comp native_extendedTermContext)
    (bitsCons (const false) native_extendedTermData)).of_enc_eq (fun _ => by unfold extendedTermSource;rfl)
lemma native_extendedTermFieldWidth (u v : ℕ) :
    ComputableTidilyInPolyTime (extendedTermFieldWidth u v) encBits encUnary :=
  ((native_polyBound_unary u v).comp (length_bits.comp (bitsCons (const false) native_extendedTermData))).of_enc_eq
    (fun _ => by unfold extendedTermFieldWidth;rfl)

lemma native_extendedDyadicBit (u v : ℕ) : ComputableTidilyInPolyTime (extendedDyadicBit u v)
    (encPair encBits (encPair encNat encNat)) encBool := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hz := hi.fst'
  have hk := hi.snd'.fst'
  have hbit := hi.snd'.snd'
  have hW := (native_extendedTermFieldWidth u v).comp hz
  have ha := native_crtPackA hW hk
  have hh := native_crtPackH hW hk
  have hp := native_extendedTermIndex.comp hz
  have hprec := native_extendedSumPrecision.comp (native_extendedTermContext.comp hz)
  have hrat := native_primeScaledBitFunction.comp ((binary_mul' ha hh).prod (hp.prod (hprec.prod hbit)))
  have hcarry := ite_decide (decide_eq' hp (const 0))
    (native_binary_bit_read.comp (hk.prod hbit)) (const false)
  have hcompute := ite_decide (decide_eq' hk (const 0)) (const false) hrat
  have hm := (headD (encA:=encBool) (encL:=encBits) false).comp (native_extendedTermContext.comp hz)
  exact (hm.cond hcarry hcompute).of_enc_eq (fun _ => by unfold extendedDyadicBit;rfl)

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturals_equal_iff_bounded_word_bits (a b p : ℕ)
    (ha : a.bits.length ≤ p) (hb : b.bits.length ≤ p) :
    a=b ↔ ∀ w : Word,w.length=p → a.testBit (ofBits w)=b.testBit (ofBits w) := by
  constructor
  · intro h;rw [h];simp
  · intro h
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases hq : q<2^p
    · have hw := h (Cslib.BitString.lowBits p q) (Cslib.BitString.length_lowBits _ _)
      simpa only [ofBits_eq_lsbValue,Cslib.BitString.lsbValue_lowBits hq] using hw
    · have hpq : p≤q := by
        have hpp : p≤2^p := Nat.lt_two_pow_self.le
        omega
      have haa : a<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using ha.trans hpq))
      have hbb : b<2^q := (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hb.trans hpq))
      rw [Nat.testBit_eq_false_of_lt haa,Nat.testBit_eq_false_of_lt hbb]

lemma graph_bit_clock_bounds (F : Word → ℕ) (a b : ℕ)
    (hF : ∀ x,(F x).bits.length≤polyBound a b x.length) (z : Word) :
    (F (Turing.MultiTapeTM.unframe z)).bits.length≤polyBound (a+1) (b+1) z.length ∧
      (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤polyBound (a+1) (b+1) z.length := by
  have hlen := length_unframe_add_dropFrame_le z
  have hword := Nat.foldr_bit_lt (Turing.MultiTapeTM.dropFrame z)
  have hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).bits.length≤(Turing.MultiTapeTM.dropFrame z).length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hword
  have hp : z.length+1≤(z.length+1)^(b+1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n:=z.length+1) (by omega) (show 1≤b+1 by omega)
  have hpow : ((Turing.MultiTapeTM.unframe z).length+1)^b≤(z.length+1)^(b+1) :=
    (Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ b))
  constructor
  · apply (hF _).trans
    change a*((Turing.MultiTapeTM.unframe z).length+1)^b≤(a+1)*(z.length+1)^(b+1)
    exact Nat.mul_le_mul (Nat.le_succ a) hpow
  · apply hv.trans
    change _≤(a+1)*(z.length+1)^(b+1)
    nlinarith

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortGraphBitBody (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if v.testBit z.2.2 then [false,false]++Turing.MultiTapeTM.frame z.2.1++v.bits
  else [true,false]

def shortGraphBitQuery (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortGraphBitBody shortGraphBitQuery

lemma native_shortGraphBitBody : ComputableTidilyInPolyTime shortGraphBitBody
    (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hk := hi.snd'.snd'
  have hx := hi.snd'.fst'
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp hv))
  exact ((native_binary_bit_read.comp (hv.prod hk)).cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortGraphBitBody;rfl)

lemma native_shortGraphBitQuery : ComputableTidilyInPolyTime shortGraphBitQuery encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := native_shortGraphBitBody.comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortGraphBitBody (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortGraphBitQuery;rfl)

lemma shortGraphBitQuery_code (F : Word → ℕ) (root w : Word) :
    taggedOracle (NaturalGraphLanguage F) (shortGraphBitQuery (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        (ofBits w).testBit k=true ∧ F x=ofBits w := by
  unfold shortGraphBitQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortGraphBitBody
    dsimp only
    by_cases hb : (ofBits w).testBit u.2=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bits {F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage F)) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ polyBound c d x.length) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists shortGraphBitQuery native_shortGraphBitQuery.computableInPolyTime
    (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortGraphBitQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hb := (hF x)
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (F x).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply hb.trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : F x < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (F x),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    simpa only [hv] using hbit

end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime Cslib.BitString

def shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (z : Word × (Word × ℕ)) : Word :=
  let v := ofBits z.1
  if B (z.2.1,(v,z.2.2)) then
    [false,false]++Turing.MultiTapeTM.frame (delta z.2.1)++v.bits
  else [true,false]

def shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool) (z : Word) : Word :=
  (parseNaturalBitQuery (Turing.MultiTapeTM.unframe z)).elim [true,false] fun u =>
    shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u)

attribute [local irreducible] shortTransformBody shortTransformQuery

lemma native_shortTransformBody (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformBody delta B)
      (encPair encBits (encPair encBits encNat)) encBits := by
  have hi := id' (encIn:=encPair encBits (encPair encBits encNat))
  have hv := bitsToNat.comp hi.fst'
  have hx := hi.snd'.fst'
  have hk := hi.snd'.snd'
  have hb := hB.comp (hx.prod (hv.prod hk))
  have hq := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (hd.comp hx)) (natBits.comp hv))
  exact (hb.cond hq (const [true,false])).of_enc_eq
    (fun z => by unfold shortTransformBody;rfl)

lemma native_shortTransformQuery (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool) :
    ComputableTidilyInPolyTime (shortTransformQuery delta B) encBits encBits := by
  have hp := native_parseNaturalBitQuery.comp ComputableTidilyInPolyTime.unframe
  let encU := encPair encBits encNat
  have hi := id' (encIn:=encPair encBits encU)
  have hw := ComputableTidilyInPolyTime.dropFrame.comp hi.fst'
  have hb := (native_shortTransformBody delta B hd hB).comp (hw.prod hi.snd')
  exact (optionElimWithInput
    (body:=fun (z : Word) (u : Word × ℕ) => shortTransformBody delta B (Turing.MultiTapeTM.dropFrame z,u))
    hp (const [true,false]) hb).of_enc_eq (fun z => by unfold shortTransformQuery;rfl)

lemma shortTransformQuery_code (H : Word → ℕ) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool) (root w : Word) :
    taggedOracle (NaturalGraphLanguage H) (shortTransformQuery delta B (pairWord root w)) ↔
      ∃ x k,parseNaturalBitQuery root=some (x,k) ∧
        B (x,(ofBits w,k))=true ∧ H (delta x)=ofBits w := by
  unfold shortTransformQuery
  simp only [unframe_pairWord,dropFrame_pairWord]
  cases hp : parseNaturalBitQuery root with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,false_iff]
    rintro ⟨x,k,hx,hb,hv⟩
    cases hx
  | some u =>
    simp only [Option.elim_some]
    unfold shortTransformBody
    dsimp only
    by_cases hb : B (u.1,(ofBits w,u.2))=true
    · rw [if_pos hb]
      simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
        NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
      constructor
      · intro he
        exact ⟨u.1,u.2,rfl,hb,he⟩
      · rintro ⟨x,k,he,hb,hv⟩
        cases he
        exact hv
    · rw [if_neg hb]
      simp only [taggedOracle,Bool.false_eq_true,false_iff]
      rintro ⟨x,k,he,hbit,hv⟩
      cases he
      exact hb hbit

lemma AtCHLevel.short_graph_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (delta : Word → Word)
    (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (c d : ℕ) (hH : ∀ x,(H (delta x)).bits.length ≤ polyBound c d x.length)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  have hh := hG.native_tagged_exists (shortTransformQuery delta B)
    (native_shortTransformQuery delta B hd hB).computableInPolyTime (c+1) (d+1) (by omega)
  convert hh using 1
  funext root
  apply propext
  simp only [shortTransformQuery_code]
  constructor
  · rintro ⟨x,k,he,hbit⟩
    have hp := parseNaturalBitQuery_code x k
    rw [←he] at hp
    have hlen : x.length ≤ root.length := by
      rw [he]
      simp only [naturalBitQuery,List.length_append,length_frame]
      omega
    have hclock : (H (delta x)).bits.length ≤ polyBound (c+1) (d+1) root.length := by
      apply (hH x).trans
      exact Nat.mul_le_mul (Nat.le_succ _) ((Nat.pow_le_pow_left (by omega) d).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    have hv : H (delta x) < 2^polyBound (c+1) (d+1) root.length :=
      Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hclock)
    refine ⟨lowBits _ (H (delta x)),length_lowBits _ _,x,k,hp,?_,?_⟩
    · simpa only [ofBits_eq_lsbValue,lsbValue_lowBits hv,hbits] using hbit
    · simp only [ofBits_eq_lsbValue,lsbValue_lowBits hv]
  · rintro ⟨w,hw,x,k,hp,hbit,hv⟩
    refine ⟨x,k,parseNaturalBitQuery_inverse root x k hp,?_⟩
    rw [←hv,hbits] at hbit
    exact hbit

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma short_graph_native_domain_bounds (H : Word → ℕ) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (hd : ComputableTidilyInPolyTime delta encBits encBits) :
    ∃ a b : ℕ,∀ x,(H (delta x)).bits.length ≤ polyBound a b x.length := by
  obtain ⟨c,d,hlen⟩ := hd.polyBounded_length.exists_le
  have hdelta : ∀ x,(delta x).length ≤ polyBound c d x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨e*(c+1)^f,d*f,?_⟩
  intro x
  apply (hH (delta x)).trans
  simp only [polyBound]
  have hb : (delta x).length+1 ≤ (c+1)*(x.length+1)^d := by
    have hp : 1 ≤ (x.length+1)^d := Nat.one_le_pow _ _ (by omega)
    have hh := hdelta x
    simp only [polyBound] at hh
    nlinarith
  have hp := Nat.pow_le_pow_left hb f
  rw [mul_pow,←pow_mul] at hp
  nlinarith

lemma AtCHLevel.short_graph_native_bit_transform {H F : Word → ℕ} {j : ℕ}
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (e f : ℕ)
    (hH : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (delta : Word → Word) (B : Word × (ℕ × ℕ) → Bool)
    (hd : ComputableTidilyInPolyTime delta encBits encBits)
    (hB : ComputableTidilyInPolyTime B (encPair encBits (encPair encNat encNat)) encBool)
    (hbits : ∀ x k,B (x,(H (delta x),k))=(F x).testBit k) :
    AtCHLevel (j+3) (NaturalBitLanguage F) := by
  obtain ⟨a,b,hbound⟩ := short_graph_native_domain_bounds H e f hH delta hd
  exact hG.short_graph_bit_transform delta B hd hB a b hbound hbits

end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString

lemma AtCHLevel.extended_dyadic_term_bits (K : Word → ℕ) (j e f u v : ℕ)
    (hK : AtCHLevel j (NaturalGraphLanguage K))
    (hshort : ∀ x,(K x).bits.length ≤ polyBound e f x.length)
    (hzero : ∀ z,¬(extendedCRTModulus z).Prime → K (false::z)=0) :
    AtCHLevel (j+3) (NaturalBitLanguage (extendedDyadicTerm K u v)) :=
  hK.short_graph_native_bit_transform e f hshort extendedTermSource (extendedDyadicBit u v)
    native_extendedTermSource (native_extendedDyadicBit u v)
    (extendedDyadicBit_correct K u v (extendedTerm_prime_of_nonprime_default K hzero))

lemma extendedDyadicTerm_carry (K : Word → ℕ) (u v : ℕ) (w i : Word) :
    extendedDyadicTerm K u v (Turing.MultiTapeTM.frame (true::w)++i)=
      if ofBits i=0 then K w else 0 := by
  simp only [extendedDyadicTerm,extendedTermSource,extendedTermContext,extendedTermIndex,
    unframe_frame_append,dropFrame_frame_append,List.headD_cons,List.tail_cons,ite_true]

lemma extendedDyadicSum_carry (K : Word → ℕ) (u v : ℕ) (w : Word) :
    indexedNaturalSum (extendedDyadicTerm K u v) 2 1 (true::w)=K w := by
  classical
  let r := polyBound 2 1 (true::w).length
  let i0 : Fin (2^r) := ⟨0,by positivity⟩
  change (∑ i : Fin (2^r),extendedDyadicTerm K u v
    (Turing.MultiTapeTM.frame (true::w)++lowBits r i.val))=K w
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ i0)]
  · rw [extendedDyadicTerm_carry]
    simp only [ofBits_eq_lsbValue,lsbValue_lowBits i0.isLt,i0,ite_true]
  · intro i hi hne
    rw [extendedDyadicTerm_carry,if_neg]
    intro hz
    have hv : ofBits (lowBits r i.val)=i.val := by
      simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits i.isLt
    apply hne
    apply Fin.ext
    change i.val=0
    omega

lemma AtCHLevel.extended_dyadic_sums (K : Word → ℕ) (j e f u v : ℕ)
    (hK : AtCHLevel j (NaturalGraphLanguage K))
    (hshort : ∀ x,(K x).bits.length ≤ polyBound e f x.length)
    (hzero : ∀ z,¬(extendedCRTModulus z).Prime → K (false::z)=0) :
    AtCHLevel (j+25) (NaturalBitLanguage (indexedNaturalSum (extendedDyadicTerm K u v) 2 1)) := by
  have hterm := AtCHLevel.extended_dyadic_term_bits K j e f u v hK hshort hzero
  have hh := implicit_long_integer_sums_in_ch (extendedDyadicTerm K u v) (j+3) 2 1 hterm
  simpa only [Nat.add_assoc] using hh

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma extendedCRTPrimeModuli_card (B q : ℕ) : (extendedCRTPrimeModuli B q).card ≤ B+2 := by
  unfold extendedCRTPrimeModuli
  split_ifs
  · exact (crtOddPrimeModuli_card_le B).trans (by omega)
  · exact (Finset.card_insert_le _ _).trans (by have hh := crtOddPrimeModuli_card_le B;omega)

lemma extendedCRTPrimeProduct_upper (B q : ℕ) : extendedCRTPrimeProduct B q ≤ 2^((B+q+2)^2) := by
  have hfactor : ∀ p ∈ extendedCRTPrimeModuli B q,p ≤ 2^(B+q+1) := by
    intro p hp
    have hle : p ≤ B+q+1 := by
      rcases (extendedCRTPrimeModuli_mem B q p).mp hp with ⟨_,rfl⟩|hp
      · omega
      · have hh := (crtOddPrimeModuli_mem.mp hp).1;omega
    exact hle.trans Nat.lt_two_pow_self.le
  have hh := Finset.prod_le_pow_card (extendedCRTPrimeModuli B q) (fun p => p) (2^(B+q+1)) hfactor
  apply hh.trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hc := extendedCRTPrimeModuli_card B q
  have hp : (B+q+1)*(extendedCRTPrimeModuli B q).card ≤ (B+q+2)*(B+q+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  simpa only [pow_two] using hp

lemma extendedCRT_padded_precision (B q r : ℕ) :
    2*extendedCRTPrimeProduct B q*(2^r+1) < 2^(4*(B+q+3)^2+r+3) := by
  have hM := extendedCRTPrimeProduct_upper B q
  have hN : 2^r+1 ≤ 2^(r+1) := by
    rw [pow_succ]
    have := Nat.one_le_pow r 2 (by decide)
    omega
  have hup : 2*extendedCRTPrimeProduct B q*(2^r+1) ≤ 2^((B+q+2)^2+r+2) := by
    calc
      _ ≤ 2*2^((B+q+2)^2)*2^(r+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM) hN
      _ = 2^((B+q+2)^2+r+2) := by
        change 2^1*2^((B+q+2)^2)*2^(r+1)=_
        rw [←pow_add,←pow_add]
        congr 1
        omega
  have hs : (B+q+2)^2 ≤ (B+q+3)^2 := Nat.pow_le_pow_left (by omega) 2
  exact hup.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))

end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Cslib.BitString
open scoped BigOperators

def SelectedDecodedData (K F : Word → ℕ) (u v : ℕ) (S : SelectedCRTSet) (Good : Word → Prop) : Prop :=
  ∀ w B q p,Good (extendedDataWord w B q p) → p ∈ S w B q →
    let z := false::extendedDataWord w B q p
    let W := polyBound u v z.length
    crtPackA W (K z)=F w%p ∧ crtPackH W (K z)<p ∧
      (((∏ r ∈ (S w B q).erase p,r)%p)*crtPackH W (K z))%p=1 ∧ 0<K z

lemma selectedCRTSetAt_decode (S : SelectedCRTSet) (w : Word) (B q p : ℕ) :
    selectedCRTSetAt S (extendedDataWord w B q p)=S w B q := by
  have hw : extendedCRTWord (extendedDataWord w B q p)=w := (extendedCRT_decode w B q p).1
  have hB : extendedCRTBound (extendedDataWord w B q p)=B := (extendedCRT_decode w B q p).2.1
  have hq : extendedCRTExtra (extendedDataWord w B q p)=q := (extendedCRT_decode w B q p).2.2.1
  unfold selectedCRTSetAt
  rw [hw,hB,hq]

lemma selectedInverseAt_unique (K F : Word → ℕ) (u v : ℕ) (S : SelectedCRTSet) (Good : Word → Prop)
    (hdata : SelectedDecodedData K F u v S Good) (w₁ w₂ : Word) (B q p : ℕ)
    (he : S w₁ B q=S w₂ B q) (hS : ∀ r ∈ S w₁ B q,r.Prime)
    (h₁ : Good (extendedDataWord w₁ B q p)) (h₂ : Good (extendedDataWord w₂ B q p))
    (hp : p ∈ S w₁ B q) :
    extendedInverseAt K u v w₁ B q p=extendedInverseAt K u v w₂ B q p := by
  have hd₁ := hdata w₁ B q p h₁ hp
  have hd₂ := hdata w₂ B q p h₂ (by rw [←he];exact hp)
  rw [←he] at hd₂
  exact selectedCRT_inverse_unique (S w₁ B q) hS p _ _ (hS p hp) hd₁.2.1 hd₂.2.1 hd₁.2.2.1 hd₂.2.2.1

lemma selectedDyadicSum_formula (K F : Word → ℕ) (u v : ℕ) (S : SelectedCRTSet) (Good : Word → Prop)
    (hdata : SelectedDecodedData K F u v S Good)
    (hzero : ∀ z,extendedCRTModulus z ∉ selectedCRTSetAt S z → K (false::z)=0)
    (w : Word) (B q : ℕ) (hGood : ∀ p ∈ S w B q,Good (extendedDataWord w B q p)) :
    let ctx := false::pairWord w (pairWord B.bits q.bits)
    let r := extendedSumWidth ctx
    let H := extendedSumPrecision ctx
    indexedNaturalSum (extendedDyadicTerm K u v) 2 1 ctx=
      ∑ i : Fin (2^r),if i.val ∈ S w B q then
        ((F w%i.val)*extendedInverseAt K u v w B q i.val)*2^H/i.val else 0 := by
  dsimp only
  unfold indexedNaturalSum
  apply Finset.sum_congr rfl
  intro i _
  have hi : ofBits (lowBits (polyBound 2 1 (false::pairWord w (pairWord B.bits q.bits)).length) i.val)=i.val := by
    simpa only [ofBits_eq_lsbValue] using lsbValue_lowBits i.isLt
  rw [extendedDyadicTerm_code K u v w _ B q i.val hi]
  by_cases hm : i.val ∈ S w B q
  · have hd := hdata w B q i.val (hGood i.val hm) hm
    rw [if_pos hm,if_neg (Nat.ne_of_gt hd.2.2.2),hd.1]
    rfl
  · have hp : extendedCRTModulus (extendedDataWord w B q i.val)=i.val := (extendedCRT_decode w B q i.val).2.2.2
    have hz := hzero (extendedDataWord w B q i.val) (by simpa only [hp,selectedCRTSetAt_decode] using hm)
    rw [if_neg hm,if_pos hz]

lemma selectedCRT_product_le_extended (S : Finset ℕ) (B q : ℕ) (hsub : S ⊆ extendedCRTPrimeModuli B q) :
    (∏ p ∈ S,p) ≤ extendedCRTPrimeProduct B q := by
  apply Finset.prod_le_prod_of_subset_of_one_le' hsub
  intro p hp _
  rcases (extendedCRTPrimeModuli_mem B q p).mp hp with ⟨hq,rfl⟩|hp
  · omega
  · exact (crtOddPrimeModuli_mem.mp hp).2.1.one_lt.le

end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM
open scoped BigOperators

lemma selected_actual_dyadic_comparison (K F : Word → ℕ) (u v : ℕ) (S : SelectedCRTSet) (Good : Word → Prop)
    (hdata : SelectedDecodedData K F u v S Good)
    (hzero : ∀ z,extendedCRTModulus z ∉ selectedCRTSetAt S z → K (false::z)=0)
    (w₁ w₂ : Word) (B q : ℕ) (he : S w₁ B q=S w₂ B q)
    (hS : ∀ p ∈ S w₁ B q,p.Prime) (hsub : S w₁ B q ⊆ extendedCRTPrimeModuli B q)
    (hGood₁ : ∀ p ∈ S w₁ B q,Good (extendedDataWord w₁ B q p))
    (hGood₂ : ∀ p ∈ S w₂ B q,Good (extendedDataWord w₂ B q p))
    (hlen : w₁.length=w₂.length) (hX : F w₁ < ∏ p ∈ S w₁ B q,p) (hY : F w₂ < ∏ p ∈ S w₁ B q,p) :
    let ctx₁ := false::pairWord w₁ (pairWord B.bits q.bits)
    let ctx₂ := false::pairWord w₂ (pairWord B.bits q.bits)
    let N := 2^extendedSumWidth ctx₁
    let H := extendedSumPrecision ctx₁
    let T := indexedNaturalSum (extendedDyadicTerm K u v) 2 1
    F w₁ < F w₂ ↔ (T ctx₁+(N+1))%2^H+(N+1) < (T ctx₂+(N+1))%2^H := by
  let ctx₁ := false::pairWord w₁ (pairWord B.bits q.bits)
  let ctx₂ := false::pairWord w₂ (pairWord B.bits q.bits)
  let r := extendedSumWidth ctx₁
  let N := 2^r
  let H := extendedSumPrecision ctx₁
  let T := indexedNaturalSum (extendedDyadicTerm K u v) 2 1
  change F w₁ < F w₂ ↔ (T ctx₁+(N+1))%2^H+(N+1) < (T ctx₂+(N+1))%2^H
  have hr : extendedSumWidth ctx₂=r := extendedSum_width_same w₂ w₁ B q hlen.symm
  have hH : extendedSumPrecision ctx₂=H := extendedSum_precision_same w₂ w₁ B q hlen.symm
  have hBound : ∀ p ∈ S w₁ B q,p<N := by
    intro p hp
    rcases (extendedCRTPrimeModuli_mem B q p).mp (hsub hp) with hnew|hp
    · rw [hnew.2]
      exact (extendedSum_width_covers w₁ B q).2
    · exact (crtOddPrimeModuli_mem.mp hp).1.trans_lt (extendedSum_width_covers w₁ B q).1
  have hprecision : 2*(∏ p ∈ S w₁ B q,p)*(N+1)<2^H := by
    have hm := selectedCRT_product_le_extended (S w₁ B q) B q hsub
    apply (Nat.mul_le_mul_right (N+1) (Nat.mul_le_mul_left 2 hm)).trans_lt
    simpa only [H,ctx₁,N,r,extendedSumPrecision,(extendedSum_decode w₁ B q).2.1,
      (extendedSum_decode w₁ B q).2.2] using extendedCRT_padded_precision B q (extendedSumWidth ctx₁)
  have hinv : ∀ i : Fin N,i.val ∈ S w₁ B q →
      ((∏ p ∈ (S w₁ B q).erase i.val,p)*extendedInverseAt K u v w₁ B q i.val)%i.val=1%i.val := by
    intro i hm
    have hp := hS i.val hm
    have hd := hdata w₁ B q i.val (hGood₁ i.val hm) hm
    simpa only [extendedInverseAt,Nat.mod_mul_mod,Nat.mod_eq_of_lt hp.one_lt] using hd.2.2.1
  have hs₁ : T ctx₁=∑ i : Fin N,if i.val ∈ S w₁ B q then
      ((F w₁%i.val)*extendedInverseAt K u v w₁ B q i.val)*2^H/i.val else 0 :=
    selectedDyadicSum_formula K F u v S Good hdata hzero w₁ B q hGood₁
  have hs₂ : T ctx₂=∑ i : Fin N,if i.val ∈ S w₁ B q then
      ((F w₂%i.val)*extendedInverseAt K u v w₁ B q i.val)*2^H/i.val else 0 := by
    change indexedNaturalSum (extendedDyadicTerm K u v) 2 1 (false::pairWord w₂ (pairWord B.bits q.bits))=_
    rw [selectedDyadicSum_formula K F u v S Good hdata hzero w₂ B q hGood₂]
    change (∑ i : Fin (2^extendedSumWidth ctx₂),if i.val ∈ S w₂ B q then
      ((F w₂%i.val)*extendedInverseAt K u v w₂ B q i.val)*2^extendedSumPrecision ctx₂/i.val else 0)=_
    rw [hr,hH,←he]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hm : i.val ∈ S w₁ B q
    · rw [if_pos hm,if_pos hm,←selectedInverseAt_unique K F u v S Good hdata w₁ w₂ B q i.val he hS
        (hGood₁ i.val hm) (hGood₂ i.val (by rw [←he];exact hm)) hm]
    · rw [if_neg hm,if_neg hm]
  rw [hs₁,hs₂]
  exact selected_basis_crt_dyadic_comparison (S w₁ B q) N H (F w₁) (F w₂) hS hBound
    (fun i => extendedInverseAt K u v w₁ B q i.val) hinv hX hY hprecision

end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open scoped BigOperators

lemma uniform_selected_crt_comparison_proof (H A U F : Word → ℕ) (S : SelectedCRTSet) (Good Valid : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hSP : ∀ z,Good z → ∀ p ∈ selectedCRTSetAt S z,p.Prime)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hQU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hQP : ComputableTidilyInPolyTime queryActive encBits encBits)
    (hAquery : ∀ z a,taggedOracle (NaturalGraphLanguage H) (queryA (z,a)) ↔ A z=a)
    (hUquery : ∀ z a,taggedOracle (NaturalGraphLanguage H) (queryU (z,a)) ↔ U z=a)
    (hActive : ∀ z,taggedOracle (NaturalGraphLanguage H) (queryActive z) ↔
      (extendedCRTModulus z).Prime ∧ extendedCRTModulus z ∈ selectedCRTSetAt S z)
    (hA : ∀ z,Good z → extendedCRTModulus z ∈ selectedCRTSetAt S z → A z=F (extendedCRTWord z)%extendedCRTModulus z)
    (hU : ∀ z,Good z → extendedCRTModulus z ∈ selectedCRTSetAt S z →
      U z=(∏ p ∈ (selectedCRTSetAt S z).erase (extendedCRTModulus z),p)%extendedCRTModulus z)
    (left right : Word → Word) (B Q : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits) (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hQ : ComputableTidilyInPolyTime Q encBits encNat)
    (hsets : ∀ x,Valid x → S (left x) (B x) (Q x)=S (right x) (B x) (Q x))
    (hsub : ∀ x,Valid x → S (left x) (B x) (Q x) ⊆ extendedCRTPrimeModuli (B x) (Q x))
    (hgood : ∀ x,Valid x → ∀ p ∈ S (left x) (B x) (Q x),
      Good (extendedDataWord (left x) (B x) (Q x) p) ∧ Good (extendedDataWord (right x) (B x) (Q x) p))
    (hlen : ∀ x,Valid x → (left x).length=(right x).length)
    (hX : ∀ x,Valid x → F (left x) < ∏ p ∈ S (left x) (B x) (Q x),p)
    (hY : ∀ x,Valid x → F (right x) < ∏ p ∈ S (left x) (B x) (Q x),p) :
    ∃ L : Language,AtCHLevel (j+94) L ∧
      (∀ x,Valid x → (L (false::x) ↔ F (left x) < F (right x))) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) := by
  obtain ⟨K,u,v,a,b,hKG,hK,hKcarry,hKprime,hKoutside,hfields⟩ := selected_crt_coordinate_oracle
    H A U F S Good j e f hG hshort hSP queryA queryU queryActive hQA hQU hQP hAquery hUquery hActive hA hU
  have hdata : SelectedDecodedData K F u v S Good := by
    intro w B₀ q p hg hp
    let z := extendedDataWord w B₀ q p
    have hw : extendedCRTWord z=w := (extendedCRT_decode w B₀ q p).1
    have hb : extendedCRTBound z=B₀ := (extendedCRT_decode w B₀ q p).2.1
    have hq : extendedCRTExtra z=q := (extendedCRT_decode w B₀ q p).2.2.1
    have hpp : extendedCRTModulus z=p := (extendedCRT_decode w B₀ q p).2.2.2
    have hs : selectedCRTSetAt S z=S w B₀ q := selectedCRTSetAt_decode S w B₀ q p
    have hp' : extendedCRTModulus z ∈ selectedCRTSetAt S z := by rw [hpp,hs];exact hp
    have hh := hfields z hg hp'
    simpa only [hw,hpp,hs] using hh
  let T := indexedNaturalSum (extendedDyadicTerm K u v) 2 1
  have hT : AtCHLevel (j+36) (NaturalBitLanguage T) := by
    simpa only [Nat.add_assoc] using AtCHLevel.extended_dyadic_sums K (j+11) a b u v hKG hK hKprime
  let ctxL := fun x => false::pairWord (left x) (pairWord (B x).bits (Q x).bits)
  let ctxR := fun x => false::pairWord (right x) (pairWord (B x).bits (Q x).bits)
  have hctx (w : Word → Word) (hw : ComputableTidilyInPolyTime w encBits encBits) :
      ComputableTidilyInPolyTime (fun x => false::pairWord (w x) (pairWord (B x).bits (Q x).bits)) encBits encBits := by
    have hpair := bitsAppend ((bitsFrame encBits).comp (natBits.comp hB)) (natBits.comp hQ)
    exact (bitsCons (const false) (bitsAppend ((bitsFrame encBits).comp hw) hpair)).of_enc_eq (fun _ => rfl)
  have hctxL := hctx left hL
  have hctxR := hctx right hR
  let prec := fun x => extendedSumPrecision (ctxL x)
  let offset := fun x => 2^extendedSumWidth (ctxL x)+1
  have hprec : ComputableTidilyInPolyTime prec encBits encNat := native_extendedSumPrecision.comp hctxL
  have hoffset : ComputableTidilyInPolyTime offset encBits encNat :=
    binary_add' (binary_two_pow.comp (native_extendedSumWidth.comp hctxL)) (const 1)
  obtain ⟨L,hLG,hcompare,hcarry⟩ := uniform_dyadic_margin_comparison T (j+36) hT ctxL ctxR prec offset hctxL hctxR hprec hoffset
  refine ⟨L,by simpa only [Nat.add_assoc] using hLG,?_,?_⟩
  · intro x hx
    have hS : ∀ p ∈ S (left x) (B x) (Q x),p.Prime := by
      intro p hp
      have hd := hSP (extendedDataWord (left x) (B x) (Q x) p) (hgood x hx p hp).1
      rw [selectedCRTSetAt_decode] at hd
      exact hd p hp
    have hh := selected_actual_dyadic_comparison K F u v S Good hdata hKoutside (left x) (right x) (B x) (Q x)
      (hsets x hx) hS (hsub x hx) (fun p hp => (hgood x hx p hp).1)
      (fun p hp => (hgood x hx p (by rw [hsets x hx];exact hp)).2) (hlen x hx) (hX x hx) (hY x hx)
    apply (hcompare x).trans
    simpa only [T,ctxL,ctxR,prec,offset] using hh.symm
  · intro q k
    have hkeep : T (true::true::q)=H q := (extendedDyadicSum_carry K u v (true::q)).trans (hKcarry q)
    simpa only [hkeep] using hcarry (true::true::q) k

end APSCounting893.Main
end Component_49

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (H A U F : Word → ℕ) (S : Word → ℕ → ℕ → Finset ℕ) (Good Valid : Word → Prop) (j e f : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage H)) (hshort : ∀ x,(H x).bits.length ≤ polyBound e f x.length)
    (hSP : ∀ z,Good z → ∀ p ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)),p.Prime)
    (queryA queryU : Word × ℕ → Word) (queryActive : Word → Word)
    (hQA : ComputableTidilyInPolyTime queryA (encPair encBits encNat) encBits)
    (hQU : ComputableTidilyInPolyTime queryU (encPair encBits encNat) encBits)
    (hQP : ComputableTidilyInPolyTime queryActive encBits encBits)
    (hAquery : ∀ z a,oracleQueryLanguage (NaturalGraphLanguage H) (queryA (z,a)) ↔ A z=a)
    (hUquery : ∀ z a,oracleQueryLanguage (NaturalGraphLanguage H) (queryU (z,a)) ↔ U z=a)
    (hActive : ∀ z,oracleQueryLanguage (NaturalGraphLanguage H) (queryActive z) ↔
      (extendedQueryModulus z).Prime ∧ extendedQueryModulus z ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)))
    (hA : ∀ z,Good z → extendedQueryModulus z ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)) → A z=F (extendedQueryWord z)%extendedQueryModulus z)
    (hU : ∀ z,Good z → extendedQueryModulus z ∈ (S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z)) →
      U z=(∏ p ∈ ((S (extendedQueryWord z) (extendedQueryBound z) (extendedQueryExtra z))).erase (extendedQueryModulus z),p)%extendedQueryModulus z)
    (left right : Word → Word) (B Q : Word → ℕ)
    (hL : ComputableTidilyInPolyTime left encBits encBits) (hR : ComputableTidilyInPolyTime right encBits encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat) (hQ : ComputableTidilyInPolyTime Q encBits encNat)
    (hsets : ∀ x,Valid x → S (left x) (B x) (Q x)=S (right x) (B x) (Q x))
    (hsub : ∀ x,Valid x → S (left x) (B x) (Q x) ⊆ extendedCRTPrimeModuli (B x) (Q x))
    (hgood : ∀ x,Valid x → ∀ p ∈ S (left x) (B x) (Q x),
      Good (extendedQueryDataWord (left x) (B x) (Q x) p) ∧ Good (extendedQueryDataWord (right x) (B x) (Q x) p))
    (hlen : ∀ x,Valid x → (left x).length=(right x).length)
    (hX : ∀ x,Valid x → F (left x) < ∏ p ∈ S (left x) (B x) (Q x),p)
    (hY : ∀ x,Valid x → F (right x) < ∏ p ∈ S (left x) (B x) (Q x),p) :
    ∃ L : Language,AtCHLevel (j+94) L ∧
      (∀ x,Valid x → (L (false::x) ↔ F (left x) < F (right x))) ∧
      (∀ q k,L (true::naturalBitQuery (true::true::true::true::true::true::q) k) ↔ (H q).testBit k=true) := by
  exact uniform_selected_crt_comparison_proof H A U F S Good Valid j e f hG hshort hSP queryA queryU queryActive hQA hQU hQP hAquery hUquery hActive hA hU left right B Q hL hR hB hQ hsets hsub hgood hlen hX hY
