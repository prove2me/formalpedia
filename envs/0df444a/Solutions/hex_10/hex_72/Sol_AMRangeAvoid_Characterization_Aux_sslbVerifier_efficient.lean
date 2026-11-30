-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Aux.sslbVerifier_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:35:55.626795+00:00
-- url     : https://prove2.me/submissions/3a9ae296-4f28-46e0-8138-2da93d4b3b90

import Definitions.hex_e9.hex_d8.Def_AMRangeAvoid_Characterization_Protocol
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib.Computability.TuringMachine.Computable
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_2b.hex_08.Thm_Turing_TM2ComputableInPolyTime_tee
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString




/-! Owner: fork TOOLS. Clib-level polynomial time of the mission's framing primitives,
and the bridge from Clib to the mission's `PolyTime` (Mathlib TM2). STATEMENTS ARE FIXED. -/

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem polyTime_of_tidy {f : Bits → Bits} (h : ComputableTidilyInPolyTime f encBits encBits) :
    PolyTime f :=
  Turing.MultiTapeTM.computableInPolyTime_to_tm2
    (computableInPolyTime_iff_computableTidilyInPolyTime.mpr h)

theorem polyTime_comp {f g : Bits → Bits} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime (fun x => g (f x)) :=
  Turing.TM2ComputableInPolyTime.comp_of_polytime hf.some hg.some

theorem polyTime_tee {f : Bits → Bits} (hf : PolyTime f) : PolyTime (fun x => x ++ f x) := by
  obtain ⟨h⟩ := Turing.TM2ComputableInPolyTime.tee hf.some
  exact ⟨{ h with outputsFun := fun a => h.outputsFun a }⟩

def TOOLS_readUnaryImpl (b : Bits) : Option (ℕ × Bits) :=
  if decide (b.idxOf false < b.length) then some (b.idxOf false, b.drop (b.idxOf false + 1)) else none

theorem TOOLS_readUnary_eq (b : Bits) : readUnary b = TOOLS_readUnaryImpl b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    cases a
    · simp [readUnary, TOOLS_readUnaryImpl]
    · simp only [readUnary, ih, TOOLS_readUnaryImpl]
      by_cases h : b.idxOf false < b.length
      · simp [h]
      · simp [h]

theorem readUnary_ptime :
    ComputableTidilyInPolyTime readUnary encBits (encOption (encPair encUnary encBits)) := by
  have : readUnary = TOOLS_readUnaryImpl := funext TOOLS_readUnary_eq
  rw [this]
  unfold TOOLS_readUnaryImpl
  have hl : ComputableTidilyInPolyTime (fun b : Bits => b) encBits (encList encBool) := bitsToList
  have hi : ComputableTidilyInPolyTime (fun b : Bits => b.idxOf false) encBits encUnary :=
    idxOfWithInput hl (const false)
  refine ite' (unary_lt' hi length_bits) ?_ (const none)
  refine (optionSome _).comp (hi.prod ?_)
  refine bitsDropWithInput id' ?_
  exact ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hi


theorem frame_ptime : ComputableTidilyInPolyTime frame encBits encBits := by
  unfold frame
  refine bitsAppend (bitsAppend ((bitsReplicate true).comp length_bits) (const [false])) id'

def TOOLS_readFrameImpl (b : Bits) : Option (Bits × Bits) :=
  (readUnary b).elim none (fun p => if decide (p.1 ≤ p.2.length) then some (p.2.take p.1, p.2.drop p.1) else none)

theorem TOOLS_readFrame_eq (b : Bits) : readFrame b = TOOLS_readFrameImpl b := by
  unfold readFrame TOOLS_readFrameImpl
  rcases readUnary b with _ | ⟨n, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : n ≤ rest.length <;> simp [h]

theorem readFrame_ptime :
    ComputableTidilyInPolyTime readFrame encBits (encOption (encPair encBits encBits)) := by
  have : readFrame = TOOLS_readFrameImpl := funext TOOLS_readFrame_eq
  rw [this]
  unfold TOOLS_readFrameImpl
  refine optionElimWithInput readUnary_ptime (const none) ?_
  have hn : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => p.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := (snd _ _).snd'
  refine ite' (unary_le' hn (length_bits.comp hr)) ?_ (const none)
  exact (optionSome _).comp ((bitsTakeWithInput hr hn).prod (bitsDropWithInput hr hn))

def TOOLS_readFramesStep (k : ℕ) (p : Bits × (Bits × Bits)) : Option (List Bits × Bits) :=
  (readFrames k p.2.2).elim none (fun q => some (p.2.1 :: q.1, q.2))

theorem TOOLS_readFrames_succ_eq (k : ℕ) (b : Bits) :
    readFrames (k + 1) b = (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) := by
  simp only [readFrames, TOOLS_readFramesStep]
  rcases readFrame b with _ | ⟨a, rest⟩
  · rfl
  · simp only [Option.elim_some]
    cases h : readFrames k rest <;> simp [h]

theorem readFrames_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (readFrames k) encBits
      (encOption (encPair (encList encBits) encBits)) := by
  induction k with
  | zero =>
    have : readFrames 0 = fun b => some ([], b) := funext fun _ => rfl
    rw [this]
    exact (optionSome _).comp ((const []).prod id')
  | succ k ih =>
    have : readFrames (k + 1) = fun b => (readFrame b).elim none (fun p => TOOLS_readFramesStep k (b, p)) :=
      funext (TOOLS_readFrames_succ_eq k)
    rw [this]
    refine optionElimWithInput readFrame_ptime (const none) ?_
    unfold TOOLS_readFramesStep
    have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
        (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
    refine optionElimWithInput (ih.comp hr) (const none) ?_
    have ha : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.1.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (fst _ _).snd'.fst'
    have has : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.1)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        (encList encBits) := (snd _ _).fst'
    have ht : ComputableTidilyInPolyTime
        (fun p : (Bits × (Bits × Bits)) × (List Bits × Bits) => p.2.2)
        (encPair (encPair encBits (encPair encBits encBits)) (encPair (encList encBits) encBits))
        encBits := (snd _ _).snd'
    exact (optionSome _).comp ((cons' ha has).prod ht)

theorem tupleCode_ptime : ComputableTidilyInPolyTime tupleCode (encList encBits) encBits := by
  unfold tupleCode
  exact bitsFlatten (map frame_ptime)

theorem natCode_ptime : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  exact frame_ptime.comp natBits

theorem TOOLS_bitsNat_eq_ofBits (b : Bits) : bitsNat b = ofBits b := by
  induction b with
  | nil => rfl
  | cons a b ih =>
    simp only [bitsNat, ofBits, List.foldr_cons] at *
    rw [ih]; cases a <;> simp [Nat.bit] <;> omega

theorem bitsNat_ptime : ComputableTidilyInPolyTime bitsNat encBits encNat := by
  have : bitsNat = ofBits := funext TOOLS_bitsNat_eq_ofBits
  rw [this]; exact bitsToNat

def TOOLS_readNatImpl (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if decide ((bitsNat p.1).bits = p.1) then some (bitsNat p.1, p.2) else none)

theorem TOOLS_readNat_eq (b : Bits) : readNat b = TOOLS_readNatImpl b := by
  unfold readNat TOOLS_readNatImpl
  rcases readFrame b with _ | ⟨pl, rest⟩
  · rfl
  · simp only [Option.elim_some]
    by_cases h : (bitsNat pl).bits = pl <;> simp [h]

theorem readNat_ptime :
    ComputableTidilyInPolyTime readNat encBits (encOption (encPair encNat encBits)) := by
  have : readNat = TOOLS_readNatImpl := funext TOOLS_readNat_eq
  rw [this]
  unfold TOOLS_readNatImpl
  refine optionElimWithInput readFrame_ptime (const none) ?_
  have hp : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).fst'
  have hr : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.2)
      (encPair encBits (encPair encBits encBits)) encBits := (snd _ _).snd'
  have hn := bitsNat_ptime.comp hp
  refine ite' (decide_eq' (natBits.comp hn) hp) ?_ (const none)
  exact (optionSome _).comp (hn.prod hr)

end AMRangeAvoid.Characterization.Clib



/-! FIXED definitions (do not edit): Clib encodings of gates, circuits and SSLB instances.
Circuit arity is encoded in UNARY (so `Circuit.code` is polynomial). -/

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

def gateTriple : Gate → ℕ × ℕ × ℕ
  | .const b => (0, b.toNat, 0)
  | .input i => (1, i, 0)
  | .neg i => (2, i, 0)
  | .conj i j => (3, i, j)
  | .disj i j => (4, i, j)

/-- Total inverse of `gateTriple` (junk tags map to `.const false`). -/
def gateOfTriple : ℕ × ℕ × ℕ → Gate
  | (0, b, _) => .const (b == 1)
  | (1, i, _) => .input i
  | (2, i, _) => .neg i
  | (3, i, j) => .conj i j
  | (4, i, j) => .disj i j
  | _ => .const false

theorem gateOfTriple_gateTriple (g : Gate) : gateOfTriple (gateTriple g) = g := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem gateTriple_injective : Function.Injective gateTriple :=
  fun a b h => by rw [← gateOfTriple_gateTriple a, h, gateOfTriple_gateTriple]

def encGate : Gate ↪ List Bool :=
  ⟨fun g => encPair encNat (encPair encNat encNat) (gateTriple g),
    fun _ _ h => gateTriple_injective ((encPair encNat (encPair encNat encNat)).injective h)⟩

def circTriple (C : Circuit) : ℕ × List Gate × List ℕ := (C.inputs, C.gates, C.outputs)

theorem circTriple_injective : Function.Injective circTriple := by
  intro a b h
  cases a; cases b
  simp only [circTriple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2; subst h3; rfl

abbrev encCircTriple : ℕ × List Gate × List ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encGate) (encList encNat))

def encCircuit : Circuit ↪ List Bool :=
  ⟨fun C => encCircTriple (circTriple C),
    fun _ _ h => circTriple_injective (encCircTriple.injective h)⟩

def sslbTuple (I : SSLBInstance) : ℕ × ℕ × ℕ × Circuit × Circuit :=
  (I.n, I.witness, I.threshold, I.membership, I.cover)

theorem sslbTuple_injective : Function.Injective sslbTuple := by
  intro a b h
  cases a; cases b
  simp only [sslbTuple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  subst h1; subst h2; subst h3; subst h4; subst h5; rfl

abbrev encSSLBTuple : ℕ × ℕ × ℕ × Circuit × Circuit ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encCircuit encCircuit)))

def encSSLB : SSLBInstance ↪ List Bool :=
  ⟨fun I => encSSLBTuple (sslbTuple I),
    fun _ _ h => sslbTuple_injective (encSSLBTuple.injective h)⟩

end AMRangeAvoid.Characterization.Clib



namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

theorem A_gateTriple_ptime : ComputableTidilyInPolyTime gateTriple encGate encNat3 :=
  of_eq fun _ => rfl

def gateNorm (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if t.1 = 0 then (0, if t.2.1 = 1 then 1 else 0, 0)
  else if t.1 = 1 then (1, t.2.1, 0)
  else if t.1 = 2 then (2, t.2.1, 0)
  else if t.1 = 3 then (3, t.2.1, t.2.2)
  else if t.1 = 4 then (4, t.2.1, t.2.2)
  else (0, 0, 0)

theorem gateTriple_gateOfTriple (t : ℕ × ℕ × ℕ) : gateTriple (gateOfTriple t) = gateNorm t := by
  obtain ⟨a, b, c⟩ := t
  rcases a with _ | _ | _ | _ | _ | a
  · by_cases hb : b = 1
    · subst hb; rfl
    · simp [gateOfTriple, gateTriple, gateNorm, hb]
  all_goals rfl

theorem gateNorm_ptime : ComputableTidilyInPolyTime gateNorm encNat3 encNat3 := by
  unfold gateNorm
  fun_prop

theorem A_gateOfTriple_ptime : ComputableTidilyInPolyTime gateOfTriple encNat3 encGate :=
  gateNorm_ptime.of_enc_eq fun t => by
    show encNat3 (gateTriple (gateOfTriple t)) = encNat3 (gateNorm t)
    rw [gateTriple_gateOfTriple]

theorem A_circTriple_ptime : ComputableTidilyInPolyTime circTriple encCircuit encCircTriple :=
  of_eq fun _ => rfl
theorem A_circMk_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2)
      encCircTriple encCircuit := of_eq fun _ => rfl
theorem A_sslbTuple_ptime : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple :=
  of_eq fun _ => rfl
theorem A_sslbMk_ptime :
    ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ × Circuit × Circuit => SSLBInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encSSLBTuple encSSLB := of_eq fun _ => rfl

end AMRangeAvoid.Characterization.Aux.CODEC



namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem B_inputs {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).inputs) encIn encUnary :=
  ((fst _ _).comp A_circTriple_ptime).comp hf
theorem B_gates {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).gates) encIn (encList encGate) :=
  (((fst _ _).comp (snd _ _)).comp A_circTriple_ptime).comp hf
theorem B_outputs {f : γ → Circuit} (hf : ComputableTidilyInPolyTime f encIn encCircuit) :
    ComputableTidilyInPolyTime (fun x => (f x).outputs) encIn (encList encNat) :=
  (((snd _ _).comp (snd _ _)).comp A_circTriple_ptime).comp hf
theorem B_triple {f : γ → Gate} (hf : ComputableTidilyInPolyTime f encIn encGate) :
    ComputableTidilyInPolyTime (fun x => gateTriple (f x)) encIn encNat3 :=
  A_gateTriple_ptime.comp hf

theorem B_ifTag {β : Type} {encB : β ↪ List Bool} (k : ℕ) {t : γ → ℕ} {yes no : γ → β}
    (ht : ComputableTidilyInPolyTime t encIn encNat)
    (hy : ComputableTidilyInPolyTime yes encIn encB) (hn : ComputableTidilyInPolyTime no encIn encB) :
    ComputableTidilyInPolyTime (fun x => if t x = k then yes x else no x) encIn encB :=
  ite_decide (decide_eq' (encB := encNat) ht (const k)) hy hn

theorem B_lt_bu {left right : γ → ℕ} (hl : ComputableTidilyInPolyTime left encIn encNat)
    (hr : ComputableTidilyInPolyTime right encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => decide (left x < right x)) encIn encBool :=
  binary_lt' hl (unary_to_binary.comp hr)

/-! ### validity -/

def gateValidT (inputs earlier : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  if t.1 = 0 then true
  else if t.1 = 1 then decide (t.2.1 < inputs)
  else if t.1 = 2 then decide (t.2.1 < earlier)
  else (decide (t.2.1 < earlier) && decide (t.2.2 < earlier))

theorem gateValidT_eq (inputs earlier : ℕ) (g : Gate) :
    gateValidT inputs earlier (gateTriple g) = g.valid inputs earlier := by
  cases g <;> simp only [gateValidT, gateTriple, Gate.valid] <;> (try simp) <;> rfl

theorem gateValidT_ptime :
    ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => gateValidT p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encNat3) encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (fst _ _).comp (snd _ _)
  have ha : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encPair encUnary encUnary) encNat3) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hi : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.1)
      (encPair (encPair encUnary encUnary) encNat3) encUnary := (fst _ _).comp (fst _ _)
  have he : ComputableTidilyInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => p.1.2)
      (encPair (encPair encUnary encUnary) encNat3) encUnary := (snd _ _).comp (fst _ _)
  have h1 := B_lt_bu ha hi
  have h2 := B_lt_bu ha he
  have h3 := B_lt_bu hb he
  exact B_ifTag 0 ht (const true) (B_ifTag 1 ht h1 (B_ifTag 2 ht h2 (bool_and' h2 h3)))

theorem B_circuitValid_ptime : ComputableTidilyInPolyTime Circuit.valid encCircuit encBool := by
  have hv : Circuit.valid = fun C =>
      (C.gates.zipIdx.all (fun gi => gateValidT C.inputs gi.2 (gateTriple gi.1))) &&
        C.outputs.all (fun j => decide (j < C.gates.length)) := by
    funext C; simp only [Circuit.valid, gateValidT_eq]
  rw [hv]
  have hz : ComputableTidilyInPolyTime (fun C : Circuit => C.gates.zipIdx) encCircuit
      (encList (encPair encGate encUnary)) := (zipIdx encGate).comp (B_gates id')
  have ht : ComputableTidilyInPolyTime
      (fun p : Circuit × (Gate × ℕ) => gateValidT p.1.inputs p.2.2 (gateTriple p.2.1))
      (encPair encCircuit (encPair encGate encUnary)) encBool :=
    gateValidT_ptime.comp (((B_inputs (fst _ _)).prod ((snd _ _).comp (snd _ _))).prod
      (B_triple ((fst _ _).comp (snd _ _))))
  have ho : ComputableTidilyInPolyTime
      (fun p : Circuit × ℕ => decide (p.2 < p.1.gates.length))
      (encPair encCircuit encNat) encBool :=
    B_lt_bu (snd _ _) ((length_list encGate).comp (B_gates (fst _ _)))
  have := bool_and' (allWithInput (test := fun C gi => gateValidT C.inputs gi.2 (gateTriple gi.1)) hz ht)
    (allWithInput (test := fun C j => decide (j < C.gates.length)) (B_outputs id') ho)
  exact this

/-! ### evaluation -/

def gateEvalT (x vs : Bits) (t : ℕ × ℕ × ℕ) : Bool :=
  if t.1 = 0 then decide (t.2.1 = 1)
  else if t.1 = 1 then x.getD t.2.1 false
  else if t.1 = 2 then !(vs.getD t.2.1 false)
  else if t.1 = 3 then (vs.getD t.2.1 false && vs.getD t.2.2 false)
  else (vs.getD t.2.1 false || vs.getD t.2.2 false)

theorem gateEvalT_eq (x vs : Bits) (g : Gate) : gateEvalT x vs (gateTriple g) = g.eval x vs := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem B_getD {l : γ → Bits} {i : γ → ℕ} (hl : ComputableTidilyInPolyTime l encIn encBits)
    (hi : ComputableTidilyInPolyTime i encIn encNat) :
    ComputableTidilyInPolyTime (fun x => (l x).getD (i x) false) encIn encBool :=
  listGetD_binary (encA := encBool) (encL := encBits) false hl hi

theorem gateEvalT_ptime :
    ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => gateEvalT p.1.1 p.1.2 p.2)
      (encPair (encPair encBits encBits) encNat3) encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.1)
      (encPair (encPair encBits encBits) encNat3) encNat := (fst _ _).comp (snd _ _)
  have ha : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.2.1)
      (encPair (encPair encBits encBits) encNat3) encNat := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hb : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.2.2.2)
      (encPair (encPair encBits encBits) encNat3) encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hx : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.1.1)
      (encPair (encPair encBits encBits) encNat3) encBits := (fst _ _).comp (fst _ _)
  have hv : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => p.1.2)
      (encPair (encPair encBits encBits) encNat3) encBits := (snd _ _).comp (fst _ _)
  have h0 : ComputableTidilyInPolyTime (fun p : (Bits × Bits) × (ℕ × ℕ × ℕ) => decide (p.2.2.1 = 1))
      (encPair (encPair encBits encBits) encNat3) encBool := decide_eq' (encB := encNat) ha (const 1)
  have a1 := B_getD hx ha
  have a2 := B_getD hv ha
  have a3 := B_getD hv hb
  exact B_ifTag 0 ht h0 (B_ifTag 1 ht a1 (B_ifTag 2 ht (bool_not.comp a2)
    (B_ifTag 3 ht (bool_and' a2 a3) (bool_or.comp (a2.prod a3)))))

theorem foldl_values_length (x : Bits) (gs : List Gate) (acc : Bits) :
    (gs.foldl (fun vs g => vs ++ [g.eval x vs]) acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g gs ih => simp [ih]; omega

theorem B_values_ptime : ComputableTidilyInPolyTime
    (fun p : Circuit × Bits => p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) [])
    (encPair encCircuit encBits) encBits := by
  have hstep : ComputableTidilyInPolyTime
      (fun q : (Bits × Bits) × Gate => q.1.2 ++ [gateEvalT q.1.1 q.1.2 (gateTriple q.2)])
      (encPair (encPair encBits encBits) encGate) encBits := by
    have := gateEvalT_ptime.comp ((fst (encPair encBits encBits) encGate).prod
      (B_triple (snd (encPair encBits encBits) encGate)))
    fun_prop
  have h := foldlWith (encA := encGate) (encL := encList encGate) (encB := encBits)
    (par := fun p : Circuit × Bits => p.2) (list := fun p => p.1.gates) (init := fun _ => [])
    (step := fun x vs g => vs ++ [gateEvalT x vs (gateTriple g)])
    (snd _ _) (B_gates (fst _ _)) (const []) hstep (B := fun p => (encPair encCircuit encBits p).length)
    PolyBounded.self ?_
  · simpa only [gateEvalT_eq] using h
  · intro p i hi
    simp only [gateEvalT_eq, encBits_apply]
    rw [foldl_values_length]
    simp only [List.length_nil, List.length_take, zero_add]
    have : p.1.gates.length ≤ (encCircuit p.1).length := by
      have := SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) p.1.gates
      simp only [encCircuit, circTriple, Function.Embedding.coeFn_mk, encPair_apply,
        List.length_append, length_frame] at this ⊢
      omega
    simp only [encPair_apply, List.length_append, length_frame]
    omega

theorem B_circuitEval_ptime :
    ComputableTidilyInPolyTime (fun p : Circuit × Bits => p.1.eval p.2)
      (encPair encCircuit encBits) encBits := by
  have hv := B_values_ptime
  have : (fun p : Circuit × Bits => p.1.eval p.2) = fun p =>
      p.1.outputs.map (fun j => (p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) []).getD j false) := by
    funext p; rfl
  rw [this]
  have hb : ComputableTidilyInPolyTime
      (fun q : (Circuit × Bits) × ℕ =>
        (q.1.1.gates.foldl (fun vs g => vs ++ [g.eval q.1.2 vs]) []).getD q.2 false)
      (encPair (encPair encCircuit encBits) encNat) encBool :=
    B_getD (hv.comp (fst _ _)) (snd _ _)
  have := mapWithInput (f := fun (p : Circuit × Bits) j =>
      (p.1.gates.foldl (fun vs g => vs ++ [g.eval p.2 vs]) []).getD j false)
    (B_outputs (fst encCircuit encBits)) hb
  exact listToBits.comp this


/-! ### codes -/

def gateCodeT (t : ℕ × ℕ × ℕ) : Bits :=
  if t.1 = 0 then natCode 0 ++ [decide (t.2.1 = 1)]
  else if t.1 = 1 then natCode 1 ++ natCode t.2.1
  else if t.1 = 2 then natCode 2 ++ natCode t.2.1
  else natCode t.1 ++ natCode t.2.1 ++ natCode t.2.2

theorem gateCodeT_eq (g : Gate) : gateCodeT (gateTriple g) = g.code := by
  cases g with
  | const b => cases b <;> rfl
  | _ => rfl

theorem gateCodeT_ptime : ComputableTidilyInPolyTime gateCodeT encNat3 encBits := by
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encNat3 encNat := fst _ _
  have ha : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encNat3 encNat :=
    (fst _ _).comp (snd _ _)
  have hb : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encNat3 encNat :=
    (snd _ _).comp (snd _ _)
  have na := natCode_ptime.comp ha
  have nb := natCode_ptime.comp hb
  have nt := natCode_ptime.comp ht
  have h0 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × ℕ => natCode 0 ++ [decide (p.2.1 = 1)])
      encNat3 encBits :=
    bitsAppend (const _) (bitsCons (decide_eq' (encB := encNat) ha (const 1)) (const []))
  exact B_ifTag 0 ht h0 (B_ifTag 1 ht (bitsAppend (const _) na)
    (B_ifTag 2 ht (bitsAppend (const _) na) (bitsAppend (bitsAppend nt na) nb)))

theorem B_gateCode_ptime : ComputableTidilyInPolyTime Gate.code encGate encBits := by
  have e : (fun g => gateCodeT (gateTriple g)) = Gate.code := funext gateCodeT_eq
  rw [← e]
  exact gateCodeT_ptime.comp A_gateTriple_ptime

theorem B_circuitCode_ptime : ComputableTidilyInPolyTime Circuit.code encCircuit encBits := by
  have h1 : ComputableTidilyInPolyTime (fun C : Circuit => frame (List.replicate C.inputs false))
      encCircuit encBits := frame_ptime.comp ((bitsReplicate false).comp (B_inputs id'))
  have h2 : ComputableTidilyInPolyTime (fun C : Circuit => natCode C.gates.length)
      encCircuit encBits :=
    natCode_ptime.comp (unary_to_binary.comp ((length_list encGate).comp (B_gates id')))
  have h3 : ComputableTidilyInPolyTime (fun C : Circuit => (C.gates.map Gate.code).flatten)
      encCircuit encBits := bitsFlatten ((map B_gateCode_ptime).comp (B_gates id'))
  have h4 : ComputableTidilyInPolyTime (fun C : Circuit => natCode C.outputs.length)
      encCircuit encBits :=
    natCode_ptime.comp (unary_to_binary.comp ((length_list encNat).comp (B_outputs id')))
  have h5 : ComputableTidilyInPolyTime (fun C : Circuit => (C.outputs.map natCode).flatten)
      encCircuit encBits := bitsFlatten ((map natCode_ptime).comp (B_outputs id'))
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend h1 h2) h3) h4) h5

theorem B_encCircuit_length_ge_inputs (C : Circuit) : C.inputs ≤ (encCircuit C).length := by
  simp only [encCircuit, circTriple, Function.Embedding.coeFn_mk, encPair_apply,
    List.length_append, length_frame, encUnary_apply, List.length_replicate]
  omega

end AMRangeAvoid.Characterization.Aux.CODEC



namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-- Generic "read `n` items" loop, same shape as the mission's `readGates`/`readNats`. -/
def readManyG {α : Type} (rd : Bits → Option (α × Bits)) : ℕ → Bits → Option (List α × Bits)
  | 0, b => some ([], b)
  | n + 1, b => do
    let (a, rest) ← rd b
    let (as, tail) ← readManyG rd n rest
    pure (a :: as, tail)

def stepRM {α : Type} (rd : Bits → Option (α × Bits)) (o : Option (List α × Bits × ℕ)) :
    Option (List α × Bits × ℕ) :=
  o.elim none (fun s => if s.2.2 = 0 then some s else
    (rd s.2.1).elim none (fun p => some (s.1 ++ [p.1], p.2, s.2.2 - 1)))

theorem stepRM_none {α : Type} (rd : Bits → Option (α × Bits)) (f : ℕ) :
    (stepRM rd)^[f] none = none := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply]; exact ih

theorem stepRM_iter {α : Type} (rd : Bits → Option (α × Bits)) :
    ∀ (m f : ℕ) (acc : List α) (r : Bits), m ≤ f →
      (stepRM rd)^[f] (some (acc, r, m)) =
        (readManyG rd m r).map (fun q => (acc ++ q.1, q.2, 0)) := by
  intro m
  induction m with
  | zero =>
    intro f acc r _
    have : ∀ g : ℕ, (stepRM rd)^[g] (some (acc, r, 0)) = some (acc, r, 0) := by
      intro g
      induction g with
      | zero => rfl
      | succ g ih => rw [Function.iterate_succ_apply]; simpa [stepRM] using ih
    rw [this]; simp [readManyG]
  | succ m ih =>
    intro f acc r hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [stepRM, Option.elim, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    rcases h : rd r with _ | ⟨a, r'⟩
    · simp [stepRM_none, readManyG, h]
    · simp only
      rw [ih f _ _ (by omega)]
      simp only [readManyG, h, Option.bind_eq_bind, Option.bind_some]
      rcases readManyG rd m r' with _ | ⟨as, t⟩ <;> simp

theorem readManyG_consume {α : Type} (rd : Bits → Option (α × Bits))
    (hrd : ∀ b a r, rd b = some (a, r) → r.length < b.length) :
    ∀ n b as t, readManyG rd n b = some (as, t) → n + t.length ≤ b.length := by
  intro n
  induction n with
  | zero => intro b as t h; simp [readManyG] at h; obtain ⟨-, rfl⟩ := h; simp
  | succ n ih =>
    intro b as t h
    simp only [readManyG, Option.bind_eq_bind] at h
    rcases h1 : rd b with _ | ⟨a, r⟩
    · simp [h1] at h
    · simp only [h1, Option.bind_some] at h
      rcases h2 : readManyG rd n r with _ | ⟨as', t'⟩
      · simp [h2] at h
      · simp only [h2, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := ih r as' t' h2
        have := hrd b a r h1
        omega

def readManyImpl {α : Type} (rd : Bits → Option (α × Bits)) (p : ℕ × Bits) :
    Option (List α × Bits) :=
  if p.1 ≤ p.2.length then
    ((stepRM rd)^[p.2.length] (some ([], p.2, p.1))).map (fun s => (s.1, s.2.1))
  else none

theorem readManyImpl_eq {α : Type} (rd : Bits → Option (α × Bits))
    (hrd : ∀ b a r, rd b = some (a, r) → r.length < b.length) (p : ℕ × Bits) :
    readManyImpl rd p = readManyG rd p.1 p.2 := by
  unfold readManyImpl
  split_ifs with h
  · rw [stepRM_iter rd _ _ _ _ h]
    rcases readManyG rd p.1 p.2 with _ | ⟨as, t⟩ <;> simp
  · rcases h' : readManyG rd p.1 p.2 with _ | ⟨as, t⟩
    · rfl
    · have := readManyG_consume rd hrd _ _ _ _ h'; omega

theorem readManyG_ptime {α : Type} {encA : α ↪ List Bool} (rd : Bits → Option (α × Bits))
    (hrd : ComputableTidilyInPolyTime rd encBits (encOption (encPair encA encBits)))
    (c : ℕ)
    (hsz : ∀ b a r, rd b = some (a, r) → r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encA a)).length + c * r.length ≤ c * b.length) :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readManyG rd p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encA) encBits)) := by
  have hcons : ∀ b a r, rd b = some (a, r) → r.length < b.length := fun b a r h => (hsz b a r h).1
  have heq : (fun p : ℕ × Bits => readManyG rd p.1 p.2) = readManyImpl rd := by
    funext p; rw [readManyImpl_eq rd hcons]
  rw [heq]
  -- the step
  have hstep : ComputableTidilyInPolyTime (stepRM rd)
      (encOption (encPair (encList encA) (encPair encBits encNat)))
      (encOption (encPair (encList encA) (encPair encBits encNat))) := by
    unfold stepRM
    apply optionElimWithInput id' (const none)
    have hrd' : ComputableTidilyInPolyTime
        (fun q : Option (List α × Bits × ℕ) × (List α × Bits × ℕ) => rd q.2.2.1)
        (encPair (encOption (encPair (encList encA) (encPair encBits encNat)))
          (encPair (encList encA) (encPair encBits encNat)))
        (encOption (encPair encA encBits)) := hrd.comp (by fun_prop)
    refine ite_decide (decide_eq' (encB := encNat) (by fun_prop) (const 0)) (by fun_prop) ?_
    apply optionElimWithInput hrd' (const none)
    fun_prop
  unfold readManyImpl
  have hlenB : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2.length)
      (encPair encNat encBits) encUnary := by fun_prop
  have hlenN : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2.length)
      (encPair encNat encBits) encNat := unary_to_binary.comp hlenB
  have hinit : ComputableTidilyInPolyTime (fun p : ℕ × Bits => some (([] : List α), p.2, p.1))
      (encPair encNat encBits) (encOption (encPair (encList encA) (encPair encBits encNat))) := by
    fun_prop
  have hit := (iterate_spec (encIn := encPair encNat encBits) hlenB hinit hstep
    (fun x _ s => s = none ∨ ∃ acc r m, s = some (acc, r, m) ∧ m ≤ x.1 ∧
      (encList encA acc).length + c * r.length ≤ c * x.2.length ∧ r.length ≤ x.2.length)
    (fun x => Or.inr ⟨[], x.2, x.1, rfl, le_rfl, by simp, le_rfl⟩) ?_
    (size := fun x => (2 * c + 4) * ((encPair encNat encBits x).length + 1))
    (PolyBounded.of_forall_le (2 * c + 4) 1 (fun x => by simp)) ?_).1
  · have hmap : ComputableTidilyInPolyTime
        (fun x : ℕ × Bits => ((stepRM rd)^[x.2.length] (some ([], x.2, x.1))).elim none
          (fun s => some (s.1, s.2.1)))
        (encPair encNat encBits) (encOption (encPair (encList encA) encBits)) := by
      apply optionElimWithInput hit (const none)
      fun_prop
    have hcond : ComputableTidilyInPolyTime (fun x : ℕ × Bits => decide (x.1 ≤ x.2.length))
        (encPair encNat encBits) encBool := binary_le' (by fun_prop) hlenN
    have := ite_decide hcond hmap (const none)
    convert this using 2 with x
    split_ifs
    · rcases (stepRM rd)^[x.2.length] (some ([], x.2, x.1)) <;> rfl
    · rfl
  · intro x i s _ hs
    rcases hs with rfl | ⟨acc, r, m, rfl, hm, hlen, hr⟩
    · left; rfl
    · simp only [stepRM, Option.elim]
      split_ifs with h0
      · exact Or.inr ⟨acc, r, m, rfl, hm, hlen, hr⟩
      · rcases h : rd r with _ | ⟨a, r'⟩
        · left; rfl
        · right
          obtain ⟨h1, h2⟩ := hsz r a r' h
          refine ⟨acc ++ [a], r', m - 1, rfl, by omega, ?_, by omega⟩
          rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]
          have : c * r'.length ≤ c * r.length := Nat.mul_le_mul_left c h1.le
          omega
  · intro x i s _ hs
    rcases hs with rfl | ⟨acc, r, m, rfl, hm, hlen, hr⟩
    · simp
    · have hsz' : m.bits.length ≤ x.1.bits.length := by
        rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size hm
      simp only [encOption_some, encPair_apply, List.length_cons, List.length_append,
        length_frame, encNat_apply, encBits_apply]
      nlinarith

end AMRangeAvoid.Characterization.Aux.CODEC



namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-! ### inverse lemmas -/

theorem readUnary_inv : ∀ (b : Bits) (n : ℕ) (r : Bits), readUnary b = some (n, r) →
    b = List.replicate n true ++ false :: r
  | [], n, r, h => by simp [readUnary] at h
  | false :: bs, n, r, h => by
    simp only [readUnary, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  | true :: bs, n, r, h => by
    rcases h1 : readUnary bs with _ | ⟨m, rest⟩
    · simp [readUnary, h1] at h
    · simp only [readUnary, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readUnary_inv bs m rest h1, List.replicate_succ, List.cons_append]

theorem readFrame_inv (b p r : Bits) (h : readFrame b = some (p, r)) :
    b = AMRangeAvoid.Characterization.frame p ++ r := by
  rcases h1 : readUnary b with _ | ⟨n, rest⟩
  · simp [readFrame, h1] at h
  · simp only [readFrame, h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hn
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [readUnary_inv b n rest h1]
    simp only [AMRangeAvoid.Characterization.frame, List.length_take, Nat.min_eq_left hn,
      List.append_assoc, List.singleton_append, List.cons_append, List.take_append_drop,
      List.nil_append]

theorem readNat_inv (b : Bits) (n : ℕ) (r : Bits) (h : readNat b = some (n, r)) :
    b = natCode n ++ r := by
  rcases h1 : readFrame b with _ | ⟨p, rest⟩
  · simp [readNat, h1] at h
  · simp only [readNat, h1, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hp
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [readFrame_inv b p rest h1, natCode, hp]

theorem natCode_length (n : ℕ) : (natCode n).length = 2 * n.bits.length + 1 := by
  simp only [natCode, AMRangeAvoid.Characterization.frame, List.length_append,
    List.length_replicate, List.length_singleton]
  omega

theorem readNat_size (b : Bits) (n : ℕ) (r : Bits) (h : readNat b = some (n, r)) :
    r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encNat n)).length + 1 * r.length ≤ 1 * b.length := by
  rw [readNat_inv b n r h, List.length_append, natCode_length, length_frame, encNat_apply]
  omega

/-! ### gate parser -/

def rg0 (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  if rest = [] then none else some ((0, (if rest.getD 0 false then 1 else 0), 0), rest.tail)

def rg1 (k : ℕ) (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat rest).elim none (fun q => some ((k, q.1, 0), q.2))

def rg2 (k : ℕ) (rest : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat rest).elim none (fun q => (readNat q.2).elim none (fun s => some ((k, q.1, s.1), s.2)))

def rgBody (p : ℕ × Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  if p.1 = 0 then rg0 p.2 else if p.1 = 1 then rg1 1 p.2 else if p.1 = 2 then rg1 2 p.2
  else if p.1 = 3 then rg2 3 p.2 else if p.1 = 4 then rg2 4 p.2 else none

def readGateT (b : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) := (readNat b).elim none rgBody

def readGateImpl (b : Bits) : Option (Gate × Bits) :=
  (readGateT b).elim none (fun q => some (gateOfTriple q.1, q.2))

theorem readGate_eq (b : Bits) : readGate b = readGateImpl b := by
  unfold readGate readGateImpl readGateT
  rcases h : readNat b with _ | ⟨tag, rest⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
    rcases tag with _ | _ | _ | _ | _ | tag
    · rcases rest with _ | ⟨v, tail⟩
      · rfl
      · cases v <;> rfl
    · simp only [rgBody, rg1]
      rcases readNat rest with _ | ⟨i, t⟩ <;> rfl
    · simp only [rgBody, rg1]
      rcases readNat rest with _ | ⟨i, t⟩ <;> rfl
    · simp only [rgBody, rg2]
      rcases h2 : readNat rest with _ | ⟨i, t⟩
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
        rcases readNat t with _ | ⟨j, t'⟩ <;> rfl
    · simp only [rgBody, rg2]
      rcases h2 : readNat rest with _ | ⟨i, t⟩
      · rfl
      · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
        rcases readNat t with _ | ⟨j, t'⟩ <;> rfl
    · simp [rgBody]

theorem readGate_inv (b : Bits) (g : Gate) (r : Bits) (h : readGate b = some (g, r)) :
    b = g.code ++ r := by
  rw [readGate_eq] at h
  unfold readGateImpl readGateT at h
  rcases h1 : readNat b with _ | ⟨tag, rest⟩
  · simp [h1] at h
  rw [readNat_inv b tag rest h1]
  simp only [h1, Option.elim_some] at h
  rcases tag with _ | _ | _ | _ | _ | tag
  · rcases rest with _ | ⟨v, tail⟩
    · simp [rgBody, rg0] at h
    · cases v <;> simp [rgBody, rg0, gateOfTriple] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg1, h2] at h
    · simp [rgBody, rg1, h2, gateOfTriple] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readNat_inv rest i t h2]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg1, h2] at h
    · simp [rgBody, rg1, h2, gateOfTriple] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [readNat_inv rest i t h2]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg2, h2] at h
    · rcases h3 : readNat t with _ | ⟨j, t'⟩
      · simp [rgBody, rg2, h2, h3] at h
      · simp [rgBody, rg2, h2, h3, gateOfTriple] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [readNat_inv rest i t h2, readNat_inv t j t' h3]; simp [Gate.code]
  · rcases h2 : readNat rest with _ | ⟨i, t⟩
    · simp [rgBody, rg2, h2] at h
    · rcases h3 : readNat t with _ | ⟨j, t'⟩
      · simp [rgBody, rg2, h2, h3] at h
      · simp [rgBody, rg2, h2, h3, gateOfTriple] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [readNat_inv rest i t h2, readNat_inv t j t' h3]; simp [Gate.code]
  · simp [rgBody] at h

theorem bits_len_1 : (Nat.bits 1).length = 1 := by rw [Nat.one_bits]; rfl
theorem bits_len_2 : (Nat.bits 2).length = 2 := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, Nat.bit0_bits 1 (by decide), Nat.one_bits]; rfl
theorem bits_len_3 : (Nat.bits 3).length = 2 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, Nat.bit1_bits, Nat.one_bits]; rfl
theorem bits_len_4 : (Nat.bits 4).length = 3 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, Nat.bit0_bits 2 (by decide), List.length_cons, bits_len_2]

theorem gate_size (g : Gate) : 2 * (encGate g).length + 1 ≤ 5 * g.code.length := by
  cases g with
  | const v =>
    cases v <;> simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_1]
  | input i =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_1] <;> omega
  | neg i =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_2] <;> omega
  | conj i j =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_3] <;> omega
  | disj i j =>
    simp [encGate, gateTriple, encPair_apply, length_frame, encNat_apply, Gate.code,
      natCode_length, bits_len_4] <;> omega

theorem gate_code_pos (g : Gate) : 0 < g.code.length := by
  cases g <;> simp [Gate.code, natCode_length]

theorem readGate_size (b : Bits) (g : Gate) (r : Bits) (h : readGate b = some (g, r)) :
    r.length < b.length ∧
      (Turing.MultiTapeTM.frame (encGate g)).length + 5 * r.length ≤ 5 * b.length := by
  rw [readGate_inv b g r h, List.length_append, length_frame]
  have := gate_size g
  have := gate_code_pos g
  constructor <;> omega

/-! ### Clib certificates for the gate parser -/

theorem rg0_ptime : ComputableTidilyInPolyTime rg0 encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg0
  have hv : ComputableTidilyInPolyTime (fun rest : Bits => if rest.getD 0 false then 1 else 0)
      encBits encNat :=
    ComputableTidilyInPolyTime.cond (bitsGetDWithInput id' (const 0) false) (const 1) (const 0)
  have ht : ComputableTidilyInPolyTime
      (fun rest : Bits => ((0, (if rest.getD 0 false then 1 else 0), 0), rest.tail))
      encBits (encPair encNat3 encBits) :=
    ((const 0).prod (hv.prod (const 0))).prod bitsTail
  exact ite_decide (decide_eq' (encB := encBits) id' (const [])) (const none)
    ((optionSome _).comp ht)

theorem rg1_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (rg1 k) encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg1
  have hb : ComputableTidilyInPolyTime (fun p : Bits × (ℕ × Bits) => some ((k, p.2.1, 0), p.2.2))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((const k).prod (((fst _ _).comp (snd _ _)).prod (const 0))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readNat_ptime (const none) hb

theorem rg2_ptime (k : ℕ) :
    ComputableTidilyInPolyTime (rg2 k) encBits (encOption (encPair encNat3 encBits)) := by
  unfold rg2
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (Bits × (ℕ × Bits)) × (ℕ × Bits) => some ((k, p.1.2.1, p.2.1), p.2.2))
      (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
      (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((const k).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _)))
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun s => some ((k, p.2.1, s.1), s.2)))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb2
  exact optionElimWithInput readNat_ptime (const none) hb

theorem rgBody_ptime :
    ComputableTidilyInPolyTime rgBody (encPair encNat encBits) (encOption (encPair encNat3 encBits)) := by
  unfold rgBody
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.1) (encPair encNat encBits) encNat :=
    fst _ _
  have hr : ComputableTidilyInPolyTime (fun p : ℕ × Bits => p.2) (encPair encNat encBits) encBits :=
    snd _ _
  exact B_ifTag 0 ht (rg0_ptime.comp hr) (B_ifTag 1 ht ((rg1_ptime 1).comp hr)
    (B_ifTag 2 ht ((rg1_ptime 2).comp hr) (B_ifTag 3 ht ((rg2_ptime 3).comp hr)
      (B_ifTag 4 ht ((rg2_ptime 4).comp hr) (const none)))))

theorem readGateT_ptime :
    ComputableTidilyInPolyTime readGateT encBits (encOption (encPair encNat3 encBits)) := by
  unfold readGateT
  exact optionElimWithInput (body := fun _ p => rgBody p) readNat_ptime (const none)
    (rgBody_ptime.comp (snd _ _))

theorem readGate_ptime :
    ComputableTidilyInPolyTime readGate encBits (encOption (encPair encGate encBits)) := by
  have e : readGate = readGateImpl := funext readGate_eq
  rw [e]; unfold readGateImpl
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × ((ℕ × ℕ × ℕ) × Bits) => some (gateOfTriple p.2.1, p.2.2))
      (encPair encBits (encPair encNat3 encBits)) (encOption (encPair encGate encBits)) :=
    (optionSome _).comp ((A_gateOfTriple_ptime.comp ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readGateT_ptime (const none) hb

/-! ### reading lists of gates and naturals -/

theorem readGates_eq (n : ℕ) (b : Bits) : readGates n b = readManyG readGate n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [readGates, readManyG, ih]

theorem readNats_eq (n : ℕ) (b : Bits) : readNats n b = readManyG readNat n b := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [readNats, readManyG, ih]

theorem readGates_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readGates p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encGate) encBits)) := by
  simp only [readGates_eq]
  exact readManyG_ptime readGate readGate_ptime 5 readGate_size

theorem readNats_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × Bits => readNats p.1 p.2)
      (encPair encNat encBits) (encOption (encPair (encList encNat) encBits)) := by
  simp only [readNats_eq]
  exact readManyG_ptime readNat readNat_ptime 1 readNat_size

end AMRangeAvoid.Characterization.Aux.CODEC



namespace AMRangeAvoid.Characterization.Aux.CODEC

open AMRangeAvoid.Characterization AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

/-! ### circuit parser -/

def cs1 (b : Bits) : Option (ℕ × Bits) :=
  (readFrame b).elim none (fun p => if p.1.any id then none else some (p.1.length, p.2))

def cs2 (x : ℕ × Bits) : Option ((ℕ × List Gate) × Bits) :=
  (readNat x.2).elim none (fun q => (readGates q.1 q.2).elim none (fun r => some ((x.1, r.1), r.2)))

def cs3 (y : (ℕ × List Gate) × Bits) : Option (Circuit × Bits) :=
  (readNat y.2).elim none (fun q => (readNats q.1 q.2).elim none (fun r =>
    if (Circuit.mk y.1.1 y.1.2 r.1).valid then some (Circuit.mk y.1.1 y.1.2 r.1, r.2) else none))

def readCircuitImpl (b : Bits) : Option (Circuit × Bits) :=
  ((cs1 b).elim none cs2).elim none cs3

theorem readCircuit_eq (b : Bits) : readCircuit b = readCircuitImpl b := by
  unfold readCircuit readCircuitImpl cs1 cs2 cs3
  rcases h1 : readFrame b with _ | ⟨slots, rest⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
  by_cases ha : slots.any id = true
  · simp [ha]
  simp only [ha, Bool.false_eq_true, if_false, Option.elim_some, Option.bind_eq_bind]
  rcases h2 : readNat rest with _ | ⟨ng, rest2⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h3 : readGates ng rest2 with _ | ⟨gs, rest3⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h4 : readNat rest3 with _ | ⟨no, rest4⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h5 : readNats no rest4 with _ | ⟨os, rest5⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  split <;> rfl

theorem cs1_ptime : ComputableTidilyInPolyTime cs1 encBits (encOption (encPair encUnary encBits)) := by
  unfold cs1
  have hany : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => p.2.1.any id)
      (encPair encBits (encPair encBits encBits)) encBool :=
    bitsAnyWithInput (test := fun _ v => v) ((fst _ _).comp (snd _ _)) (snd _ _)
  have hs : ComputableTidilyInPolyTime (fun p : Bits × (Bits × Bits) => some (p.2.1.length, p.2.2))
      (encPair encBits (encPair encBits encBits)) (encOption (encPair encUnary encBits)) :=
    (optionSome _).comp ((length_bits.comp ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput readFrame_ptime (const none)
    (ComputableTidilyInPolyTime.cond hany (const none) hs)

theorem cs2_ptime : ComputableTidilyInPolyTime cs2 (encPair encUnary encBits)
    (encOption (encPair (encPair encUnary (encList encGate)) encBits)) := by
  unfold cs2
  have hb2 : ComputableTidilyInPolyTime
      (fun p : ((ℕ × Bits) × (ℕ × Bits)) × (List Gate × Bits) => some ((p.1.1.1, p.2.1), p.2.2))
      (encPair (encPair (encPair encUnary encBits) (encPair encNat encBits))
        (encPair (encList encGate) encBits))
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    (optionSome _).comp ((((fst _ _).comp ((fst _ _).comp (fst _ _))).prod
      ((fst _ _).comp (snd _ _))).prod ((snd _ _).comp (snd _ _)))
  have hb : ComputableTidilyInPolyTime
      (fun p : (ℕ × Bits) × (ℕ × Bits) =>
        (readGates p.2.1 p.2.2).elim none (fun r => some ((p.1.1, r.1), r.2)))
      (encPair (encPair encUnary encBits) (encPair encNat encBits))
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    optionElimWithInput (readGates_ptime.comp (snd _ _)) (const none) hb2
  exact optionElimWithInput (readNat_ptime.comp (snd _ _)) (const none) hb

theorem cs3_ptime : ComputableTidilyInPolyTime cs3 (encPair (encPair encUnary (encList encGate)) encBits)
    (encOption (encPair encCircuit encBits)) := by
  unfold cs3
  have hC : ComputableTidilyInPolyTime
      (fun p : (((ℕ × List Gate) × Bits) × (ℕ × Bits)) × (List ℕ × Bits) =>
        Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1)
      (encPair (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
        (encPair (encList encNat) encBits)) encCircuit :=
    A_circMk_ptime.comp ((((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))).prod
      (((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod ((fst _ _).comp (snd _ _))))
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (((ℕ × List Gate) × Bits) × (ℕ × Bits)) × (List ℕ × Bits) =>
        if (Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1).valid then
          some (Circuit.mk p.1.1.1.1 p.1.1.1.2 p.2.1, p.2.2) else none)
      (encPair (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
        (encPair (encList encNat) encBits)) (encOption (encPair encCircuit encBits)) :=
    ComputableTidilyInPolyTime.cond (B_circuitValid_ptime.comp hC)
      ((optionSome _).comp (hC.prod ((snd _ _).comp (snd _ _)))) (const none)
  have hb : ComputableTidilyInPolyTime
      (fun p : ((ℕ × List Gate) × Bits) × (ℕ × Bits) =>
        (readNats p.2.1 p.2.2).elim none (fun r =>
          if (Circuit.mk p.1.1.1 p.1.1.2 r.1).valid then
            some (Circuit.mk p.1.1.1 p.1.1.2 r.1, r.2) else none))
      (encPair (encPair (encPair encUnary (encList encGate)) encBits) (encPair encNat encBits))
      (encOption (encPair encCircuit encBits)) :=
    optionElimWithInput (readNats_ptime.comp (snd _ _)) (const none) hb2
  exact optionElimWithInput (readNat_ptime.comp (snd _ _)) (const none) hb

theorem B_readCircuit_ptime :
    ComputableTidilyInPolyTime readCircuit encBits (encOption (encPair encCircuit encBits)) := by
  have e : readCircuit = readCircuitImpl := funext readCircuit_eq
  rw [e]; unfold readCircuitImpl
  have h12 : ComputableTidilyInPolyTime (fun b => (cs1 b).elim none cs2) encBits
      (encOption (encPair (encPair encUnary (encList encGate)) encBits)) :=
    optionElimWithInput (body := fun _ x => cs2 x) cs1_ptime (const none) (cs2_ptime.comp (snd _ _))
  exact optionElimWithInput (body := fun _ y => cs3 y) h12 (const none) (cs3_ptime.comp (snd _ _))

theorem decodeCircuit_eq (b : Bits) :
    decodeCircuit b = (readCircuit b).elim none (fun p => if p.2 = [] then some p.1 else none) := by
  unfold decodeCircuit
  rcases readCircuit b with _ | ⟨C, rest⟩
  · rfl
  · simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]; rfl

theorem B_decodeCircuit_ptime :
    ComputableTidilyInPolyTime decodeCircuit encBits (encOption encCircuit) := by
  have e : decodeCircuit = fun b =>
      (readCircuit b).elim none (fun p => if p.2 = [] then some p.1 else none) :=
    funext decodeCircuit_eq
  rw [e]
  have hb : ComputableTidilyInPolyTime
      (fun p : Bits × (Circuit × Bits) => if p.2.2 = [] then some p.2.1 else none)
      (encPair encBits (encPair encCircuit encBits)) (encOption encCircuit) :=
    ite_decide (decide_eq' (encB := encBits) ((snd _ _).comp (snd _ _)) (const []))
      ((optionSome _).comp ((fst _ _).comp (snd _ _))) (const none)
  exact optionElimWithInput (body := fun _ p => if p.2 = [] then some p.1 else none)
    B_readCircuit_ptime (const none) hb

/-! ### SSLB instances -/

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem S_n {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).n) encIn encNat :=
  ((fst _ _).comp A_sslbTuple_ptime).comp hf
theorem S_w {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).witness) encIn encNat :=
  (((fst _ _).comp (snd _ _)).comp A_sslbTuple_ptime).comp hf
theorem S_t {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).threshold) encIn encNat :=
  (((fst _ _).comp ((snd _ _).comp (snd _ _))).comp A_sslbTuple_ptime).comp hf
theorem S_P {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).membership) encIn encCircuit :=
  (((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp A_sslbTuple_ptime).comp hf
theorem S_C {f : γ → SSLBInstance} (hf : ComputableTidilyInPolyTime f encIn encSSLB) :
    ComputableTidilyInPolyTime (fun x => (f x).cover) encIn encCircuit :=
  (((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp A_sslbTuple_ptime).comp hf

theorem B_sslbCode_ptime : ComputableTidilyInPolyTime SSLBInstance.code encSSLB encBits := by
  have h := bitsAppend (bitsAppend (bitsAppend (bitsAppend (natCode_ptime.comp (S_n id'))
    (natCode_ptime.comp (S_w id'))) (natCode_ptime.comp (S_t id')))
    (B_circuitCode_ptime.comp (S_P id'))) (B_circuitCode_ptime.comp (S_C id'))
  exact h

theorem ceilLog2_eq (τ : ℕ) : ceilLog2 τ = if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := by
  unfold ceilLog2
  split_ifs with h
  · exact Nat.clog_of_right_le_one h 2
  · have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (τ - 1)
    have h2 := Nat.pow_log_le_self 2 (x := τ - 1) (by omega)
    apply le_antisymm
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      rw [Nat.succ_eq_add_one] at h1
      omega
    · by_contra hc
      have : Nat.clog 2 τ ≤ Nat.log 2 (τ - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
      omega

theorem ceilLog2_ptime : ComputableTidilyInPolyTime ceilLog2 encNat encNat := by
  have e : ceilLog2 = fun τ => if τ ≤ 1 then 0 else Nat.log 2 (τ - 1) + 1 := funext ceilLog2_eq
  rw [e]
  exact ite_decide (binary_le' id' (const 1)) (const 0)
    (binary_add' (unary_to_binary.comp (binary_log_two.comp (binary_sub' id' (const 1)))) (const 1))

theorem sslbValid_eq (I : SSLBInstance) : I.valid =
    (decide (0 < I.threshold) && decide (I.membership.inputs = I.n + I.witness) &&
      decide (I.membership.outputs.length = 1) && decide (I.cover.inputs = ceilLog2 I.threshold) &&
      decide (I.cover.outputs.length = I.n) && I.membership.valid && I.cover.valid) := by
  unfold SSLBInstance.valid
  simp only [Bool.decide_and, Bool.and_assoc]

theorem B_sslbValid_ptime : ComputableTidilyInPolyTime SSLBInstance.valid encSSLB encBool := by
  have e : SSLBInstance.valid = fun I =>
      (decide (0 < I.threshold) && decide (I.membership.inputs = I.n + I.witness) &&
      decide (I.membership.outputs.length = 1) && decide (I.cover.inputs = ceilLog2 I.threshold) &&
      decide (I.cover.outputs.length = I.n) && I.membership.valid && I.cover.valid) :=
    funext sslbValid_eq
  rw [e]
  have hn := S_n (id' (encIn := encSSLB))
  have hw := S_w (id' (encIn := encSSLB))
  have ht := S_t (id' (encIn := encSSLB))
  have hP := S_P (id' (encIn := encSSLB))
  have hC := S_C (id' (encIn := encSSLB))
  have c1 := binary_lt' (const 0) ht
  have c2 := decide_eq' (encB := encNat) (unary_to_binary.comp (B_inputs hP)) (binary_add' hn hw)
  have c3 := decide_eq' (encB := encNat)
    (unary_to_binary.comp ((length_list encNat).comp (B_outputs hP))) (const 1)
  have c4 := decide_eq' (encB := encNat) (unary_to_binary.comp (B_inputs hC)) (ceilLog2_ptime.comp ht)
  have c5 := decide_eq' (encB := encNat)
    (unary_to_binary.comp ((length_list encNat).comp (B_outputs hC))) hn
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' (bool_and' c1 c2) c3) c4) c5)
    (B_circuitValid_ptime.comp hP)) (B_circuitValid_ptime.comp hC)

/-! ### SSLB decoder -/

def ds1 (b : Bits) : Option ((ℕ × ℕ × ℕ) × Bits) :=
  (readNat b).elim none (fun p => (readNat p.2).elim none (fun q =>
    (readNat q.2).elim none (fun r => some ((p.1, q.1, r.1), r.2))))

def ds2 (x : (ℕ × ℕ × ℕ) × Bits) : Option (((ℕ × ℕ × ℕ) × Circuit) × Bits) :=
  (readCircuit x.2).elim none (fun p => some ((x.1, p.1), p.2))

def ds3 (y : ((ℕ × ℕ × ℕ) × Circuit) × Bits) : Option SSLBInstance :=
  (readCircuit y.2).elim none (fun p =>
    if (p.2.isEmpty && (SSLBInstance.mk y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 p.1).valid) then
      some (SSLBInstance.mk y.1.1.1 y.1.1.2.1 y.1.1.2.2 y.1.2 p.1) else none)

def decodeSSLBImpl (b : Bits) : Option SSLBInstance := ((ds1 b).elim none ds2).elim none ds3

theorem decodeSSLB_eq (b : Bits) : decodeSSLB b = decodeSSLBImpl b := by
  unfold decodeSSLB decodeSSLBImpl ds1 ds2 ds3
  rcases h1 : readNat b with _ | ⟨n, r1⟩
  · rfl
  simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
  rcases h2 : readNat r1 with _ | ⟨w, r2⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h3 : readNat r2 with _ | ⟨τ, r3⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h4 : readCircuit r3 with _ | ⟨P, r4⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  rcases h5 : readCircuit r4 with _ | ⟨C, r5⟩
  · rfl
  simp only [Option.bind_some, Option.elim_some]
  by_cases hr : r5 = []
  · subst hr; simp
  · have : r5.isEmpty = false := by simpa using hr
    simp [hr, this]

theorem ds1_ptime : ComputableTidilyInPolyTime ds1 encBits (encOption (encPair encNat3 encBits)) := by
  unfold ds1
  have hb3 : ComputableTidilyInPolyTime
      (fun p : ((Bits × (ℕ × Bits)) × (ℕ × Bits)) × (ℕ × Bits) =>
        some ((p.1.1.2.1, p.1.2.1, p.2.1), p.2.2))
      (encPair (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
        (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    (optionSome _).comp (((((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))).prod
      (((fst _ _).comp ((snd _ _).comp (fst _ _))).prod ((fst _ _).comp (snd _ _)))).prod
      ((snd _ _).comp (snd _ _)))
  have hb2 : ComputableTidilyInPolyTime
      (fun p : (Bits × (ℕ × Bits)) × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun r => some ((p.1.2.1, p.2.1, r.1), r.2)))
      (encPair (encPair encBits (encPair encNat encBits)) (encPair encNat encBits))
      (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb3
  have hb1 : ComputableTidilyInPolyTime
      (fun p : Bits × (ℕ × Bits) =>
        (readNat p.2.2).elim none (fun q => (readNat q.2).elim none
          (fun r => some ((p.2.1, q.1, r.1), r.2))))
      (encPair encBits (encPair encNat encBits)) (encOption (encPair encNat3 encBits)) :=
    optionElimWithInput (readNat_ptime.comp ((snd _ _).comp (snd _ _))) (const none) hb2
  exact optionElimWithInput readNat_ptime (const none) hb1

theorem ds2_ptime : ComputableTidilyInPolyTime ds2 (encPair encNat3 encBits)
    (encOption (encPair (encPair encNat3 encCircuit) encBits)) := by
  unfold ds2
  have hb : ComputableTidilyInPolyTime
      (fun p : ((ℕ × ℕ × ℕ) × Bits) × (Circuit × Bits) => some ((p.1.1, p.2.1), p.2.2))
      (encPair (encPair encNat3 encBits) (encPair encCircuit encBits))
      (encOption (encPair (encPair encNat3 encCircuit) encBits)) :=
    (optionSome _).comp ((((fst _ _).comp (fst _ _)).prod ((fst _ _).comp (snd _ _))).prod
      ((snd _ _).comp (snd _ _)))
  exact optionElimWithInput (B_readCircuit_ptime.comp (snd _ _)) (const none) hb

theorem ds3_ptime : ComputableTidilyInPolyTime ds3 (encPair (encPair encNat3 encCircuit) encBits)
    (encOption encSSLB) := by
  unfold ds3
  have hI : ComputableTidilyInPolyTime
      (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) =>
        SSLBInstance.mk p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.2.1)
      (encPair (encPair (encPair encNat3 encCircuit) encBits) (encPair encCircuit encBits)) encSSLB := by
    have hx : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits))
        (encPair encNat (encPair encNat encNat)) :=
      (fst _ _).comp ((fst _ _).comp (fst _ _))
    have hn : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (fst encNat (encPair encNat encNat)).comp hx
    have hy : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) (encPair encNat encNat) :=
      (snd encNat (encPair encNat encNat)).comp hx
    have hw : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (fst encNat encNat).comp hy
    have ht : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.1.2.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encNat :=
      (snd encNat encNat).comp hy
    have hP : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.1.1.2) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encCircuit :=
      (snd (encPair encNat (encPair encNat encNat)) encCircuit).comp ((fst _ _).comp (fst _ _))
    have hC : ComputableTidilyInPolyTime (fun p : (((ℕ × ℕ × ℕ) × Circuit) × Bits) × (Circuit × Bits) => p.2.1) (encPair (encPair (encPair (encPair encNat (encPair encNat encNat)) encCircuit) encBits) (encPair encCircuit encBits)) encCircuit :=
      (fst encCircuit encBits).comp (snd _ _)
    have h5 := hn.prod (hw.prod (ht.prod (hP.prod hC)))
    exact h5.of_enc_eq (encD := encSSLB) (fun _ => rfl)
  have hc := bool_and' (bitsIsEmpty.comp ((snd _ _).comp (snd _ _))) (B_sslbValid_ptime.comp hI)
  have hb := ComputableTidilyInPolyTime.cond hc ((optionSome _).comp hI) (const none)
  exact optionElimWithInput (B_readCircuit_ptime.comp (snd _ _)) (const none) hb

theorem B_decodeSSLB_ptime : ComputableTidilyInPolyTime decodeSSLB encBits (encOption encSSLB) := by
  have e : decodeSSLB = decodeSSLBImpl := funext decodeSSLB_eq
  rw [e]; unfold decodeSSLBImpl
  have h12 : ComputableTidilyInPolyTime (fun b => (ds1 b).elim none ds2) encBits
      (encOption (encPair (encPair encNat3 encCircuit) encBits)) :=
    optionElimWithInput (body := fun _ x => ds2 x) ds1_ptime (const none) (ds2_ptime.comp (snd _ _))
  exact optionElimWithInput (body := fun _ y => ds3 y) h12 (const none) (ds3_ptime.comp (snd _ _))

end AMRangeAvoid.Characterization.Aux.CODEC



/-! Owner: fork CODEC. Clib polynomial time of circuit / SSLB codecs and circuit evaluation.
STATEMENTS ARE FIXED. -/

namespace AMRangeAvoid.Characterization.Clib
open Turing.MultiTapeTM

-- representation changes (should be `of_eq`-style)
theorem gateTriple_ptime : ComputableTidilyInPolyTime gateTriple encGate encNat3 :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_gateTriple_ptime
theorem gateOfTriple_ptime : ComputableTidilyInPolyTime gateOfTriple encNat3 encGate :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_gateOfTriple_ptime
theorem circTriple_ptime : ComputableTidilyInPolyTime circTriple encCircuit encCircTriple :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_circTriple_ptime
theorem circMk_ptime :
    ComputableTidilyInPolyTime (fun p : ℕ × List Gate × List ℕ => Circuit.mk p.1 p.2.1 p.2.2)
      encCircTriple encCircuit :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_circMk_ptime
theorem sslbTuple_ptime : ComputableTidilyInPolyTime sslbTuple encSSLB encSSLBTuple :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_sslbTuple_ptime
theorem sslbMk_ptime :
    ComputableTidilyInPolyTime
      (fun p : ℕ × ℕ × ℕ × Circuit × Circuit => SSLBInstance.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encSSLBTuple encSSLB :=
  AMRangeAvoid.Characterization.Aux.CODEC.A_sslbMk_ptime

-- codecs
theorem gateCode_ptime : ComputableTidilyInPolyTime Gate.code encGate encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_gateCode_ptime
theorem circuitCode_ptime : ComputableTidilyInPolyTime Circuit.code encCircuit encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitCode_ptime
theorem readCircuit_ptime :
    ComputableTidilyInPolyTime readCircuit encBits (encOption (encPair encCircuit encBits)) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_readCircuit_ptime
theorem decodeCircuit_ptime :
    ComputableTidilyInPolyTime decodeCircuit encBits (encOption encCircuit) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_decodeCircuit_ptime
theorem circuitValid_ptime : ComputableTidilyInPolyTime Circuit.valid encCircuit encBool :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitValid_ptime
theorem circuitEval_ptime :
    ComputableTidilyInPolyTime (fun p : Circuit × Bits => p.1.eval p.2)
      (encPair encCircuit encBits) encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_circuitEval_ptime
theorem sslbCode_ptime : ComputableTidilyInPolyTime SSLBInstance.code encSSLB encBits :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_sslbCode_ptime
theorem sslbValid_ptime : ComputableTidilyInPolyTime SSLBInstance.valid encSSLB encBool :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_sslbValid_ptime
theorem decodeSSLB_ptime : ComputableTidilyInPolyTime decodeSSLB encBits (encOption encSSLB) :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_decodeSSLB_ptime

theorem encCircuit_length_ge_inputs (C : Circuit) : C.inputs ≤ (encCircuit C).length :=
  AMRangeAvoid.Characterization.Aux.CODEC.B_encCircuit_length_ge_inputs C

end AMRangeAvoid.Characterization.Clib



namespace AMRangeAvoid.Characterization.Clib.E33
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

theorem E33_toBits {l : γ → List Bool} (h : ComputableTidilyInPolyTime l encIn (encList encBool)) :
    ComputableTidilyInPolyTime l encIn encBits :=
  (bits_encList_polyTime encBool).2.tidy.comp h

@[fun_prop] theorem E33_slice {b : γ → Bits} {s c : γ → ℕ}
    (hb : ComputableTidilyInPolyTime b encIn encBits)
    (hs : ComputableTidilyInPolyTime s encIn encUnary)
    (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => slice (b x) (s x) (c x)) encIn encBits := by
  unfold slice
  apply E33_toBits
  apply mapWithInput (range.comp hc)
  have h1 : ComputableTidilyInPolyTime (fun p : γ × ℕ => s p.1 + p.2) (encPair encIn encUnary) encUnary :=
    unary_add.comp ((hs.comp (fst _ _)).prod (snd _ _))
  exact bitsGetDWithInput (hb.comp (fst _ _)) h1 false

example : ComputableTidilyInPolyTime (fun p : Bits × ℕ × ℕ => slice p.1 p.2.1 p.2.2)
    (encPair encBits (encPair encUnary encUnary)) encBits := by
  fun_prop


abbrev Par := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev encPar : Par ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))))))
abbrev Ctx := Circuit × Par × Bits × Bits
abbrev encCtx : Ctx ↪ List Bool := encPair encCircuit (encPair encPar (encPair encBits encBits))

/-- instance view of a context: (n, wit, membership) -/
def mkI (c : Ctx) : SSLBInstance := ⟨c.2.1.1, c.2.1.2.1, 0, c.1, default⟩
/-- parameters view: d N k R ell t h -/
def mkA (c : Ctx) : ProtocolParameters :=
  ⟨c.2.1.2.2.1, c.2.1.2.2.2.1, c.2.1.2.2.2.2.1, c.2.1.2.2.2.2.2.1, c.2.1.2.2.2.2.2.2.1,
    c.2.1.2.2.2.2.2.2.2.1, c.2.1.2.2.2.2.2.2.2.2⟩


abbrev encX : Ctx × ℕ ↪ List Bool := encPair encCtx encUnary

-- accessors
@[fun_prop] theorem aP : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.1) encX encCircuit := by fun_prop
@[fun_prop] theorem an : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.1) encX encUnary := by fun_prop
@[fun_prop] theorem awit : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.1) encX encUnary := by fun_prop
@[fun_prop] theorem ad : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.2.1) encX encUnary := by fun_prop
@[fun_prop] theorem aN : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.2.2.1) encX encUnary := by fun_prop
@[fun_prop] theorem ak : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.2.2.2.1) encX encUnary := by fun_prop
@[fun_prop] theorem aR : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.2.2.2.2.1) encX encUnary := by fun_prop
@[fun_prop] theorem aell : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.2.2.2.2.2.1) encX encUnary := by fun_prop
@[fun_prop] theorem ah : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.1.2.2.2.2.2.2.2.2) encX encUnary := by fun_prop
@[fun_prop] theorem ar : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.2.1) encX encBits := by fun_prop
@[fun_prop] theorem aw : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.1.2.2.2) encX encBits := by fun_prop
@[fun_prop] theorem ai : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => p.2) encX encUnary := by fun_prop

def bStart (p : Ctx × ℕ) : ℕ :=
  p.1.2.1.2.2.2.2.2.2.1 * p.1.2.1.2.2.2.2.2.1 +
    p.2 * (p.1.2.1.2.2.2.2.2.2.2.2 + p.1.2.1.2.2.2.1 + p.1.2.1.2.2.1 * p.1.2.1.2.1)
@[fun_prop] theorem bStart_pt : ComputableTidilyInPolyTime bStart encX encUnary := by
  unfold bStart; fun_prop

def bJ (p : Ctx × ℕ) : ℕ := bitsNat (slice p.1.2.2.2 (bStart p) p.1.2.1.2.2.2.2.2.2.2.2)
@[fun_prop] theorem bJ_pt : ComputableTidilyInPolyTime bJ encX encNat := by
  unfold bJ
  exact bitsNat_ptime.comp (E33_slice aw bStart_pt ah)

theorem u2b {f : γ → ℕ} (h : ComputableTidilyInPolyTime f encIn encUnary) :
    ComputableTidilyInPolyTime f encIn encNat := unary_to_binary.comp h

def bRho (p : Ctx × ℕ) : List Bool :=
  (List.range p.1.2.1.2.2.2.2.2.1).map (fun q =>
    Bool.xor (p.1.2.2.1.getD (p.2 * p.1.2.1.2.2.2.2.2.1 + q) false)
      (p.1.2.2.2.getD (bJ p * p.1.2.1.2.2.2.2.2.1 + q) false))
@[fun_prop] theorem bRho_pt : ComputableTidilyInPolyTime bRho encX encBits := by
  unfold bRho
  apply E33_toBits
  apply mapWithInput (range.comp aR)
  have h1 : ComputableTidilyInPolyTime (fun pq : (Ctx × ℕ) × ℕ =>
      pq.1.1.2.2.1.getD (pq.1.2 * pq.1.1.2.1.2.2.2.2.2.1 + pq.2) false) (encPair encX encUnary) encBool :=
    bitsGetDWithInput (ar.comp (fst _ _))
      (unary_add.comp ((unary_mul.comp ((ai.comp (fst _ _)).prod (aR.comp (fst _ _)))).prod (snd _ _))) false
  have h2 : ComputableTidilyInPolyTime (fun pq : (Ctx × ℕ) × ℕ =>
      pq.1.1.2.2.2.getD (bJ pq.1 * pq.1.1.2.1.2.2.2.2.2.1 + pq.2) false) (encPair encX encUnary) encBool :=
    listGetD_binary (encA := encBool) false (aw.comp (fst _ _))
      (binary_add' (binary_mul' (bJ_pt.comp (fst _ _)) (u2b (aR.comp (fst _ _)))) (u2b (snd _ _)))
  exact bool_xor.comp (h1.prod h2)

def bS (p : Ctx × ℕ) : List Bool :=
  slice p.1.2.2.2 (bStart p + p.1.2.1.2.2.2.2.2.2.2.2) p.1.2.1.2.2.2.1
@[fun_prop] theorem bS_pt : ComputableTidilyInPolyTime bS encX encBits := by
  unfold bS; fun_prop

def bDot (p : Ctx × ℕ) (row : ℕ) : Bool :=
  (List.range p.1.2.1.2.2.2.1).foldl (fun v j =>
    Bool.xor v ((bRho p).getD (row * p.1.2.1.2.2.2.1 + j) false && (bS p).getD j false)) false

theorem bDot_pt : ComputableTidilyInPolyTime (fun pr : (Ctx × ℕ) × ℕ => bDot pr.1 pr.2)
    (encPair encX encUnary) encBool := by
  unfold bDot
  refine foldlWithInput_of_bounded_growth (encL := encList encUnary) (encA := encUnary)
    (const false) ⟨range.comp (aN.comp (fst _ _)), ?_, inferInstance, inferInstance⟩
    (growth := fun _ => 0) ⟨PolyBounded.const 0, fun _ s v _ => by simp only [encBool_apply, List.length_singleton]; omega⟩
  fun_prop


def bMem (p : Ctx × ℕ) (u : ℕ) : Bool :=
  (p.1.1.eval (slice (bS p) (u * p.1.2.1.1) p.1.2.1.1 ++
    slice p.1.2.2.2 (bStart p + p.1.2.1.2.2.2.2.2.2.2.2 + p.1.2.1.2.2.2.1 + u * p.1.2.1.2.1)
      p.1.2.1.2.1)).getD 0 false

theorem bMem_pt : ComputableTidilyInPolyTime (fun pr : (Ctx × ℕ) × ℕ => bMem pr.1 pr.2)
    (encPair encX encUnary) encBool := by
  unfold bMem
  have hin : ComputableTidilyInPolyTime (fun pr : (Ctx × ℕ) × ℕ =>
      slice (bS pr.1) (pr.2 * pr.1.1.2.1.1) pr.1.1.2.1.1 ++
      slice pr.1.1.2.2.2 (bStart pr.1 + pr.1.1.2.1.2.2.2.2.2.2.2.2 + pr.1.1.2.1.2.2.2.1 + pr.2 * pr.1.1.2.1.2.1)
        pr.1.1.2.1.2.1) (encPair encX encUnary) encBits := by fun_prop
  have hev := circuitEval_ptime.comp ((aP.comp (fst encX encUnary)).prod hin)
  exact bitsGetDWithInput hev (const 0) false

def bCheck (p : Ctx × ℕ) : Bool :=
  decide (bJ p < p.1.2.1.2.2.2.2.2.2.1) &&
    (List.range p.1.2.1.2.2.2.2.1).all (fun row =>
      bDot p row == (bRho p).getD (p.1.2.1.2.2.2.2.1 * p.1.2.1.2.2.2.1 + row) false) &&
    (List.range p.1.2.1.2.2.1).all (fun u => bMem p u)

theorem bCheck_eq (p : Ctx × ℕ) :
    checkResponseBlock (mkI p.1) (mkA p.1) p.1.2.2.1 p.1.2.2.2 p.2 = bCheck p := rfl

theorem bCheck_pt : ComputableTidilyInPolyTime bCheck encX encBool := by
  unfold bCheck
  have h1 : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => decide (bJ p < p.1.2.1.2.2.2.2.2.2.1)) encX encBool :=
    binary_lt' bJ_pt (u2b aell)
  have h2 : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => (List.range p.1.2.1.2.2.2.2.1).all (fun row =>
      bDot p row == (bRho p).getD (p.1.2.1.2.2.2.2.1 * p.1.2.1.2.2.2.1 + row) false)) encX encBool := by
    apply allWithInput (range.comp ak)
    have hd := bDot_pt
    have hg : ComputableTidilyInPolyTime (fun pr : (Ctx × ℕ) × ℕ =>
        (bRho pr.1).getD (pr.1.1.2.1.2.2.2.2.1 * pr.1.1.2.1.2.2.2.1 + pr.2) false) (encPair encX encUnary) encBool := by
      fun_prop
    exact bool_beq.comp (hd.prod hg)
  have h3 : ComputableTidilyInPolyTime (fun p : Ctx × ℕ => (List.range p.1.2.1.2.2.1).all (fun u => bMem p u))
      encX encBool := allWithInput (range.comp ad) bMem_pt
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)


/-- unary parameter tuple (n, wit, d, N, k, R, ell, t, h) from n, wit, τ -/
def parU (n wit τ : ℕ) : Par :=
  (n, wit, 12 * n, 12 * n * n, 2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n)),
    (2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1),
    (2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1) + 1,
    ((2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1) + 1) *
      ((2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1)) + 2,
    Nat.clog 2 ((2 * (12 * n) - 1 + Nat.log 2 (τ ^ (12 * n))) * (12 * n * n + 1) + 1))

abbrev encCore : Circuit × ℕ × ℕ × ℕ × Bits × Bits ↪ List Bool :=
  encPair encCircuit (encPair encUnary (encPair encUnary (encPair encNat (encPair encBits encBits))))

theorem parU_pt : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits =>
    parU q.2.1 q.2.2.1 q.2.2.2.1) encCore encPar := by
  have hn : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits => q.2.1) encCore encUnary := by fun_prop
  have hτ : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits => q.2.2.2.1) encCore encNat := by fun_prop
  have hlog : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits =>
      Nat.log 2 (q.2.2.2.1 ^ (12 * q.2.1))) encCore encUnary :=
    binary_log_two.comp (binary_pow' hτ (by fun_prop))
  unfold parU
  fun_prop

def ctxOf (q : Circuit × ℕ × ℕ × ℕ × Bits × Bits) : Ctx :=
  (q.1, parU q.2.1 q.2.2.1 q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2)

theorem ctxOf_pt : ComputableTidilyInPolyTime ctxOf encCore encCtx := by
  have := parU_pt
  unfold ctxOf; fun_prop

def innerCore (q : Circuit × ℕ × ℕ × ℕ × Bits × Bits) : Bool :=
  decide (4 * q.2.2.2.1 ≤ 2 ^ q.2.1) &&
    (decide ((mkA (ctxOf q)).rawRandom ≤ q.2.2.2.2.1.length) &&
     decide ((mkA (ctxOf q)).rawResponse q.2.2.1 ≤ q.2.2.2.2.2.length)) &&
    (List.range (mkA (ctxOf q)).t).all (fun i => bCheck (ctxOf q, i))

theorem innerCore_pt : ComputableTidilyInPolyTime innerCore encCore encBool := by
  have hc := ctxOf_pt
  have h1 : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits =>
      decide (4 * q.2.2.2.1 ≤ 2 ^ q.2.1)) encCore encBool :=
    binary_le' (binary_mul' (const 4) (by fun_prop)) (binary_two_pow.comp (by fun_prop))
  have h2 : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits =>
      decide ((mkA (ctxOf q)).rawRandom ≤ q.2.2.2.2.1.length) &&
     decide ((mkA (ctxOf q)).rawResponse q.2.2.1 ≤ q.2.2.2.2.2.length)) encCore encBool := by
    simp only [mkA, ProtocolParameters.rawRandom, ProtocolParameters.rawResponse,
      ProtocolParameters.blockResponse]
    fun_prop
  have h3 : ComputableTidilyInPolyTime (fun q : Circuit × ℕ × ℕ × ℕ × Bits × Bits =>
      (List.range (mkA (ctxOf q)).t).all (fun i => bCheck (ctxOf q, i))) encCore encBool := by
    apply allWithInput
    · simp only [mkA]; fun_prop
    · exact bCheck_pt.comp ((hc.comp (fst _ _)).prod (snd _ _))
  exact bool_and.comp ((bool_and.comp (h1.prod h2)).prod h3)


theorem I_memb_pt : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.membership) encSSLB encCircuit :=
  sslbTuple_ptime.snd'.snd'.snd'.fst'
theorem I_cover_pt : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.cover) encSSLB encCircuit :=
  sslbTuple_ptime.snd'.snd'.snd'.snd'
theorem I_tau_pt : ComputableTidilyInPolyTime (fun I : SSLBInstance => I.threshold) encSSLB encNat :=
  sslbTuple_ptime.snd'.snd'.fst'
theorem C_inputs_pt : ComputableTidilyInPolyTime (fun C : Circuit => C.inputs) encCircuit encUnary :=
  circTriple_ptime.fst'
theorem C_outputs_pt : ComputableTidilyInPolyTime (fun C : Circuit => C.outputs) encCircuit (encList encNat) :=
  circTriple_ptime.snd'.snd'

def coreOf (I : SSLBInstance) (r w : Bits) : Circuit × ℕ × ℕ × ℕ × Bits × Bits :=
  (I.membership, I.cover.outputs.length, I.membership.inputs - I.cover.outputs.length, I.threshold, r, w)

def accImpl (x r w : Bits) : Bool :=
  (decide (r.length = protocolBound x.length) && decide (w.length = protocolBound x.length)) &&
    (decodeSSLB x).elim false (fun I => innerCore (coreOf I r w))

abbrev enc3 : Bits × Bits × Bits ↪ List Bool := encPair encBits (encPair encBits encBits)

theorem accImpl_pt : ComputableTidilyInPolyTime (fun q : Bits × Bits × Bits => accImpl q.1 q.2.1 q.2.2)
    enc3 encBool := by
  unfold accImpl
  have hL : ComputableTidilyInPolyTime (fun q : Bits × Bits × Bits =>
      decide (q.2.1.length = protocolBound q.1.length) && decide (q.2.2.length = protocolBound q.1.length))
      enc3 encBool := by
    unfold protocolBound
    have hb : ComputableTidilyInPolyTime (fun q : Bits × Bits × Bits => 4000000 * (q.1.length + 1) ^ 12)
        enc3 encUnary := by
      have := unary_pow 12
      fun_prop
    exact bool_and.comp ((decide_eq' (by fun_prop) hb).prod (decide_eq' (by fun_prop) hb))
  have hdec : ComputableTidilyInPolyTime (fun q : Bits × Bits × Bits => decodeSSLB q.1) enc3 (encOption encSSLB) :=
    decodeSSLB_ptime.comp (fst _ _)
  have hcore : ComputableTidilyInPolyTime (fun p : (Bits × Bits × Bits) × SSLBInstance =>
      coreOf p.2 p.1.2.1 p.1.2.2) (encPair enc3 encSSLB) encCore := by
    unfold coreOf
    have h1 := I_memb_pt.comp (snd enc3 encSSLB)
    have h2 := (length_list encNat).comp (C_outputs_pt.comp (I_cover_pt.comp (snd enc3 encSSLB)))
    have h3 := C_inputs_pt.comp h1
    have h4 := I_tau_pt.comp (snd enc3 encSSLB)
    exact h1.prod (h2.prod ((unary_sub.comp (h3.prod h2)).prod (h4.prod (by fun_prop))))
  exact bool_and.comp (hL.prod (optionElimWithInput hdec (const false) (innerCore_pt.comp hcore)))


theorem decodeSSLB_valid {x : Bits} {I : SSLBInstance} (h : decodeSSLB x = some I) : I.valid = true := by
  unfold decodeSSLB at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
  split_ifs at h with hc
  · simp only [pure, Option.some.injEq] at h
    subst h
    exact hc.2


theorem inner_eq (I : SSLBInstance) (hv : I.valid = true) (r w : Bits) :
    (if 4 * I.threshold ≤ 2 ^ I.n then
      (let a := parameters I
       if a.rawRandom ≤ r.length ∧ a.rawResponse I.witness ≤ w.length then
         (List.range a.t).all (checkResponseBlock I a r w) else false) else false) =
      innerCore (coreOf I r w) := by
  have hv' := hv
  simp only [SSLBInstance.valid, Bool.and_eq_true, decide_eq_true_eq] at hv'
  obtain ⟨⟨⟨_, h1, _, _, h4⟩, _⟩, _⟩ := hv'
  have hc : coreOf I r w = (I.membership, I.n, I.witness, I.threshold, r, w) := by
    simp only [coreOf, h4, h1]; congr 3; omega
  rw [hc]
  have hA : mkA (ctxOf (I.membership, I.n, I.witness, I.threshold, r, w)) = parameters I := rfl
  have hB : ∀ i, bCheck (ctxOf (I.membership, I.n, I.witness, I.threshold, r, w), i) =
      checkResponseBlock I (parameters I) r w i := fun i => (bCheck_eq _).symm
  unfold innerCore
  rw [hA]
  simp only [hB]
  by_cases c1 : 4 * I.threshold ≤ 2 ^ I.n <;>
    by_cases c2 : (parameters I).rawRandom ≤ r.length <;>
    by_cases c3 : (parameters I).rawResponse I.witness ≤ w.length <;> simp [c1, c2, c3]


theorem accImpl_eq (x r w : Bits) : protocolAccept x r w = accImpl x r w := by
  unfold protocolAccept accImpl
  by_cases hl : r.length = protocolBound x.length ∧ w.length = protocolBound x.length
  · rw [if_pos hl]
    simp only [decide_eq_true hl.1, decide_eq_true hl.2, Bool.true_and]
    cases hd : decodeSSLB x with
    | none => rfl
    | some I => exact inner_eq I (decodeSSLB_valid hd) r w
  · rw [if_neg hl]
    by_cases h1 : r.length = protocolBound x.length
    · have h2 : ¬ w.length = protocolBound x.length := fun h2 => hl ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

def prog' (b : Bits) : Bool :=
  (readFrames 3 b).elim false (fun lr =>
    (lr.1.length == 3 && lr.2.isEmpty) && accImpl (lr.1.getD 0 []) (lr.1.getD 1 []) (lr.1.getD 2 []))

theorem program_eq (b : Bits) : sslbVerifier.program b = [prog' b] := by
  unfold AMVerifier.program prog'
  rcases readFrames 3 b with _ | ⟨l, rest⟩
  · rfl
  · rcases l with _ | ⟨x, _ | ⟨r, _ | ⟨w, _ | ⟨y, l⟩⟩⟩⟩ <;> rcases rest with _ | ⟨c, rest⟩ <;>
      simp [sslbVerifier, accImpl_eq]

theorem prog'_pt : ComputableTidilyInPolyTime prog' encBits encBool := by
  unfold prog'
  have hbody : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) =>
      (p.2.1.length == 3 && p.2.2.isEmpty) &&
        accImpl (p.2.1.getD 0 []) (p.2.1.getD 1 []) (p.2.1.getD 2 []))
      (encPair encBits (encPair (encList encBits) encBits)) encBool := by
    have hl : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) => p.2.1)
        (encPair encBits (encPair (encList encBits) encBits)) (encList encBits) := by fun_prop
    have hg : ∀ i : ℕ, ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) => p.2.1.getD i [])
        (encPair encBits (encPair (encList encBits) encBits)) encBits := fun i =>
      (listGetD (encA := encBits) (encL := encList encBits) []).comp (hl.prod (const i))
    have h3 := accImpl_pt.comp ((hg 0).prod ((hg 1).prod (hg 2)))
    have h1 : ComputableTidilyInPolyTime (fun p : Bits × (List Bits × Bits) =>
        (p.2.1.length == 3 && p.2.2.isEmpty))
        (encPair encBits (encPair (encList encBits) encBits)) encBool := by fun_prop
    exact bool_and.comp (h1.prod h3)
  exact optionElimWithInput (readFrames_ptime 3) (const false) hbody

theorem sslbVerifier_efficient' : sslbVerifier.efficient := by
  unfold AMVerifier.efficient
  have h : sslbVerifier.program = fun b => [prog' b] := funext program_eq
  rw [h]
  exact polyTime_of_tidy (bitsCons prog'_pt (const []))

end AMRangeAvoid.Characterization.Clib.E33


open AMRangeAvoid.Characterization in
theorem solution : sslbVerifier.efficient :=
  AMRangeAvoid.Characterization.Clib.E33.sslbVerifier_efficient'
