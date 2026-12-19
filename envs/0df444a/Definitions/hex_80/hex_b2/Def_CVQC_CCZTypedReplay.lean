-- Prove2me | Definitions.hex_80.hex_b2.Def_CVQC_CCZTypedReplay
-- name    : CVQC_CCZTypedReplay
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:03:55.623063+00:00
-- url     : https://prove2.me/theorems/80b29e53-544c-54bb-aae7-84f8e5eed11f
-- title:
--   Chronological CCZ replay and projected encoded inputs
-- statement:
--   Proves that each accepted native CCZ transition preserves one pad slot per prover wire and 42 control cells per node, with at most two bits per cell. Given a polynomial-time transition machine satisfying the stated validity and size conditions, chronological replay computes the optional verifier state from the completed rounds and clipped replies. It can start from a supplied physical pad store. For fixed reports, the projected 140-command layer gives a bank-by-bank tensor formula for product inputs and extends it to coherent superpositions, including entangled input encoded across three blocks.
--
--   [Typed verifier-state validity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZTypedStateValidity.lean) · [Projected bank products](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseProduct.lean) · [Chronological replay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZChronologicalReplay.lean) · [Coherent superpositions](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseSuperposition.lean) · [Three-block encoded inputs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePlacedUseEncodedInput.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZChronologicalReplay.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_a8.hex_ff.Def_CVQC_CCZ_a272d04878
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_53.hex_e8.Def_CVQC_CCZ_f40e83122b
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_05.hex_e0.Def_CVQC_Protocol_d53fdb115b
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_4d.hex_5e.Def_CVQC_Cryptography_6de5d7a4e9
import Definitions.hex_65.hex_06.Def_CVQC_CCZReplaySecondUse


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZTypedStateValidity


set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode HonestSourceEval

namespace NativeCCZKeyState

variable {v : ℕ}

/-- The typed finite state has one physical slot per prover wire and forty
two two-bit control cells per native node. -/
def Valid (s : NativeCCZKeyState v) (wires nodes : ℕ) : Prop :=
  s.pads.length = wires ∧ s.controls.length = 42*nodes ∧ ∀ c ∈ s.controls,c.length ≤ 2

theorem initial_valid (wires nodes : ℕ) : (initial (v := v) wires nodes).Valid wires nodes := by
  simp [Valid,initial]

theorem valid_fits {s : NativeCCZKeyState v} {wires nodes : ℕ} (h : s.Valid wires nodes) :
    s.verifierState.Fits wires nodes (3*7^v) := s.verifierState_fits wires nodes h.1 h.2.1 h.2.2

theorem writePads_valid {s : NativeCCZKeyState v} {wires nodes roles : ℕ} (h : s.Valid wires nodes)
    (index : Fin roles → ℕ) (keys : RegisterKeys v roles) : (s.writePads index keys).Valid wires nodes :=
  ⟨(s.writePads_length index keys).trans h.1,h.2⟩

theorem writeControl_valid {s : NativeCCZKeyState v} {wires nodes : ℕ} (h : s.Valid wires nodes)
    (i : ℕ) (bits : Str) (hBits : bits.length ≤ 2) : (s.writeControl i bits).Valid wires nodes := by
  refine ⟨h.1,List.length_set.trans h.2.1,?_⟩
  intro c hc
  rcases List.mem_or_eq_of_mem_set hc with hOld | hNew
  · exact h.2.2 c hOld
  · exact hNew ▸ hBits

private theorem cvqcPrivate6_writeControl_opt_valid {s : NativeCCZKeyState v} {wires nodes : ℕ} (h : s.Valid wires nodes)
    (i : ℕ) (bits : Option (Bool × Bool)) {q : NativeCCZKeyState v}
    (hq : q ∈ bits.map fun a => s.writeControl i [a.1,a.2]) : q.Valid wires nodes := by
  cases bits with
  | none => cases hq
  | some a => cases hq; exact writeControl_valid h i [a.1,a.2] (by simp)

end NativeCCZKeyState

namespace NativeCCZPlacedUse

theorem applyPatch_valid {v reads writes ambient nodes : ℕ} {roster : List Str}
    (P : NativeCCZPlacedUse v reads writes ambient roster) {s : NativeCCZKeyState v} (h : s.Valid ambient nodes)
    (patch : Option (RegisterKeys v writes)) {q : NativeCCZKeyState v} (hq : q ∈ P.applyPatch s patch) : q.Valid ambient nodes := by
  cases patch with
  | none => cases hq
  | some keys => cases hq; exact NativeCCZKeyState.writePads_valid h _ keys

theorem prelude_valid {v writes ambient nodes : ℕ} {roster : List Str} (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) writes ambient roster) {s : NativeCCZKeyState v}
    (h : s.Valid ambient nodes) : (P.applyOpening stage s).Valid ambient nodes := NativeCCZKeyState.writePads_valid h _ _

end NativeCCZPlacedUse

/-- Each accepted native use transition preserves the verifier arena and
the size of every chronological control cell, for arbitrary raw replies. -/
theorem nativeCCZUseAdvance_valid (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    {v ambient nodes : ℕ} {roster : List Str} (stage : Fin 10)
    (P : NativeCCZPlacedUse v (cczUseReadRoleCount stage) (cczUseWriteRoleCount stage) ambient roster)
    (π : Equiv.Perm (Positions v)) {s : NativeCCZKeyState v} (h : s.Valid ambient nodes)
    (raw : Str) (decoded order : Bool) (cell : ℕ) {q : NativeCCZKeyState v}
    (hq : q ∈ nativeCCZUseAdvance split tracks π s raw decoded order cell stage P) : q.Valid ambient nodes := by
  fin_cases stage
  · exact P.applyPatch_valid (P.prelude_valid 0 h) _ hq
  · exact NativeCCZKeyState.cvqcPrivate6_writeControl_opt_valid (P.prelude_valid 1 h) cell _ hq
  · exact P.applyPatch_valid h _ hq
  · exact P.applyPatch_valid h _ hq
  · exact P.applyPatch_valid h _ hq
  · exact NativeCCZKeyState.cvqcPrivate6_writeControl_opt_valid h cell _ hq
  · exact P.applyPatch_valid h _ hq
  · exact NativeCCZKeyState.cvqcPrivate6_writeControl_opt_valid h cell _ hq
  · exact P.applyPatch_valid h _ hq
  · exact P.applyPatch_valid h _ hq

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedUseProduct


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 2300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators

namespace CCZGlobalPreparationLayout

private theorem cvqcPrivate7_packetCipher_mul_const {v n : ℕ} (gates : List (CipherPacketGate n))
    (f : RegisterBasis v n → Unit → ℂ) (c : ℂ) :
    runPacketCipher gates (fun a r => f a r * c) = fun a r => runPacketCipher gates f a r * c := by
  induction gates generalizing f with
  | nil => rfl
  | cons G gs ih =>
    have hg : applyPacketGate G (fun a r => f a r * c) = fun a r => applyPacketGate G f a r * c := by
      cases G with
      | cnot => rfl
      | hadamard r =>
        funext a t
        simp only [applyPacketGate,physicalPacketFourierAt,TrapCode.fourier,← mul_assoc,← Finset.sum_mul]
    simp only [runPacketCipher,List.foldl_cons]
    rw [hg]
    exact ih (applyPacketGate G f)

private theorem cvqcPrivate7_useBankProjectedPrefix_mul_const {v depth : ℕ}
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 14)
    (raw : UseBankReports v) (φ : RegisterBasis v (Fintype.card UseBankPacket) → Unit → ℂ)
    (c : ℂ) (endAt : Fin 11) :
    useBankProjectedPrefix node member split tracks i raw (fun a r => φ a r * c) endAt =
      fun a r => useBankProjectedPrefix node member split tracks i raw φ endAt a r * c := by
  induction endAt using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [useBankProjectedPrefix,Fin.induction_succ] at ih ⊢
    rw [ih]
    unfold useBankProjectedStep
    rw [cvqcPrivate7_packetCipher_mul_const]
    funext a r
    split <;> simp only [zero_mul]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private abbrev cvqcPrivate7_BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- Joint tensor of the fourteen original banks and a spectator amplitude
on the remaining physical coordinates. -/
noncomputable def useBankProduct (f : Fin 14 → cvqcPrivate7_BankBasis v → ℂ) (η : QState ambient) : QState ambient :=
  fun x => (∏ i, f i (ambientPacketBasis (P.useBankPlace node member i) x).1) * η x

/-- The retained pure branch on one original full bank. Reports stay in
that bank's physical basis coordinates. -/
noncomputable def useBankBranch (raw : Fin 14 → UseBankReports v) (i : Fin 14) (f : cvqcPrivate7_BankBasis v → ℂ) : cvqcPrivate7_BankBasis v → ℂ :=
  fun a => useBankProjectedPrefix node member split tracks i (raw i) (fun b (_ : Unit) => f b) 10 a ()

private theorem cvqcPrivate7_useBankProduct_slice (raw : Fin 14 → UseBankReports v) (f : Fin 14 → cvqcPrivate7_BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) (i : Fin 14) :
    (fun x => useBankProjectedPrefix node member split tracks i (raw i)
      (fun a (_ : Unit) => P.useBankProduct node member f η (P.replaceUseBank node member i x a)) 10
        (ambientPacketBasis (P.useBankPlace node member i) x).1 ()) =
      P.useBankProduct node member (Function.update f i (useBankBranch node member split tracks raw i (f i))) η := by
  funext x
  let bank (j : Fin 14) := ambientPacketBasis (P.useBankPlace node member j)
  let c := (∏ j ∈ (Finset.univ.erase i), f j (bank j x).1) * η x
  have hc (a : cvqcPrivate7_BankBasis v) : P.useBankProduct node member f η (P.replaceUseBank node member i x a) = f i a * c := by
    unfold useBankProduct
    rw [hη i x a,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have ht : (bank i (P.replaceUseBank node member i x a)).1 = a :=
      congrArg Prod.fst (Equiv.apply_symm_apply (bank i) (a,(bank i x).2))
    rw [ht,mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [P.replaceUseBank_other node member i j (Finset.ne_of_mem_erase hj).symm]
  simp only [hc,cvqcPrivate7_useBankProjectedPrefix_mul_const]
  unfold useBankProduct useBankBranch
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self,mul_assoc]
  congr 2
  unfold c
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The product-form initial state evolves to the tensor of the fourteen
literal physical branch outputs while preserving the spectator amplitude. -/
theorem projectNodeUseLayer_product (raw : Fin 14 → UseBankReports v) (f : Fin 14 → cvqcPrivate7_BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) :
    P.projectNodeUseLayer node member split tracks raw (P.useBankProduct node member f η) =
      P.useBankProduct node member (fun i => useBankBranch node member split tracks raw i (f i)) η := by
  rw [P.projectNodeUseLayer_slice]
  let L (φ : QState ambient) (i : Fin 14) (x : Qubits ambient) := useBankProjectedPrefix node member split tracks i (raw i)
    (fun a (_ : Unit) => φ (P.replaceUseBank node member i x a)) 10
      (ambientPacketBasis (P.useBankPlace node member i) x).1 ()
  let F (l : List (Fin 14)) (f : Fin 14 → cvqcPrivate7_BankBasis v → ℂ) (i : Fin 14) :=
    if i ∈ l then useBankBranch node member split tracks raw i (f i) else f i
  have hRun (l : List (Fin 14)) (hl : l.Nodup) (f : Fin 14 → cvqcPrivate7_BankBasis v → ℂ) :
      l.foldl L (P.useBankProduct node member f η) = P.useBankProduct node member (F l f) η := by
    induction l generalizing f with
    | nil =>
      simp only [F,List.foldl_nil,List.not_mem_nil,if_false]
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      rw [List.foldl_cons,show L (P.useBankProduct node member f η) i =
        P.useBankProduct node member (Function.update f i (useBankBranch node member split tracks raw i (f i))) η from
          P.cvqcPrivate7_useBankProduct_slice node member split tracks raw f η hη i,ih hl.2]
      congr 1
      funext j
      by_cases he : j = i
      · subst j
        simp only [F,hl.1,if_false,Function.update_self,List.mem_cons,true_or,if_true]
      · simp only [F,List.mem_cons,he,false_or,Function.update_of_ne he]
  change (List.finRange 14).foldl L (P.useBankProduct node member f η) = _
  rw [hRun _ (List.nodup_finRange 14)]
  simp only [F,List.mem_finRange,if_true]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZChronologicalReplay


set_option autoImplicit false
set_option maxHeartbeats 1550000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The seed and later context use the same record format as the clipped
verifier transcript. The capacity is present in every actual record. -/
def cczReplayContext (capacity : ℕ) (seed : Bool) (context : Str) : Str :=
  tup [unary seed.toNat,context,unary capacity]

/-- Install an existing checked physical key state before replay. -/
def cczReplaySeedState (capacity : ℕ) (initial : NativeCCZVerifierState) : Str :=
  verifierReplayRecord (cczReplayContext capacity true initial.code) 0 []

def cczReplaySeed (capacity wires nodes : ℕ) : Str :=
  cczReplaySeedState capacity (NativeCCZVerifierState.initial wires nodes)

private theorem cvqcPrivate8_cczReplayRecord_room (capacity : ℕ) (seed : Bool) (context raw : Str) (round : ℕ) :
    capacity ≤ (verifierReplayRecord (cczReplayContext capacity seed context) round raw).length := by
  simp only [verifierReplayRecord,cczReplayContext,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,selfDelim_length,unary,List.length_replicate]
  omega

private theorem cvqcPrivate8_cczReplayStep_polytime {advance : Str → Str} (hAdvance : PolyTimeComputable advance) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      (∀ capacity state old, f (tup [cczReplaySeedState capacity state,old]) =
        encOpt (some state.code)) ∧
      ∀ capacity (context : Str) round raw (state : Option Str),
        f (tup [verifierReplayRecord (cczReplayContext capacity false context) round raw,encOpt state]) =
          match state with
          | none => [false]
          | some s => advance (tup [verifierReplayRecord context round raw,s]) := by
  obtain ⟨execute,hExecute,he⟩ := nativeVerifierStateBind_polytime hAdvance
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hp using (fun j : Fin 2 => tupField_polytime j)
  choose part hPart hP using (fun j : Fin 3 => tupField_polytime j)
  let record (j : Fin 3) := part j ∘ pair 0
  have hRecord (j : Fin 3) : PolyTimeComputable (record j) := (hPart j).comp (hPair 0)
  let field (j : Fin 3) := part j ∘ record 0
  have hField (j : Fin 3) : PolyTimeComputable (field j) := (hPart j).comp (hRecord 0)
  let actual (w : Str) := tup [field 1 w,record 1 w,record 2 w]
  have hActual : PolyTimeComputable actual := by
    apply tuple_polytime [field 1,record 1,record 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 1
    · exact hRecord 1
    · exact hRecord 2
  let init (w : Str) := true :: field 1 w
  have hInit : PolyTimeComputable init := (StringTransducers.prepend_polytime [true]).comp (hField 1)
  let run (w : Str) := execute (tup [actual w,pair 1 w])
  have hRun : PolyTimeComputable run := hExecute.comp (hActual.tup2 (hPair 1))
  refine ⟨fun w => lookup (tup [field 0 w,tup [run w,init w]]),hLookup.comp ((hField 0).tup2 (hRun.tup2 hInit)),?_,?_⟩
  · intro cap state old
    let initial := state.code
    let con := cczReplayContext cap true initial
    let r := verifierReplayRecord con 0 []
    let w := tup [r,old]
    have hC : record 0 w = con := (congrArg (part 0) (hp 0 ![r,old])).trans (hP 0 ![con,unary 0,[]])
    have hF (j : Fin 3) : field j w = (![unary 1,initial,unary cap] : Fin 3 → Str) j :=
      (congrArg (part j) hC).trans (hP j ![unary 1,initial,unary cap])
    change lookup (tup [field 0 w,tup [run w,init w]]) = _
    rw [show field 0 w = unary 1 from hF 0,hl _ _ (by simp)]
    change true :: field 1 w = _
    rw [show field 1 w = initial from hF 1]
    rfl
  · intro cap context round raw state
    let con := cczReplayContext cap false context
    let r := verifierReplayRecord con round raw
    let w := tup [r,encOpt state]
    have h0 : pair 0 w = r := hp 0 ![r,encOpt state]
    have h1 : pair 1 w = encOpt state := hp 1 ![r,encOpt state]
    have hR (j : Fin 3) : record j w = (![con,unary round,raw] : Fin 3 → Str) j :=
      (congrArg (part j) h0).trans (hP j ![con,unary round,raw])
    have hF (j : Fin 3) : field j w = (![unary 0,context,unary cap] : Fin 3 → Str) j :=
      (congrArg (part j) (hR 0)).trans (hP j ![unary 0,context,unary cap])
    have hActual' : actual w = verifierReplayRecord context round raw := by
      change tup [field 1 w,record 1 w,record 2 w] = _
      rw [hF,hR,hR]
      rfl
    change lookup (tup [field 0 w,tup [run w,init w]]) = _
    rw [show field 0 w = unary 0 from hF 0,hl _ _ (by simp)]
    change execute (tup [actual w,pair 1 w]) = _
    rw [hActual',h1,he]
    rfl

/-- Replay preserves a typed state whose packed physical pad store is
used by the actual machine. Only the encoded state must fit the replay
capacity. -/
theorem nativeCCZSeededMappedChronologicalReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {S : Type} {context : Str} {wires nodes width : ℕ}
        {advance : ℕ → Str → S → Option S},
        ∀ (encodeState : S → NativeCCZVerifierState) (valid : S → Prop) (initial : S),
        (encodeState initial).Fits wires nodes width → valid initial →
        (∀ r raw s, (encodeState s).Fits wires nodes width → valid s →
          ∀ s' ∈ advance r raw s, (encodeState s').Fits wires nodes width ∧ valid s') →
        (∀ r raw s, (encodeState s).Fits wires nodes width → valid s →
          machine (tup [verifierReplayRecord context r raw,(encodeState s).code]) = encOpt ((advance r raw s).map (NativeCCZVerifierState.code ∘ encodeState))) →
        ∀ start horizon lengthCap (tr : List (Str × Str)),
          let capacity := nativeCCZReplayCapacity wires nodes width
          let completed := List.range (min (tr.length-start) horizon)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
          let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
          f (tup (verifierReplayTranscript start horizon (cczReplaySeedState capacity (encodeState initial))
            (cczReplayContext capacity false context) lengthCap tr)) = encOpt (state.map (NativeCCZVerifierState.code ∘ encodeState)) := by
  obtain ⟨step,hStep,hSeed,hStepAt⟩ := cvqcPrivate8_cczReplayStep_polytime hMachine
  obtain ⟨replay,hReplay,hr⟩ := boundedVerifierReplay_polytime hStep
  refine ⟨replay,hReplay,?_⟩
  intro S context wires nodes width advance encodeState valid initial hInitial hValid hFit hMachineAt start horizon lengthCap tr capacity completed raw state
  let code (s : Option S) := encOpt (s.map (NativeCCZVerifierState.code ∘ encodeState))
  let seed := cczReplaySeedState capacity (encodeState initial)
  let record (r : ℕ) := verifierReplayRecord (cczReplayContext capacity false context) r (raw r)
  let stepRecord (s r : Str) := boundedVerifierStep step r s
  have hCode (s : Option S) (hS : ∀ q ∈ s, (encodeState q).Fits wires nodes width) : (code s).length ≤ capacity := by
    cases s with
    | none =>
      change 1 ≤ nativeCCZReplayCapacity wires nodes width
      simp [nativeCCZReplayCapacity]
    | some q => exact NativeCCZVerifierState.code_fits (hS q rfl)
  have hInit : boundedVerifierStep step seed [] = code (some initial) := by
    change (step (tup [seed,[]])).take seed.length = _
    rw [hSeed]
    apply List.take_of_length_le
    exact (NativeCCZVerifierState.code_fits hInitial).trans (cvqcPrivate8_cczReplayRecord_room _ true _ [] 0)
  have hAll (rs : List ℕ) (s : Option S) (hS : ∀ q ∈ s, (encodeState q).Fits wires nodes width ∧ valid q) :
      (rs.map record).foldl stepRecord (code s) =
        code (rs.foldl (fun s r => s.bind (advance r (raw r))) s) := by
    induction rs generalizing s with
    | nil => rfl
    | cons r rs ih =>
      let next := s.bind (advance r (raw r))
      have hNext (q : S) (hq : q ∈ next) : (encodeState q).Fits wires nodes width ∧ valid q := by
        cases s with
        | none => contradiction
        | some value => exact hFit r (raw r) value (hS value rfl).1 (hS value rfl).2 q hq
      have hOne : stepRecord (code s) (record r) = code next := by
        change (step (tup [record r,code s])).take (record r).length = _
        have hStep' : step (tup [record r,code s]) = code next := by
          change step (tup [verifierReplayRecord (cczReplayContext capacity false context) r (raw r),
            encOpt (s.map (NativeCCZVerifierState.code ∘ encodeState))]) = _
          rw [hStepAt]
          cases s with
          | none => rfl
          | some q => exact hMachineAt r (raw r) q (hS q rfl).1 (hS q rfl).2
        rw [hStep']
        exact List.take_of_length_le ((hCode next (fun q hq => (hNext q hq).1)).trans (cvqcPrivate8_cczReplayRecord_room _ false _ _ _))
      simp only [List.map_cons,List.foldl_cons,hOne]
      exact ih next hNext
  rw [hr]
  change (completed.map record).foldl stepRecord (boundedVerifierStep step seed []) = _
  rw [hInit]
  exact hAll completed (some initial) (fun q hq => by cases hq; exact ⟨hInitial,hValid⟩)

/-- Replay completed original CCZ rounds from a supplied physical pad store.
This starts a target injection with the current masks of its incoming
packets already installed. -/
theorem nativeCCZSeededChronologicalReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {context : Str} {wires nodes width : ℕ}
        {advance : ℕ → Str → NativeCCZVerifierState → Option NativeCCZVerifierState},
        ∀ (valid : NativeCCZVerifierState → Prop) (initial : NativeCCZVerifierState),
        initial.Fits wires nodes width → valid initial →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          ∀ s' ∈ advance r raw s, s'.Fits wires nodes width ∧ valid s') →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          machine (tup [verifierReplayRecord context r raw,s.code]) = encOpt ((advance r raw s).map NativeCCZVerifierState.code)) →
        ∀ start horizon lengthCap (tr : List (Str × Str)),
          let capacity := nativeCCZReplayCapacity wires nodes width
          let completed := List.range (min (tr.length-start) horizon)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
          let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some initial)
          f (tup (verifierReplayTranscript start horizon (cczReplaySeedState capacity initial)
            (cczReplayContext capacity false context) lengthCap tr)) = encOpt (state.map NativeCCZVerifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZSeededMappedChronologicalReplay_polytime hMachine
  refine ⟨f,hf,?_⟩
  intro context wires nodes width advance valid initial hInitial hValid hFit hMachineAt start horizon lengthCap tr
  exact h id valid initial hInitial hValid hFit hMachineAt start horizon lengthCap tr

/-- Replay precisely the completed original CCZ rounds and their clipped
responses. Rejection is absorbing and successful states fit the fixed
arena by the dimensions and per-packet mask widths. -/
theorem nativeCCZChronologicalReplay_polytime {machine : Str → Str} (hMachine : PolyTimeComputable machine) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ {context : Str} {wires nodes width : ℕ}
        {advance : ℕ → Str → NativeCCZVerifierState → Option NativeCCZVerifierState},
        ∀ (valid : NativeCCZVerifierState → Prop), valid (NativeCCZVerifierState.initial wires nodes) →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          ∀ s' ∈ advance r raw s, s'.Fits wires nodes width ∧ valid s') →
        (∀ r raw s, s.Fits wires nodes width → valid s →
          machine (tup [verifierReplayRecord context r raw,s.code]) = encOpt ((advance r raw s).map NativeCCZVerifierState.code)) →
        ∀ start horizon lengthCap (tr : List (Str × Str)),
          let capacity := nativeCCZReplayCapacity wires nodes width
          let completed := List.range (min (tr.length-start) horizon)
          let raw (r : ℕ) := ((((tr[start+r]?).map Prod.snd).getD []).take lengthCap)
          let state := completed.foldl (fun s r => s.bind (advance r (raw r))) (some (NativeCCZVerifierState.initial wires nodes))
          f (tup (verifierReplayTranscript start horizon (cczReplaySeed capacity wires nodes)
            (cczReplayContext capacity false context) lengthCap tr)) = encOpt (state.map NativeCCZVerifierState.code) := by
  obtain ⟨f,hf,h⟩ := nativeCCZSeededChronologicalReplay_polytime hMachine
  refine ⟨f,hf,?_⟩
  intro context wires nodes width advance valid hValid hFit hMachineAt start horizon lengthCap tr
  exact h valid (NativeCCZVerifierState.initial wires nodes)
    (NativeCCZVerifierState.initial_fits wires nodes width) hValid hFit hMachineAt start horizon lengthCap tr

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedUseSuperposition


set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 2400000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private noncomputable def cvqcPrivate9_projectBasis (keep : Qubits ambient → Prop) : QState ambient →ₗ[ℂ] QState ambient where
  toFun ψ x := if keep x then ψ x else 0
  map_add' φ ψ := by
    funext x
    by_cases hx : keep x <;> simp [hx]
  map_smul' c φ := by
    funext x
    by_cases hx : keep x <;> simp [hx]

private noncomputable def cvqcPrivate9_projectNodeUseLinear (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) :
    QState ambient →ₗ[ℂ] QState ambient :=
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let h := P.roundEval_wires split tracks node member (useNodeRound i s)
  let keep (x : Qubits ambient) := ∀ r,
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) (h.symm ▸ x)) r = raw i s r
  (cvqcPrivate9_projectBasis keep).comp (nativeCircuitLinear (EvalCircuit.restrictWires E h).1)

private theorem cvqcPrivate9_projectNodeUseLinear_apply (raw : Fin 14 → UseBankReports v) (i : Fin 14) (s : Fin 10) (ψ : QState ambient) :
    P.cvqcPrivate9_projectNodeUseLinear node member split tracks raw i s ψ = P.projectNodeUse node member split tracks raw i s ψ := by
  unfold cvqcPrivate9_projectNodeUseLinear projectNodeUse
  rw [LinearMap.comp_apply,nativeCircuitLinear_apply]
  funext x
  let E := P.roundEval split tracks node member (useNodeRound i s)
  let h := P.roundEval_wires split tracks node member (useNodeRound i s)
  let keep (x : Qubits ambient) := ∀ r,
    nativeRawPacket (HonestSourceEval.evalReport E ((cczUseReadWord s).length*(3*7^v)) (h.symm ▸ x)) r = raw i s r
  unfold cvqcPrivate9_projectBasis
  by_cases hx : keep x
  · dsimp only [keep,E] at hx
    simp only [LinearMap.coe_mk,AddHom.coe_mk,if_pos hx]
  · dsimp only [keep,E] at hx
    simp only [LinearMap.coe_mk,AddHom.coe_mk,if_neg hx]

private noncomputable def cvqcPrivate9_projectOneUseLinear (raw : Fin 14 → UseBankReports v) (i : Fin 14) :
    QState ambient →ₗ[ℂ] QState ambient :=
  Fin.induction LinearMap.id (fun s F => (P.cvqcPrivate9_projectNodeUseLinear node member split tracks raw i s).comp F) (10 : Fin 11)

private theorem cvqcPrivate9_projectOneUseLinear_apply (raw : Fin 14 → UseBankReports v) (i : Fin 14) (ψ : QState ambient) :
    P.cvqcPrivate9_projectOneUseLinear node member split tracks raw i ψ =
      Fin.induction ψ (fun s χ => P.projectNodeUse node member split tracks raw i s χ) (10 : Fin 11) := by
  unfold cvqcPrivate9_projectOneUseLinear
  suffices ∀ j : Fin 11, (Fin.induction (motive := fun _ => QState ambient →ₗ[ℂ] QState ambient) LinearMap.id
      (fun s F => (P.cvqcPrivate9_projectNodeUseLinear node member split tracks raw i s).comp F) j) ψ =
      Fin.induction (motive := fun _ => QState ambient) ψ
        (fun s χ => P.projectNodeUse node member split tracks raw i s χ) j from this 10
  intro j
  induction j using Fin.induction with
  | zero => rfl
  | succ s ih =>
    simp only [Fin.induction_succ,LinearMap.comp_apply,ih,cvqcPrivate9_projectNodeUseLinear_apply]

/-- Fixed original reports define a complex-linear map on the shared core. -/
noncomputable def projectNodeUseLayerLinear (raw : Fin 14 → UseBankReports v) : QState ambient →ₗ[ℂ] QState ambient :=
  (List.finRange 14).foldr (fun i F => F.comp (P.cvqcPrivate9_projectOneUseLinear node member split tracks raw i)) LinearMap.id

theorem projectNodeUseLayerLinear_apply (raw : Fin 14 → UseBankReports v) (ψ : QState ambient) :
    P.projectNodeUseLayerLinear node member split tracks raw ψ = P.projectNodeUseLayer node member split tracks raw ψ := by
  unfold projectNodeUseLayerLinear projectNodeUseLayer
  generalize List.finRange 14 = L
  induction L generalizing ψ with
  | nil => rfl
  | cons i L ih =>
    simp only [List.foldr_cons, List.foldl_cons, LinearMap.comp_apply, ih, cvqcPrivate9_projectOneUseLinear_apply]

/-- The exact tensor formula also holds for a coherent superposition of
product inputs, including the entangled encoded outer data. Every term
uses the same chronological physical report projectors. -/
theorem projectNodeUseLayer_superposition {A : Fin 14 → Type*} [∀ i, Fintype (A i)]
    (raw : Fin 14 → UseBankReports v) (f : ∀ i, A i → RegisterBasis v (Fintype.card UseBankPacket) → ℂ)
    (c : (∀ i, A i) → ℂ) (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) :
    P.projectNodeUseLayer node member split tracks raw
        (∑ a, c a • P.useBankProduct node member (fun i => f i (a i)) η) =
      ∑ a, c a • P.useBankProduct node member
        (fun i => useBankBranch node member split tracks raw i (f i (a i))) η := by
  rw [← P.projectNodeUseLayerLinear_apply]
  simp only [map_sum,map_smul,projectNodeUseLayerLinear_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [P.projectNodeUseLayer_product node member split tracks raw (fun i => f i (a i)) η hη]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePlacedUseEncodedInput


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection
open scoped BigOperators Classical

private def cvqcPrivate10_dataAddress : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv

/-- Reindex the three encoded blocks by their fourteen transversal uses. -/
def transversalQuestions : Qubits 42 ≃ (Fin 14 → Qubits 3) :=
  (Equiv.arrowCongr cvqcPrivate10_dataAddress.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ Bool)

private theorem cvqcPrivate10_transversalQuestions_apply (a : Qubits 42) (i : Fin 14) (r : Fin 3) :
    transversalQuestions a i r = a (transversalAddress i r) := rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

private abbrev cvqcPrivate10_BankBasis (v : ℕ) := RegisterBasis v (Fintype.card UseBankPacket)

/-- The ciphertext data basis assigned to a local invocation is the exact
transversal coordinate of the original placed outer encoder output. -/
theorem useBankDataBasis (i : Fin 14) (r : Fin 3) (x : Qubits ambient) :
    (ambientPacketBasis (P.useBankPlace node member i) x).1 (useBankPacketIndex (.inl (r.natAdd 3))) =
      (ambientPacketBasis (CCZTreeNode.placePackets (cczEncoderPacket node) P.place) x).1 (transversalAddress i r) := by
  funext p
  rw [ambientPacketBasis_used,ambientPacketBasis_used,P.useBankPlace_packet]
  have h := node.parallelUseInput_encoded member i r
  exact congrArg (fun t => packetBit (x (P.place (t,finProdFinEquiv p)))) h

/-- One honest input basis column on the exact current six live packets.
The fresh child magic and independent auxiliary amplitudes are carried
by `resource` on that same full physical bank. -/
noncomputable def useBankEncodedInput (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (resource : Fin 14 → cvqcPrivate10_BankBasis v → ℂ) (i : Fin 14) (d : Qubits 3) (a : cvqcPrivate10_BankBasis v) : ℂ :=
  (∏ r : Fin 3, cipherBasis v π (keys (transversalAddress i r)) (d r)
    (a (useBankPacketIndex (.inl (r.natAdd 3))))) * resource i a

/-- Expand the exact encrypted three-block outer output and independently
supplied per-use resources in the component basis of the literal fourteen
bank placements. This includes the entangled outer-code input. -/
theorem useBankEncodedInput_superposition (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (ψ : Qubits 42 → ℂ) (resource : Fin 14 → cvqcPrivate10_BankBasis v → ℂ) (η : QState ambient) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    (fun x => encodeRegister v 42 π keys (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
      P.useBankProduct node member resource η x) =
      ∑ d : Fin 14 → Qubits 3, ψ (transversalQuestions.symm d) •
        P.useBankProduct node member (fun i => useBankEncodedInput π keys resource i (d i)) η := by
  intro place
  funext x
  unfold encodeRegister useBankProduct useBankEncodedInput
  rw [← Equiv.sum_comp transversalQuestions.symm,Finset.sum_mul,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Equiv.prod_comp cvqcPrivate10_dataAddress,Fintype.prod_prod_type,Finset.prod_mul_distrib]
  simp only [show ∀ i r, cvqcPrivate10_dataAddress (i,r) = transversalAddress i r from fun _ _ => rfl]
  simp_rw [P.useBankDataBasis node member _ _ x]
  ac_rfl

/-- The actual projected 140-command layer applied to the encrypted outer
output has the coherent sum of the fourteen independently operated local
basis columns, with no trace over surviving or consumed packets. -/
theorem projectNodeUseLayer_encodedInput (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v 42)
    (raw : Fin 14 → UseBankReports v) (ψ : Qubits 42 → ℂ) (resource : Fin 14 → cvqcPrivate10_BankBasis v → ℂ)
    (η : QState ambient) (hη : ∀ i x a, η (P.replaceUseBank node member i x a) = η x) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    P.projectNodeUseLayer node member split tracks raw
      (fun x => encodeRegister v 42 π keys (fun a (_ : Unit) => ψ a) (ambientPacketBasis place x).1 () *
        P.useBankProduct node member resource η x) =
      ∑ d : Fin 14 → Qubits 3, ψ (transversalQuestions.symm d) •
        P.useBankProduct node member
          (fun i => useBankBranch node member split tracks raw i (useBankEncodedInput π keys resource i (d i))) η := by
  intro place
  rw [P.useBankEncodedInput_superposition node member π keys ψ resource η]
  exact P.projectNodeUseLayer_superposition node member split tracks raw
    (useBankEncodedInput π keys resource) (ψ ∘ transversalQuestions.symm) η hη

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section


