-- Prove2me | Definitions.hex_db.hex_c2.Def_BridgeV2_TMRule
-- name    : BridgeV2_TMRule
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T07:33:16.668023+00:00
-- url     : https://prove2.me/theorems/dbc233b9-1ebe-5f9f-9457-e730adea6d1a
-- title:
--   Corrected OAI-to-multitape bridge machine
-- statement:
--   This corrected version of the OAI-to-multitape bridge fixes two defects of the first draft: the start state is the initialization phase $\mathsf{inr}(0)$ rather than the simulation phase, and at the start symbol $\triangleright$ the machine preserves non-left moves instead of freezing the head. The transition function is exposed as the top-level definition $\mathrm{bridgeDelta}$, and projection lemmas identify the machine fields with the layout data. The machine first copies $x\#y$ from the reserved input strip into the R strip of $inp$, then simulates the OAI rule with one bridge step per OAI step, and finally copies the output. Formalization Note: `mkBridge` satisfies all five structural obligations of `MultitapeTM`; `mkBridge_delta`, `mkBridge_qStart`, and the field lemmas make phase-by-phase reasoning possible.

import Mathlib
import Definitions.hex_9f.hex_87.Def_OAIIntMulTapeModel
import Definitions.hex_47.hex_ff.Def_IntMul_MultitapeModel
import Definitions.hex_32.hex_d7.Def_BridgeLayout

namespace OAI.Computability.IntegerMultiplication

namespace BridgeV2

open OAI.Computability.IntegerMultiplication.TM
open OAI.Computability.IntegerMultiplication.Bridge
open IntMul

set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable def bridgeDelta {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I) :
    ((Q × (I → Bool)) ⊕ Fin 9) → (Fin L.k → BSym A) →
      ((Q × (I → Bool)) ⊕ Fin 9) × (Fin L.k → BSym A × IntMul.Move) := by
  classical
  let idxR : I → Fin L.k := L.idxR
  let idxL : I → Fin L.k := L.idxL
  let symZero : BSym A := some (bit false, false)
  let symOne : BSym A := some (bit true, false)
  exact fun q a =>
      let stayAll : Fin L.k → BSym A × IntMul.Move := fun j => (a j, .stay)
      let finalDest : (Fin L.k → BSym A × IntMul.Move) →
          (Fin L.k → BSym A × IntMul.Move) := fun d => fun j =>
        if a j = none then (none, if (d j).2 = IntMul.Move.left then IntMul.Move.stay else (d j).2) else d j
      match q with
      | Sum.inr c =>
        if hc0 : c = 0 then
          (Sum.inr 1, finalDest (fun j => if j = L.inTape then (a j, .right)
            else if j = idxR inp then (a j, .right) else (a j, .stay)))
        else if hc1 : c = 1 then
          let x := bcontent blank (a L.inTape)
          (Sum.inr 2, finalDest (fun j => if j = L.inTape then (a j, .right)
            else if j = idxR inp then (some (x, true), .right) else (a j, .stay)))
        else if hc2 : c = 2 then
          let x := bcontent blank (a L.inTape)
          if hb : x = blank then
            (Sum.inr 3, stayAll)
          else
            (Sum.inr 2, finalDest (fun j => if j = L.inTape then (a j, .right)
              else if j = idxR inp then (some (x, false), .right) else (a j, .stay)))
        else if hc3 : c = 3 then
          if a (idxR inp) = none then
            (Sum.inr 4, stayAll)
          else
            (Sum.inr 3, finalDest (fun j => if j = idxR inp then (a j, .left) else (a j, .stay)))
        else if hc4 : c = 4 then
          (Sum.inr 5, finalDest (fun j => if j = L.inTape ∨ j = L.outTape then (a j, .stay)
            else (a j, .right)))
        else if hc5 : c = 5 then
          (Sum.inl (start, fun _ => false), finalDest (fun j =>
            if j = L.inTape ∨ j = L.outTape then (a j, .stay)
            else (some (bcontent blank (a j), true), .stay)))
        else if hc6 : c = 6 then
          if a (idxR out) = none then
            (Sum.inr 7, finalDest (fun j => if j = idxR out then (a j, .right)
              else if j = L.outTape then (a j, .right) else (a j, .stay)))
          else
            (Sum.inr 6, finalDest (fun j => if j = idxR out then (a j, .left) else (a j, .stay)))
        else if hc7 : c = 7 then
          let x := bcontent blank (a (idxR out))
          if hxt : x = bit true then
            (Sum.inr 7, finalDest (fun j => if j = L.outTape then (symOne, .right)
              else if j = idxR out then (a j, .right) else (a j, .stay)))
          else if hxf : x = bit false then
            (Sum.inr 7, finalDest (fun j => if j = L.outTape then (symZero, .right)
              else if j = idxR out then (a j, .right) else (a j, .stay)))
          else
            (Sum.inr 8, stayAll)
        else
          (Sum.inr 8, stayAll)
      | Sum.inl st =>
        let oq := st.1
        let side := st.2
        match m oq (fun i => bcontent blank (a (if side i then idxL i else idxR i))) with
        | none => (Sum.inr 6, stayAll)
        | some (oq', ops) =>
          let side' : I → Bool := fun i =>
            let f := bflag (a (if side i then idxL i else idxR i))
            match (ops i).2 with
            | .left => if !side i && f then true else side i
            | .right => if side i && f then false else side i
            | .stay => side i
          let newDest : Fin L.k → BSym A × IntMul.Move := fun j =>
            if j = L.inTape ∨ j = L.outTape then (a j, .stay)
            else match L.bandOf j with
            | none => (a j, .stay)
            | some (i, sd) =>
              if hsd : sd = side i then
                let f := bflag (a (if sd then idxL i else idxR i))
                let w : BSym A := some ((ops i).1, f)
                let mv : IntMul.Move :=
                  if sd then
                    match (ops i).2 with
                    | .left => .right
                    | .right => if f then .stay else .left
                    | .stay => .stay
                  else
                    match (ops i).2 with
                    | .left => if f then .stay else .left
                    | .right => .right
                    | .stay => .stay
                (w, mv)
              else (a j, .stay)
          (Sum.inl (oq', side'), finalDest newDest)

noncomputable abbrev mkBridge {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit)
    (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank)
    (hsepblank : sep ≠ blank) : MultitapeTM := by
  classical
  let ℓ := Fintype.card I
  let idxR : I → Fin L.k := L.idxR
  let idxL : I → Fin L.k := L.idxL
  let symBlank : BSym A := some (blank, false)
  let symStart : BSym A := none
  let symZero : BSym A := some (bit false, false)
  let symOne : BSym A := some (bit true, false)
  let symSep : BSym A := some (sep, false)
  have hidxR0 : ∀ i : I, idxR i ≠ L.inTape := by
    intro i
    exact L.idxR_ne_zero i
  have hidxL0 : ∀ i : I, idxL i ≠ L.inTape := by
    intro i
    exact L.idxL_ne_zero i
  let δ : ((Q × (I → Bool)) ⊕ Fin 9) → (Fin L.k → BSym A) →
      ((Q × (I → Bool)) ⊕ Fin 9) × (Fin L.k → BSym A × IntMul.Move) :=
    bridgeDelta L bit sep blank inp out start m
  refine
  { Sym := BSym A
    instFintypeSym := inferInstance
    blank := symBlank
    startSym := none
    zero := symZero
    one := symOne
    sep := symSep
    syms_distinct := ?_
    K := (Q × (I → Bool)) ⊕ Fin 9
    instFintypeK := inferInstance
    qStart := Sum.inr 0
    qHalt := Sum.inr 8
    start_ne_halt := ?_
    k := L.k
    two_le_k := ?_
    δ := δ
    start_preserved := ?_
    start_only_at_start := ?_
    halt_fixed := ?_
    input_readonly := ?_ }
  · have hb0 : blank ≠ bit false := (hbitblank false).symm
    have hb1 : blank ≠ bit true := (hbitblank true).symm
    have hs0 : sep ≠ bit false := (hbitsep false).symm
    have hs1 : sep ≠ bit true := (hbitsep true).symm
    have h01 : bit false ≠ bit true := fun h => Bool.noConfusion (hbit h)
    simp [symBlank, symStart, symZero, symOne, symSep, hb0, hb1, hsepblank, hs0, hs1, h01,
      hbitsep, hsepblank.symm]
  · simp
  · dsimp [Layout.k]
    omega
  · -- start_preserved
    intro q a i hai
    have hai' : a i = none := by simpa [symStart] using hai
    cases q with
    | inr c =>
      fin_cases c <;> dsimp [δ, bridgeDelta] <;> repeat' first | split_ifs | simp_all [hai']
    | inl st =>
      dsimp [δ, bridgeDelta]
      split <;> repeat' first | split_ifs | simp_all [hai']
  · -- start_only_at_start
    intro q a i hai
    have hai' : a i ≠ none := by simpa [symStart] using hai
    cases q with
    | inr c =>
      fin_cases c <;> dsimp [δ, bridgeDelta] <;> repeat' first | split_ifs | simp_all [hai']
    | inl st =>
      dsimp [δ, bridgeDelta]
      split
      · simp_all [hai']
      · rename_i hm
        cases hband : L.bandOf i <;> repeat' first | split_ifs | simp_all [hai']
  · -- halt_fixed
    simp [δ, bridgeDelta]
  · -- input_readonly
    intro q a
    change ((δ q a).2 L.inTape).1 = a L.inTape
    cases q with
    | inr c =>
      fin_cases c <;> dsimp [δ, bridgeDelta] <;> repeat' first | split_ifs | (simp_all [hidxR0, hidxL0, L.inTape_ne_outTape] <;> try omega)
    | inl st =>
      dsimp [δ, bridgeDelta]
      split <;> repeat' (first | split_ifs | simp_all [hidxR0, hidxL0, L.inTape_ne_outTape] <;> try omega)

lemma mkBridge_inTape {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).inTape = L.inTape := by
  ext
  rfl

lemma mkBridge_outTape {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).outTape = L.outTape := by
  ext
  rfl

lemma mkBridge_blank {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).blank =
      (some (blank, false) : BSym A) := rfl

lemma mkBridge_startSym {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).startSym =
      (none : BSym A) := rfl

lemma mkBridge_bitSym {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) (b : Bool) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).bitSym b =
      (some (bit b, false) : BSym A) := by
  cases b <;> rfl

lemma mkBridge_sep {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).sep =
      (some (sep, false) : BSym A) := rfl

lemma mkBridge_delta {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).δ =
      bridgeDelta L bit sep blank inp out start m := rfl

lemma mkBridge_qStart {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) :
    (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).qStart =
      (Sum.inr 0 : (Q × (I → Bool)) ⊕ Fin 9) := rfl

end BridgeV2
end OAI.Computability.IntegerMultiplication


