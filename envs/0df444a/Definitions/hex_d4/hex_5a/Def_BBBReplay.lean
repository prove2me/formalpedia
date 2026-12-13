-- Prove2me | Definitions.hex_d4.hex_5a.Def_BBBReplay
-- name    : BBBReplay
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:26:20.614032+00:00
-- url     : https://prove2.me/theorems/d45a1e07-6758-53df-92f5-ff3a46dc8854
-- title:
--   B module BB.Replay
-- statement:
--   Busy Beaver startup certificate: from a blank tape, the packed 191-state machine reaches the complete PC 22 frame (including unary registers, padding and finite right tail) in 15,940 physical transitions, and the finite window replay identities for the 3,379 live source sites check by kernel reduction. This is a finite simulation certificate only; the implication N_ZFC <= 191 rests on the arithmetic-soundness assumption, kept explicit and not asserted here. mvp593/math busy-beaver-zfc (ZF191, reduction of Chang's ZF192).
-- source:
--   mvp593/math busy-beaver-zfc/zf191 kernel (Apache-2.0). Retargeted Lean 4.37.0-rc1 -> v4.33.1 (Mathlib 0df444a); decide proofs unchanged.

import Lean

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Replay191

/-- Twelve bits per row, least significant first: write bit, right bit,
    then the new state. A trace may never read outside the 47-cell window. -/
def walk (table : Nat) (endPos endQ : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel+1, q, pos, word =>
    if q≥191 || pos≥47 then none else
    let b := (word >>> pos) % 2
    let a := (table >>> (12*(2*q+b))) % 4096
    let t := a/4
    let next := if a/2 % 2 = 1 then pos+1 else if pos=0 then 47 else pos-1
    let word' := if a%2=b then word else word ^^^ (1 <<< pos)
    if next≥47 then none else
    if next=endPos && t=endQ then some word' else
    if (endPos=47 && t=endQ) then some word' else
    if next=0 && endPos=0 then none else
    walk table endPos endQ fuel t next word'

/-- Jump and halt paths. -/
def jump (tab word dest : Nat) :=
  walk tab 38 156 150 156 38 word == some dest
def stop (tab word : Nat) := (walk tab 47 191 150 156 38 word).isSome

/-- The selector has to arrive on the leftmost guard on its first visit
    to position zero. Each arithmetic return must restore the successor
    window at the physical root. -/
def arithmetic (tab word sel success : Nat) (zero : Option Nat) : Bool :=
  match walk tab 0 sel 150 156 38 word with
  | none => false
  | some w =>
    w%2 == 1 && walk tab 38 156 150 116 1 w == some success &&
    match zero with
    | none => true
    | some z => walk tab 38 156 150 128 1 w == some z

end Replay191


