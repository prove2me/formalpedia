-- Prove2me | Definitions.hex_32.hex_c7.Def_DynApproxIdx_Main_NativeFirstRawEditLink
-- name    : DynApproxIdx_Main_NativeFirstRawEditLink
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:50:20.457708+00:00
-- url     : https://prove2.me/theorems/32c71757-ebe2-5c0a-9572-4f64c433816e
-- title:
--   The first raw insertion on the bit-vector RAM
-- statement:
--   An installed fixed command realizes the bounded first insertion on the word RAM under the entry and word width hypotheses. Its endpoint exposes the dictionary root and the raw image. The trace preserves input, output and the protected heap cells, and bounds the program counter, time, occupied space and coin cursor at every prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeFirstRawEditRun

namespace DynApproxIdx.Main.NativeFirstRawEditLink
open DynBrooks RangeTree.RAM
open NativeFallbackWindowCapacity (arena inverse initialTop perEdit Room)
open NativeEnterRejectedMode (width middle descriptor)
open NativeLetterIngress (Edit duration)
open NativeRawBaseEditMeaning (replacement edited)
open SignatureArena (spliceTicks)
open FixedScaleController (header directory)
open NativeRejectedHardQuery (flagCell)

abbrev command := NativeFirstRawEdit.run

def code (pc : ℕ) := command.emit.code pc

def work : ℕ := (command.emit.size+2)*
  (14+(duration none none (.insertion 0)+35+spliceTicks none (replacement (.insertion 0) 0) 0 0))

def Width (sc w : ℕ) : Prop := 8*(command.degree+1)*Nat.clog 2 (sc+3) ≤ w

structure Input {w : ℕ} (s a : ℕ) (c : Config w) : Prop where
  input : c.input = []
  tag : (c.mem 4).toNat = 0
  position : (c.mem 45).toNat = 0
  letter : (c.mem 46).toNat = a
  scale : (c.mem (header+1)).toNat = s
  length : (c.mem (header+3)).toNat = 0
  dictionary : (c.mem (header+9)).toNat = 0
  root : (c.mem directory).toNat = 0
  flag : (c.mem flagCell).toNat = 0

/-- Link the concrete first-insertion source trace and frame to the surrounding
program, including its endpoint at the first instruction after the command. -/
def Spec : Prop :=
  ∀ (s sc M N a w : ℕ) (P : Program) (η : ℕ → BitVec w) (pc : ℕ) (c : Config w),
    let e := Edit.insertion a
    let U := arena s
    let inv := inverse s
    let top := initialTop s
    Room s sc M N → 1 ≤ N → a ≤ sc → s < cap sc →
    Input s a c → Width sc w → c.pc = pc → At P pc (code pc) →
    ∃ (ticks endAt id : ℕ) (z : NatState) (L : List ParseSymbol),
      let d := DynBrooks.run P η c ticks
      ticks ≤ work ∧ d.pc = pc+command.emit.size ∧ Matches z (view d) ∧
      endAt+18 ≤ top+perEdit s M ∧ endAt ≤ width U ∧ L.length = 1 ∧
      0 < (d.mem (header+9)).toNat ∧
      NativeRejectedLive.Live (cap sc) U inv (e.radix 3) endAt (e.dictionary none)
        L (edited e none 0 id) [a] z ∧
      d.input = [] ∧ d.output = c.output ∧
      (∀ j, 128 ≤ j → j ∉ NativeFirstRawEdit.layout.map Prod.fst →
        j ≠ flagCell →
        ¬ NativeRunRejectedEdit.writes (width U) inv (middle U) (descriptor U) top endAt id j →
        z.mem j = (c.mem j).toNat) ∧
      (∀ j < ticks, pc ≤ (DynBrooks.run P η c j).pc ∧
        (DynBrooks.run P η c j).pc < pc+command.emit.size ∧
        ¬ IsCompleted P (DynBrooks.run P η c j)) ∧
      ∀ j ≤ ticks, (DynBrooks.run P η c j).coinPos = c.coinPos ∧
        usedCells (DynBrooks.run P η c j) ≤ usedCells c+j

end DynApproxIdx.Main.NativeFirstRawEditLink


