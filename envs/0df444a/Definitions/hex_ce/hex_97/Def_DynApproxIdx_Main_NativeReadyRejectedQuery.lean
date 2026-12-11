-- Prove2me | Definitions.hex_ce.hex_97.Def_DynApproxIdx_Main_NativeReadyRejectedQuery
-- name    : DynApproxIdx_Main_NativeReadyRejectedQuery
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:02:32.104471+00:00
-- url     : https://prove2.me/theorems/ce975b38-2b13-598b-9f97-683780210ac1
-- title:
--   Derive raw fallback query readiness from the stored live image
-- statement:
--   A physically coherent fallback frame and live raw tree supply every precondition of the pattern reader and snapshot verifier. The disjoint buffers protect the tree and letter inverse table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeReadyRejectedQuery
open RangeTree.RAM
open NativeEnterRejectedMode (pattern snapshot scratch config)
open NativeFallbackEditFrame (base)
open NativeNumericFormation (wordsAt)
open NativeLetterIngress (rootAt highAt entries inverseAt)
open NumericParsePass (spells)
open NativeApproximatePath (paths)

structure Input (R U B top inv root k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T tail : List ℕ) (κ : QKind) (s : NatState) : Prop where
  layout : 256 ≤ U ∧ 128 ≤ inv ∧ top ≤ inv ∧ names.length ≤ U ∧ P.length < U ∧ T.length < U ∧ scratch U inv+28 < R
  fits : root < R ∧ k < R ∧ paths (ShortWindow.canEdit κ) k < R
  configWords : wordsAt s.mem base (config U inv root)
  tree : rootAt B R top s root x
  treeHigh : highAt s root x
  spellsText : spells names ((entries x).map Prod.snd) (T.map ParseSymbol.letter)
  inverse : inverseAt inv s.mem names
  rawWords : (∀j∈P,j < R) ∧ (∀j∈T,j < R)
  registers : s.mem 0=P.length ∧ s.mem 4=2+κ.code ∧ s.mem 5=T.length ∧ s.mem 6=k
  supplied : s.input=P++tail

def Spec : Prop :=
  ∀ (R U B top inv root k : ℕ) (x : Option SignatureArena.Bin) (names : List ParseSymbol)
    (P T tail : List ℕ) (κ : QKind) (s : NatState),
    Input R U B top inv root k x names P T tail κ s →
    NativeFallbackQueryHandler.Input R base B top root inv (pattern U inv) (snapshot U inv) (scratch U inv) k x names P T tail κ s
end DynApproxIdx.Main.NativeReadyRejectedQuery


