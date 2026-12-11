-- Prove2me | Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
-- name    : DynApproxIdx_Main_NativeRejectedLive
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:10:38.125822+00:00
-- url     : https://prove2.me/theorems/0382cf28-44ec-5550-9f76-a0ce491e09fc
-- title:
--   The live raw text of the fallback mode and readiness of its next edit
-- statement:
--   In the fallback mode, the sticky flag, the eight-word configuration, the arena cursor, the dictionary, the raw base tree of the current text and its inverse and width planes make the next valid edit ready for the native rejected edit, given room below the width plane.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e9.hex_4d.Def_DynApproxIdx_Main_NativeRunRejectedEdit
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode
import Definitions.hex_ce.hex_97.Def_DynApproxIdx_Main_NativeReadyRejectedQuery

namespace DynApproxIdx.Main.NativeRejectedLive
open RangeTree.RAM SignatureArena OrderedNameTable MeasuredSequence
open NativeLetterIngress (Edit rootAt highAt entries inverseAt allocated)
open NativeRawBaseEditMeaning (replacement)
open NativePatchRelay (widthPlane)
open NumericParsePass (models spells)
open FixedScaleController (header directory)
open NativeFallbackEditFrame (base)
open NativeRejectedHardQuery (flagCell)
open NativeNumericFormation (wordsAt)
open NativeEnterRejectedMode (width middle descriptor scratch config)
open NativeRunRejectedEdit (spliceScale)

/-- The live raw text of the fallback mode. The sticky flag is set, the eight-word fallback
configuration at cells 141–148 mirrors the text root at cell 160, and the arena cursor,
dictionary root and radix are at cells 136–138. The raw base tree spells the current text over
the shared vocabulary, whose inverse and width planes are the fallback configuration's. -/
structure Live (R U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table) (T : List ℕ)
    (s : NatState) : Prop where
  scale : 256 ≤ U ∧ descriptor U+6 ≤ inv ∧ scratch U inv+28 < R
  arena : 160 < top ∧ 3 ≤ B ∧ L.length+8 ≤ U
  config : wordsAt s.mem base (config U inv (s.mem directory))
  flag : s.mem flagCell=1
  cursor : s.mem 136=top ∧ s.mem 138=B ∧ s.mem (header+3)=T.length ∧ s.mem (header+7)=U
  dict : rootAt B R top s (s.mem 137) (t.map encode) ∧ highAt s (s.mem 137) (t.map encode)
  model : models t L
  tree : rootAt B R top s (s.mem directory) (old.map encode) ∧ highAt s (s.mem directory) (old.map encode)
  sound : Sound orderOps old ∧ optCount old=T.length
  text : spells L ((entries (old.map encode)).map Prod.snd) (T.map ParseSymbol.letter)
  inverse : inverseAt inv s.mem L
  widths : widthPlane (width U) s.mem L
  raw : (∀a∈T,a<R) ∧ T.length+1 < R ∧ inv+L.length+2 < R

/-- The next fallback edit is ready on the live raw text when the edit is valid, its radix
fits, and the remaining arena below the width plane holds its allocation. -/
def Spec : Prop :=
  ∀ (R U inv B top i : ℕ) (t : Table) (L : List ParseSymbol) (old : Table) (T : List ℕ) (e : Edit) (s : NatState),
    Live R U inv B top t L old T s →
    (e.operation i).Valid T → (e.radix B)^3 < R →
    top+allocated t e+NativeRawBaseReplacement.used e+1100*(spliceScale T.length e.newLength)^2 ≤ width U →
    (∀id<L.length+1,top+allocated t e+NativeRawBaseReplacement.used e+
      spliceWords old (replacement e id) i e.oldLength ≤ width U) →
    s.mem 4=e.tag → s.mem 45=i → e.rawInput s →
    NativeRunRejectedEdit.Input R B top (NativeEnterRejectedMode.pattern U inv) (NativeEnterRejectedMode.snapshot U inv)
      (scratch U inv) (width U) (middle U) (descriptor U) inv (s.mem directory) i t L e old T s
end DynApproxIdx.Main.NativeRejectedLive


