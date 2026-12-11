-- Prove2me | Definitions.hex_1d.hex_0e.Def_DynApproxIdx_Main_NativeStoredFallbackArguments
-- name    : DynApproxIdx_Main_NativeStoredFallbackArguments
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:51:52.492553+00:00
-- url     : https://prove2.me/theorems/1d0eeb65-8de1-59d5-a257-04a22dda0b7d
-- title:
--   Bind exact fallback to a query pattern already consumed from the input
-- statement:
--   The native command reloads the snapshot controls and decodes the query arguments while using the resident raw pattern. It leaves the remaining input untouched.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0d.hex_2b.Def_DynApproxIdx_Main_NativeFallbackQueryInput

namespace DynApproxIdx.Main.NativeStoredFallbackArguments
open RangeTree.RAM
open NativeFallbackQueryInput (bind decode Input)
open NativeNumericFormation (wordsAt)
open NativeRawSearch (Args)

def program (frame : ℕ) := Cmd.seq (bind frame) decode

def Spec : Prop :=
  (∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P : List ℕ) (s : NatState),
    Input R frame a b tmp root inv k n κ P s.input {s with input:=P++s.input} → wordsAt s.mem a P →
    ∃ d,BEval R (program frame) s 11 d ∧ Args d k P.length n (reportingKind κ) ∧
      d.mem 16=a ∧ d.mem 17=b ∧ d.mem 37=tmp ∧ d.mem 40=root ∧ d.mem 48=inv ∧
      d.mem 31=(if ShortWindow.canEdit κ then 1 else 0) ∧ wordsAt d.mem a P ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉NativeFallbackQueryInput.scratch → d.mem j=s.mem j) ∧ ∀frame,(program frame).room
end DynApproxIdx.Main.NativeStoredFallbackArguments


