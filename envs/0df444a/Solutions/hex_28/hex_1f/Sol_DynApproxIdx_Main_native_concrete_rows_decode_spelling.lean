-- Prove2me | solution 1 for DynApproxIdx.Main.native_concrete_rows_decode_spelling
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T02:34:01.061863+00:00
-- url     : https://prove2.me/submissions/d9a1bf60-a112-4e85-81f7-e4339f5de7b6

import Definitions.hex_9b.hex_bb.Def_DynApproxIdx_Main_NativeConcreteRowsDecodeSpelling
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

open DynApproxIdx.Main
open NativeConcreteRowsDecodeSpelling NativeConcreteReplacementRows NativeReplacementTree
open NativeFaithfulExtend NumericParsePass

theorem solution : NativeConcreteRowsDecodeSpelling.Spec := by
  intro t xs L symbols hspell
  have hids := (native_concrete_replacement_rows t xs).2.2
  have hdecode : ∀ ids syms, List.Forall₂ (fun i a => L[i]? = some a) ids syms →
      ids.map (vocDec L) = syms := by
    intro ids syms hrel
    induction hrel with
    | nil => rfl
    | @cons i a ids syms hit tail ih => simp [vocDec, hit, ih]
  have hdecoded : (pack t xs).1.map (vocDec L) = symbols := by
    exact hdecode _ _ (by simpa [spells] using hspell)
  calc
    (namedRows t xs).map (fun r => vocDec L r.2) =
        ((namedRows t xs).map Prod.snd).map (vocDec L) := by simp [List.map_map]
    _ = (pack t xs).1.map (vocDec L) := by rw [hids]
    _ = symbols := hdecoded

