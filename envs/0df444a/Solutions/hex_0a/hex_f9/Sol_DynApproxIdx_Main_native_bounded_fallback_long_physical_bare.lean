-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_long_physical_bare
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T18:23:38.960636+00:00
-- url     : https://prove2.me/submissions/9e00ec49-98ed-408a-b723-c9f1001d76c8

import Definitions.hex_c7.hex_39.Def_DynApproxIdx_Main_NativeBoundedFallbackLongPhysicalBare
import Theorems.hex_25.hex_2b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_long_keep_bare
import Theorems.hex_2d.hex_9b.Thm_DynApproxIdx_Main_native_bounded_fallback_query_ram
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackLongPhysicalBare
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAM (fallbackTime)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem solution : NativeBoundedFallbackLongPhysicalBare.Spec := by
  intro σ bits frame a b tmp root inv k n P T tail κ s input nEq long wide R η pc c pcEq code start
  subst n
  have room : (command frame).room := native_bounded_fallback_query_ram.2 frame
  obtain ⟨ramTicks,q,ramBound,ramEval,answer,tailQ,outQ,keepQ⟩ :=
    native_bounded_fallback_query_long_keep_bare (cap σ) frame a b tmp root inv k T.length P T tail κ s input rfl long
  obtain ⟨ticks,tickBound,pcEnd,matchesOut,progress,usage⟩ :=
    native_command_link (command frame) room σ bits wide s q ramTicks ramEval R η pc c pcEq code start
  refine ⟨ticks,?_,answer,?_⟩
  · exact Nat.le_trans tickBound (Nat.mul_le_mul_left _ ramBound)
  · dsimp
    refine ⟨pcEnd, ?_, ?_, ?_, ?_, usage⟩
    · exact matchesOut.input.trans tailQ
    · calc
        (run R η c ticks).output=q.output := matchesOut.output
        _=s.output := outQ
        _=c.output := by simpa [view] using start.output.symm
    · intro j hj
      calc
        ((run R η c ticks).mem j).toNat=q.mem j := matchesOut.mem j (Or.inr hj)
        _=s.mem j := keepQ j hj
        _=(c.mem j).toNat := (start.mem j (Or.inr hj)).symm
    · intro j hj
      exact (progress j hj).2.2
