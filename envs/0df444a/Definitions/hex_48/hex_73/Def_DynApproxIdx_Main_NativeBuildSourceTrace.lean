-- Prove2me | Definitions.hex_48.hex_73.Def_DynApproxIdx_Main_NativeBuildSourceTrace
-- name    : DynApproxIdx_Main_NativeBuildSourceTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:52:08.103572+00:00
-- url     : https://prove2.me/theorems/4873c6da-a67d-5a8e-952e-12cf735364b3
-- title:
--   Relate paused build slices to the ordinary source word RAM
-- statement:
--   A paused build trace simulates exactly the same number of consecutive source instructions on the visible heap and virtual registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_d1.hex_e7.Def_DynApproxIdx_Main_NativeRunBuildQuantum

namespace DynApproxIdx.Main.NativeBuildSourceTrace
open DynBrooks RangeTree.RAM
open NativeSharedBuildStep (image visible decode)
open NativeRunBuildQuantum (Trace)

def Encodes (P : Program) (ops : List NativeSharedBuildStep.Op) :=
  ∀ (i : ℕ) o,ops[i]?=some o → ∃ p,P[i]?=some p ∧ decode p=some o

def Represents {w : ℕ} (f : ℕ) (u : State w) (s : Config w) :=
  (u.mem f).toNat=s.pc ∧ ∀i,visible f i → s.mem i=image f u i

def Spec : Prop :=
  ∀ (w f n : ℕ) (P : Program) (ops : List NativeSharedBuildStep.Op) (η : ℕ → BitVec w)
    (u d : State w) (s : Config w),
      128 ≤ f → Encodes P ops → Trace f ops n u d → Represents f u s →
      Represents f d (run P η s n) ∧ (run P η s n).input=s.input ∧
        (run P η s n).output=s.output ∧ (run P η s n).coinPos=s.coinPos
end DynApproxIdx.Main.NativeBuildSourceTrace


