-- Prove2me | Definitions.hex_fa.hex_93.Def_DynApproxIdx_Main_NativeBootFixedScaleInvariant
-- name    : DynApproxIdx_Main_NativeBootFixedScaleInvariant
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:50:31.421375+00:00
-- url     : https://prove2.me/theorems/fa9331dd-98ac-587d-9d9c-56c0f36d62ba
-- title:
--   Initialize the fixed-scale operation invariant on the actual assembled machine
-- statement:
--   Initialization starts from an empty RAM and finishes at the next operation read with the exact header, row directory and coin cursor. Its time and peak space are linear in the scale.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_21.hex_cd.Def_DynApproxIdx_Main_NativeDirectFixedScaleInvariant

namespace DynApproxIdx.Main.NativeBootFixedScaleInvariant
open DynBrooks RangeTree.RAM
open FixedScaleController (initProgram rectangleBase arenaSize levels Initialized observe)
open FixedScaleDispatch (machine startPc)
open NativeDirectFixedScaleInvariant (Image Invariant)
open NativeRestrictedTrace (Trace)

def Spec : Prop :=
  ∀ (b power : ℕ), ∃ (d C : ℕ),0 < C ∧
    ∀ (scale k w : ℕ) (updates queries : ℕ→Program) (σ : List Op) (image : Image w) (η : ℕ→BitVec w),
      2 ≤ scale → k ≤ scale → d*Nat.clog 2 (scale+3) ≤ w →
      (∀z,Initialized b power k scale (observe (initConfig w [k,scale])) (observe z) →
        z.coinPos=0 → image [] [] 0 z.mem) →
      let P:=machine b power updates queries
      ∃ (ticks : ℕ) (z : Config w),ticks ≤ C*scale ∧
        Trace P η (initConfig w [k,scale]) z ((C : ℝ)*scale) ticks ∧
        Invariant image σ k (startPc b power) 0 z
end DynApproxIdx.Main.NativeBootFixedScaleInvariant


