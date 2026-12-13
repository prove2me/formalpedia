-- Prove2me | Definitions.hex_95.hex_04.Def_DynApproxIdx_Main_NativeBoundedFallbackLiveLongPhysical
-- name    : DynApproxIdx_Main_NativeBoundedFallbackLiveLongPhysical
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:11:38.055482+00:00
-- url     : https://prove2.me/theorems/95049215-e9d9-5b12-bcad-4ac263f34745
-- title:
--   Live-state physical streaming fallback for oversized queries
-- statement:
--   A live fallback index and the residual query header provide exactly the bounded-reader state required by the fixed-space physical drain theorem when the pattern exceeds the Hamming or edit-distance occurrence cutoff.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; fixed-space fallback for oversized patterns.

import Definitions.hex_46.hex_07.Def_DynApproxIdx_Main_NativeBoundedFallbackInputFromLive
import Definitions.hex_44.hex_d6.Def_DynApproxIdx_Main_NativeStreamingLongFallbackPhysical

namespace DynApproxIdx.Main.NativeBoundedFallbackLiveLongPhysical
open DynBrooks RangeTree.RAM SignatureArena OrderedNameTable
open NativeBoundedFallbackQueryInput (cutoff)
open NativeStreamingLongFallbackPhysical (program)
open NativeEnterRejectedMode (pattern snapshot scratch)
open NativeFallbackEditFrame (base)

def Spec : Prop :=
  ∀ (σ bits U inv B top k : ℕ) (t : Table) (L : List ParseSymbol) (old : Table)
    (T P tail : List ℕ) (κ : QKind) (s u : NatState),
    @DynApproxIdx.Main.NativeRejectedLive.Live (cap σ) U inv B top t L old T s → top ≤ inv → T.length + k ≤ U →
    (∀j∈P,j<cap σ) → P.length<cap σ → k<cap σ →
    s.mem FixedScaleController.directory<cap σ →
    u.input=P++tail → u.mem 0=P.length →
    u.mem 4=FixedScaleDispatch.tag (.qry κ P) → u.mem 5=T.length → u.mem 6=k →
    (∀j,128≤j → u.mem j=s.mem j) → cutoff κ T.length k<P.length →
    (8*((program).degree+1))*Nat.clog 2 (σ+3)≤bits →
    ∀ (R : Program) (η : ℕ→BitVec bits) (pc : ℕ) (c : Config bits),
      c.pc=pc → At R pc ((program).emit.code pc) → Matches u (view c) →
      ∃ (ticks : ℕ), ticks≤((program).emit.size+2)*(3*P.length+3) ∧
        AnswerOK k P T [] κ ∧
        let d:=run R η c ticks
        d.pc=pc+(program).emit.size ∧ d.input=tail ∧ d.output=c.output ∧
        (∀j,128≤j → (d.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks,¬IsCompleted R (run R η c j)) ∧
        ∀j≤ticks,(run R η c j).coinPos=c.coinPos ∧
          usedCells (run R η c j)≤usedCells c+128
end DynApproxIdx.Main.NativeBoundedFallbackLiveLongPhysical


