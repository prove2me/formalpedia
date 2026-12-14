-- Prove2me | Definitions.hex_55.hex_9b.Def_DynApproxIdx_Main_ActualBodies18
-- name    : DynApproxIdx_Main_ActualBodies18
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T14:54:56.250891+00:00
-- url     : https://prove2.me/theorems/559b1c09-0317-5c48-8f85-3949a4f75bcd
-- title:
--   Edit-body certificate at exponent four and $K = \max(C_0,10^{24})$
-- statement:
--   The edit-side certificate of the fixed-scale dynamic approximate text index at exponent four: the same body-equality, published-certificate and slack fields as the published `ActualBodiesAt17`, with the cell allowance `countingK18 C₀ * s * F * L^4` and the image `finalUniformImage18`.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; counting constant corrected by the machine-checked clock audit of the published directory charge.

import Definitions.hex_af.hex_f2.Def_DynApproxIdx_Main_ActualBodies17
import Definitions.hex_94.hex_5d.Def_DynApproxIdx_Main_D02Assembly18At

set_option autoImplicit false

/-!
The E17 actual-body certificate at the corrected clock parameters: exponent four
and `K = max C₀ 10^24`.

Literally the E17 structure with one change: the `Handoff` space is
`countingK18 C₀ * s * F * L^4` instead of `countingK17 C₀ * s * F * L^3`, and the
image is named `finalUniformImage18` (definitionally `finalUniformImage17`).
Every other field -- the `Live` witness, the cell bound at `growthBudget17`, the
prefix limit, and the directory envelope `directory + slack ≤
nativeDirectoryEnvelope17 s` -- is unchanged, because none of them mentions
`K`.  Definitions only; no execution is asserted.
-/

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open FixedScaleDispatch (machine startPc endPc charge overhead)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeAssembleCoinFixedScale (Handoff)
open NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open Wave9RouteA (editOfOp)
open Wave12Counting
open Wave12Edit
open Wave14Counting
open Wave16Edit
open Wave17Edit
open Wave17Counting

/-- Actual raw and directory executions at exponent four and
`K = max C₀ 10^24`, together with the single D09 resource envelope. -/
def ActualBodiesAt18 (queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry combinedUpdateBody
  let hard := upd + (updates upd).length
  let commit := upd + (combinedUpdateBody upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK18 C₀ * s * F * L ^ 4
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (finalUniformImage18 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ (n inv B top : ℕ) (t old : Table) (names : List ParseSymbol)
        (pre directory slack id : ℕ) (rawImage : Image w),
        NativeRejectedLive.Live (cap (scaleBound k s σ)) (arenaSize 0 1 s)
          inv B top t names old (textAt σ i)
          (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)) ∧
        cellsIn (Function.update v.mem flagCell 1)
          (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
            ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞) ∧
        n < σ.length ∧ pre ≤ conditionalPrefixLimit ∧
        directory + slack ≤ nativeDirectoryEnvelope17 s ∧
        ∃ preBody : EditPrefix R η u (rawPC upd) k (textAt σ i).length i pre,
          ∃ rawBody : EditBody R η rawImage σ k (directoryPC upd) i
            (run R η u preBody.cost)
            (bracketedEditLimit t old (editOfOp o)
              (FixedScaleInterface.updatePosition o) id),
            ∃ _directoryBody : EditBodySlack R η
              (finalUniformImage18 w k s σ ops η) σ k commit i
              (run R η (run R η u preBody.cost) rawBody.cost) directory slack,
              True

end DynApproxIdx.Main.Wave18Edit


