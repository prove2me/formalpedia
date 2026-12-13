-- Prove2me | Definitions.hex_be.hex_1d.Def_DynApproxIdx_Main_NativeGoodScheduledPlanNewWindowGeometry
-- name    : DynApproxIdx_Main_NativeGoodScheduledPlanNewWindowGeometry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:56:59.303115+00:00
-- url     : https://prove2.me/theorems/be1d4b00-efd7-5ca2-a7f9-2eff4f696d73
-- title:
--   Scheduled plan-level new-window capacity and preservation
-- statement:
--   The levelwise row-growth bound and at-most-one-character new edit imply that every narrow patch window fits the phase-adjusted fallback bank. The new source remains readable after old publication, the old endpoint lies before the source, and the new bank has 9 words per narrow row of capacity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of the scheduled narrow-capacity bound with the concrete fallback-centered plan geometry.

import Definitions.hex_64.hex_7d.Def_DynApproxIdx_Main_NativeGoodPlanReadyNewWindowGeometry
import Definitions.hex_75.hex_72.Def_DynApproxIdx_Main_NativeScheduledNarrowFitsParseScale

namespace DynApproxIdx.Main.NativeGoodScheduledPlanNewWindowGeometry
open NativeGoodPlanReadyNewWindowGeometry NativeScheduledNarrowFitsParseScale
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeGoodFallbackPatchBankWindow NativeRunBoundaries DualPatchFringes SignatureArena
open FixedScaleController

/-- Derive the new-window bank geometry for every scheduled level from its row-growth bound. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power H rawNew σ B top words start fallbackU phase : ℕ)
    (p : Plan) (w : ℕ → ℕ) (side : ℕ → Bool)
    (before after : DynBrooks.Config bits),
    2 ≤ s → 1 ≤ power → rawNew ≤ 1 → H ≤ 6*(b+16)*s → phase < H →
    p.current.U = arenaSize b power s → p.current.pass = phase →
    p.bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU phase →
    p.newMiddle = NativeEnterRejectedMode.middle fallbackU →
    p.after.length ≤ rawNew+2*phase →
    WindowFrame .old top words start p.left.limit before after →
    DualPatchFringes.span (SignatureArena.observe before).mem (NativePatchWindowLoad.startField .new)
      p.newMiddle w side p.edges.lower p.edges.upper p.after →
    arenaSize b power s + 1 ≤ fallbackU → p.edges.lower.toList.length ≤ 1 →
    p.edges.upper.toList.length ≤ 1 → top+words ≤ arenaSize b power s →
    157 < top → 157 < start →
    DualPatchFringes.span (SignatureArena.observe after).mem (NativePatchWindowLoad.startField .new)
      p.newMiddle w side p.edges.lower p.edges.upper p.after ∧
    p.left.limit ≤ p.right.source ∧
    p.right.source + 9*(NativeRunBoundaries.narrow p.edges.lower p.edges.upper p.after).length ≤ p.right.limit

end DynApproxIdx.Main.NativeGoodScheduledPlanNewWindowGeometry


