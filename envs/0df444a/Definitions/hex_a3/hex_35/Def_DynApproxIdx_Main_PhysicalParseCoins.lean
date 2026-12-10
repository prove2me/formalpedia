-- Prove2me | Definitions.hex_a3.hex_35.Def_DynApproxIdx_Main_PhysicalParseCoins
-- name    : DynApproxIdx_Main_PhysicalParseCoins
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T08:58:04.67755+00:00
-- url     : https://prove2.me/theorems/a335677a-9b0e-521b-b415-bc2f1b1350b4
-- title:
--   Reading recompression bits from the uniform word tape
-- statement:
--   Fix any finite adaptive recompression plan, an initial partial assignment and a positive machine width. Read the low bits from any fixed list of distinct word-tape positions long enough for the plan. The probability of each Boolean event of the resulting memoized transcript equals its probability under a single independently sampled uniform table extending the initial assignment.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized half-compression partitions for dynamically interned canonical signatures.

import Definitions.hex_fb.hex_a9.Def_DynApproxIdx_Main_DeferredParseSides
namespace DynApproxIdx.Main.PhysicalParseCoins
open DeferredParseSides
def bits {w n:ℕ} (addr:Fin n→ℕ) (ω:ℕ→BitVec w):Fin n→Bool:=fun j=>NativeLazyParseSide.low (ω (addr j))
/-- An event of an adaptive read plan has exactly its shared-table probability on
the actual word tape. The finite injective address map includes any contiguous
stream starting at a fixed offset. The cache uses only the bits it needs. -/
def PhysicalTranscriptLaw:Prop:=
  ∀ (α:Type) [Fintype α] [DecidableEq α] (p:Plan α) (c:Partial α) (n w:ℕ) (addr:Fin n→ℕ),
    Function.Injective addr → 0<w → depth p ≤ n → ∀bad:Transcript α→Bool,
      DynBrooks.coinMeasure w {ω | bad (execute p c (List.ofFn (bits addr ω)))=true} =
        ((PMF.uniformOfFintype (World α)).map fun env=>bad (inspect (overlay c env) p)) true
end DynApproxIdx.Main.PhysicalParseCoins


