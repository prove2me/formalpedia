-- Prove2me | Definitions.hex_33.hex_62.Def_DynApproxIdx_Main_NativeFringePartitionAgreement
-- name    : DynApproxIdx_Main_NativeFringePartitionAgreement
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:59:05.410301+00:00
-- url     : https://prove2.me/theorems/33625859-11fd-531d-96de-58f8935f8bf6
-- title:
--   Preserve the measured persistent frontier when extending a half-pass partition
-- statement:
--   Two partitions that agree on the global row give identical measured frontier records and compact job descriptions. Each fringe value depends only on the bits of its compact inputs.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_8c.hex_2d.Def_DynApproxIdx_Main_NativeRunSampledFringePair

namespace DynApproxIdx.Main.NativeFringePartitionAgreement
open RangeTree.RAM SignatureArena NativeOrderedLookup NativeContextRead NativeFragmentEndpoint NativeSubstringLayerSplit SubstringFringeView

def agrees (S T : Finset ParseSymbol) (xs : List ParseSymbol) := ∀x∈xs,x∈S ↔ x∈T

def input (a : Arm) := a.left++(compactRow a.l).map Prod.fst++(compactRow a.r).map Prod.fst++a.right

/-- Extending a partition on symbols outside a persistent row does not
change its measured tree or serialized jobs. Fringe compression depends only
on the selected bits of its compact inputs. -/
def Spec :=
  (∀ (S T : Finset ParseSymbol) (xs : List ParseSymbol),agrees S T xs → halfLevel S xs=halfLevel T xs) ∧
  (∀ (R C q root : ℕ) (S T : Finset ParseSymbol) (name : ParseSymbol→ℕ) (decode : ℕ→ParseSymbol) (t : Option Bin) (s : NatState),
    agrees S T (words decode t) → Frontier R C q (.half S) decode name s.mem root t →
    Frontier R C q (.half T) decode name s.mem root t) ∧
  (∀ (S T : Finset ParseSymbol) (xs : List ParseSymbol) (v : View) (lp rp : ℕ),
    agrees S T xs → tasks (.half S) xs v lp rp=tasks (.half T) xs v lp rp) ∧
  ∀ (S T : Finset ParseSymbol) (a : Arm), agrees S T (input a) → a.value (.half S)=a.value (.half T)
end DynApproxIdx.Main.NativeFringePartitionAgreement


