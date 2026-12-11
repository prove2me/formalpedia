-- Prove2me | Definitions.hex_a9.hex_38.Def_DynApproxIdx_Main_NativeErrataFactorialTrace
-- name    : DynApproxIdx_Main_NativeErrataFactorialTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:55:50.521127+00:00
-- url     : https://prove2.me/theorems/a9381d73-0faf-520b-88dc-ff2b7059dbb3
-- title:
--   Charge the native recursive errata build to its factorial catalog volume
-- statement:
--   The native catalog trace starting at one root is bounded by the factorial coordinate estimate in both distance modes. The theorem preserves the exact prepared output and the empty final task stack.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_77.hex_cf.Def_DynApproxIdx_Main_NativeErrataBoundedCatalogStack
import Definitions.hex_04.hex_3b.Def_DynApproxIdx_Main_StaticCatalogWork

namespace DynApproxIdx.Main.NativeErrataFactorialTrace
open RangeTree.RAM
open ErrataBuckets (Entry)
open ErrataRankCharge (rank)
open NativeErrataResidentTaskStack (Resident)
open NativeErrataCatalogTasks (Task)
open NativeErrataTaskStackIO (layout)
open NativeErrataRunCatalogStack (program pending Trace)

def Spec : Prop :=
  (∀ (edit : Bool) (k reach L : ℕ) (xs : List Entry),
    k ≤ L → rank xs.length ≤ L →
    ((NativeErrataCatalogTasks.contents edit (.root k reach xs)).flatten.length)*k.factorial ≤ xs.length*(196^k*L^k)) ∧
  ∀ (edit : Bool) (k reach L R base frame : ℕ) (xs : List Entry) (root : Resident) (sorted leaf family : Cmd)
    (I : List (List Entry) → List Resident → NatState → Prop) (s : NatState) (rate : ℕ),
      k ≤ L → rank xs.length ≤ L → root.task=.root k reach xs →
      NativeErrataBoundedCatalogStack.Input edit R base frame sorted leaf family I [] [root] s rate →
      ∃ (cost : ℕ) (d : NatState) (trace : List (Resident×ℕ)),
        (cost-1)*k.factorial≤(26+3*rate)*xs.length*(196^k*L^k) ∧ BEval R (program edit sorted leaf family) s cost d ∧
        Trace edit [root] trace ∧ I (pending edit [root]) [] d ∧ layout base 0 frame d ∧ d.input=s.input ∧ d.output=s.output
end DynApproxIdx.Main.NativeErrataFactorialTrace


