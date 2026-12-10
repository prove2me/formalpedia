-- Prove2me | Definitions.hex_44.hex_34.Def_DynApproxIdx_Main_NativeHalfFringeViewAgreement
-- name    : DynApproxIdx_Main_NativeHalfFringeViewAgreement
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:07:40.95961+00:00
-- url     : https://prove2.me/theorems/44347589-8857-522e-8ddc-af566dc10da3
-- title:
--   Agreement for a sampled substring half level
-- statement:
--   Agreement on the symbols in the compact fringe inputs suffices to identify the physical half-level result with the intended substring split under the committed partition.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native substring fringe and query-side cache composition.

import Definitions.hex_77.hex_c3.Def_DynApproxIdx_Main_NativeFringeCacheArguments

namespace DynApproxIdx.Main.NativeHalfFringeViewAgreement
open DynBrooks NativeHalfFringeDispatch NativeFringeLayerController NativeFringePartitionAgreement
open NativeRealizeArmPartition NativeJointFringePartition NativeSubstringArmExecution NativeSubstringJobPair NativeSubstringCompression NativeSubstringLayerSplit SubstringFringeView

def agreesWith {w : ℕ} (C : Context) (work : Work) (S : Finset ParseSymbol) (ω : ℕ→BitVec w) (coin : ℕ) :=
  match work with
  | .one a=>agrees (chosenArm a C.planes C.perm C.temp ω coin).partition S (input a.arm)
  | .two a=>
    let b:=Joint a C.planes C.perm C.temp ω coin
    agrees b.left.partition S (input a.left.arm) ∧ agrees b.right.partition S (input a.right.arm)

def Spec := ∀ (w : ℕ) (C : Context) (work : Work) (tasks : Tasks) (S : Finset ParseSymbol) (ω : ℕ→BitVec w) (coin : ℕ),
  work.matches tasks → work.first.job.mode=NativeNumericFormation.Pass.pairs → work.room (2^w) →
  C.x=(tasks.view (.half S)).first → C.y=(tasks.view (.half S)).stop →
  agreesWith C work S ω coin → (compiledView C work ω coin).2=tasks.view (.half S)
end DynApproxIdx.Main.NativeHalfFringeViewAgreement


