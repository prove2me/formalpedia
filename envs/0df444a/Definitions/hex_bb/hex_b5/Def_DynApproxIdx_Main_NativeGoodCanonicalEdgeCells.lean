-- Prove2me | Definitions.hex_bb.hex_b5.Def_DynApproxIdx_Main_NativeGoodCanonicalEdgeCells
-- name    : DynApproxIdx_Main_NativeGoodCanonicalEdgeCells
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T14:53:15.264594+00:00
-- url     : https://prove2.me/theorems/bbb51f07-5de7-586e-bb43-23d96ea3fb84
-- title:
--   Canonical letter and zero side planes supply the context fringe cells
-- statement:
--   For context identifiers drawn from a canonical vocabulary, a stored width plane gives their spelling lengths and a zero side plane gives their letter flags. If these cells fit the arena and avoid both active replacement windows, the complete context edge-cell condition holds for both old and new patch windows.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_d5.hex_1e.Def_DynApproxIdx_Main_NativeStartEditDirectory
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeGoodCanonicalEdgeCells
open NativePatchRelay NativeNumericFormation DualPatchFringes NativeRunBoundaries
open RangeTree.RAM

/-- A persistent canonical letter-width plane and a zero side plane provide the exact context
cells needed by both relocated patch windows, once their coordinate/active-range bounds hold. -/
def Spec : Prop :=
  ∀ (R wb sb bo bn mo mn : ℕ) (L : List ParseSymbol) (s : NatState)
    (left right : Edge),
    (∀ id, id ∈ one left ++ one right → ∃ x, L[id]? = some x) →
    NativePatchRelay.widthPlane wb s.mem L →
    (∀ id, id ∈ one left ++ one right → s.mem (sb + id) = 0) →
    (∀ id, id ∈ one left ++ one right →
      id + 1 < R ∧ NativePatchRelay.spelling L id < R ∧ wb + id < R ∧ sb + id < R) →
    (∀ id, id ∈ one left ++ one right →
      ¬active bo mo (wb + id) ∧ ¬active bo mo (sb + id) ∧
      ¬active bn mn (wb + id) ∧ ¬active bn mn (sb + id)) →
    edgeCells R wb sb bo mo (NativePatchRelay.spelling L) (fun _ => false) s left right ∧
    edgeCells R wb sb bn mn (NativePatchRelay.spelling L) (fun _ => false) s left right

end DynApproxIdx.Main.NativeGoodCanonicalEdgeCells


