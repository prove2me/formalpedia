-- Prove2me | Definitions.hex_c4.hex_a5.Def_CVQC_CCZ_0c5bc0e2ad
-- name    : CVQC_CCZ_0c5bc0e2ad
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:28:20.069283+00:00
-- url     : https://prove2.me/theorems/c4a5d217-b479-5166-95b4-723d4a7e1ba6
-- title:
--   CCZ Native Original Frontier Reference Cut
-- statement:
--   - **CCZ Native Original Frontier Reference Cut.** At a placed original node, the normalized bank reference is the reference on the union of its full bank and the outside live packets.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierReferenceCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierReferenceCut.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierReferenceCut.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_6a.hex_a6.Def_CVQC_CCZ_be12585b51
import Definitions.hex_31.hex_c1.Def_CVQC_CCZ_302ea4bfa5



set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

theorem fullNodeBankBasis_reference_eq (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (Ω : Matrix (AmbientPacketReference (P.fullBankPlace node member))
      (AmbientPacketReference (P.fullBankPlace node member)) ℂ) :
    (liveReference (NativeNodeFullBank → Report v) Ω).submatrix (P.fullNodeBankBasis node member)
        (P.fullNodeBankBasis node member) =
      (liveReference (RegisterBasis v (Fintype.card NativeNodeFullBank)) Ω).submatrix
        (ambientPacketBasis (P.fullBankPlace node member)) (ambientPacketBasis (P.fullBankPlace node member)) := by
  let E := (Fintype.equivFin NativeNodeFullBank).symm.arrowCongr (Equiv.refl (Report v))
  let A := ambientPacketBasis (P.fullBankPlace node member)
  have hBasis : P.fullNodeBankBasis node member = A.trans (E.prodCongr (Equiv.refl _)) := rfl
  rw [hBasis]
  ext a b
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    Equiv.apply_eq_iff_eq,Fintype.card_congr E]
  rfl

/-- At a placed original node, the normalized bank reference is the
reference on the union of its full bank and the outside live packets. -/
theorem originalCCZFrontierReference_union {roles total : ℕ} (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth)
    (outside : Fin roles × Fin (3*7^v) ↪ Fin ambient) (all : Fin total × Fin (3*7^v) ↪ Fin ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outside))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outside)
    (Ω : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ) :
    let E := originalCCZOutsideReferenceChart (P.fullBankPlace node member) outside all
    let X := (liveReference (RegisterBasis v roles) Ω).submatrix E E
    (liveReference (NativeNodeFullBank → Report v) X).submatrix
      (P.fullNodeBankBasis node member) (P.fullNodeBankBasis node member) =
    (liveReference (RegisterBasis v total) Ω).submatrix (ambientPacketBasis all) (ambientPacketBasis all) := by
  intro E X
  rw [P.fullNodeBankBasis_reference_eq]
  exact originalCCZPlacedLiveReference_split (P.fullBankPlace node member) outside all hApart hAll Ω

/-- The complete original frontier reference is exactly the normalized
reference used at its next original encoder. All future live packets
and the remaining exterior occupy their actual physical coordinates. -/
theorem originalCCZFrontierReference_cut (member : CCZPublicMembers depth)
    {done future : List (CCZTreeNode depth)} {node : CCZTreeNode depth}
    (hOrder : cczTreeNodeOrder depth = done ++ node :: future) :
    let A := originalCCZFrontierPackets member done (node :: future)
    let J := originalCCZOutsidePackets member done future node
    let all := P.originalCCZPacketPlace A
    let outside := P.originalCCZPacketPlace J
    ∀ Ω : Matrix (AmbientPacketReference all) (AmbientPacketReference all) ℂ,
      let E := originalCCZOutsideReferenceChart (P.fullBankPlace node member) outside all
      let X := (liveReference (RegisterBasis v (Fintype.card J)) Ω).submatrix E E
      (liveReference (NativeNodeFullBank → Report v) X).submatrix
        (P.fullNodeBankBasis node member) (P.fullNodeBankBasis node member) =
      (liveReference (RegisterBasis v (Fintype.card A)) Ω).submatrix
        (ambientPacketBasis all) (ambientPacketBasis all) := by
  intro A J all outside Ω E X
  obtain ⟨hUnion,hSeparate⟩ := P.originalCCZFrontierWireChart_cut member hOrder
  have hOut : Set.range outside = P.originalCCZPacketWires J := P.originalCCZPacketPlace_range J
  have hGood : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outside) := by
    rw [hOut]
    exact hSeparate.symm
  have hChart : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outside := by
    rw [hOut]
    exact hUnion
  exact P.originalCCZFrontierReference_union node member outside all hGood hChart Ω

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


