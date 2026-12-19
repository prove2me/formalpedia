-- Prove2me | Definitions.hex_0a.hex_b5.Def_CVQC_CCZ_6e32091432
-- name    : CVQC_CCZ_6e32091432
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:13:21.665586+00:00
-- url     : https://prove2.me/theorems/0ab50149-58b1-5503-992d-c9bc6f0aaf64
-- title:
--   CCZ Native Original Retired Parent Placement
-- statement:
--   - **CCZ Native Original Retired Parent Placement.** On the original ambient register, separate the surviving triple and passive wires from every report or previously retired coordinate.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalRetiredParentPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRetiredParentPlacement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRetiredParentPlacement.lean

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

import Definitions.hex_b7.hex_45.Def_CVQC_CCZ_fb74ae7957



set_option autoImplicit false
set_option maxHeartbeats 510000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Parent := RegisterBasis v 3 × P.Passive node member
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Reports (v : ℕ) := Use v × Tail v × (OriginalDecoderInactiveSlot → Report v) × SyndromeRetiredBank v

/-- On the original ambient register, separate the surviving triple and
passive wires from every report or previously retired coordinate. -/
noncomputable def originalNodeRetiredParentPlacement
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Qubits ambient ≃ P.Parent node member × Reports v :=
  let E := P.originalNodeRetiredTerminalBasis node member
  let L := P.originalNodeRetiredParentChart node member split tr
  E.trans ((L.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem originalNodeRetiredParentPlacement_active
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.1 =
      (ambientPacketBasis (P.originalNodeDecoderActivePlace node member) x).1 :=
  P.originalNodeRetiredTerminalBasis_active node member x

/-- Install the original parent operator on ambient wires for ongoing
native responses, keeping the older reports at their fixed basis word. -/
noncomputable def originalNodeRetiredParentAmbient {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let E := P.originalNodeRetiredParentPlacement node member split tr
  (Matrix.of fun x (a : P.Parent node member × Reports v) => if a.2 = raw then G x a.1 else 0).submatrix id E

theorem originalNodeRetiredParentAmbient_mulVec {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ) (ψ : P.Parent node member → ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    P.originalNodeRetiredParentAmbient node member split tr raw G *ᵥ
      (fun x => if (E x).2 = raw then ψ (E x).1 else 0) = G *ᵥ ψ := by
  intro E
  funext b
  let f (z : P.Parent node member × Reports v) := if z.2 = raw then G b z.1 * ψ z.1 else 0
  change (∑ x, (if (E x).2 = raw then G b (E x).1 else 0) *
      (if (E x).2 = raw then ψ (E x).1 else 0)) = _
  have h (x : Qubits ambient) : (if (E x).2 = raw then G b (E x).1 else 0) *
      (if (E x).2 = raw then ψ (E x).1 else 0) = f (E x) := by
    by_cases h : (E x).2 = raw <;> simp only [f,h,if_true,if_false,zero_mul]
  simp only [h]
  rw [E.sum_comp f,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _ => by
    simp only [f,Finset.sum_ite_eq',Finset.mem_univ,if_true])

theorem originalNodeRetiredParentAmbient_reference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : Reports v)
    (G : Matrix (Qubits n) (P.Parent node member) ℂ) (Ω : Matrix (P.Parent node member) (P.Parent node member) ℂ) :
    let E := P.originalNodeRetiredParentPlacement node member split tr
    let R : Matrix (P.Parent node member × Reports v) _ ℂ :=
      Ω ⊗ₖ Matrix.of (fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0)
    refMass (R.submatrix E E) (P.originalNodeRetiredParentAmbient node member split tr raw G) = refMass Ω G := by
  intro E R
  let K : Matrix (Qubits n) (P.Parent node member × Reports v) ℂ :=
    Matrix.of fun a x => if x.2 = raw then G a x.1 else 0
  change refMass (R.submatrix E E) (K.submatrix id E) = _
  rw [refMass_reindex_columns]
  have hR : (R.submatrix E E).submatrix E.symm E.symm = R := by
    ext a b
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  rw [hR]
  exact congrArg (fun M => (Matrix.trace M).re) (fixedReportLift_mul raw G Ω)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


