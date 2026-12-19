-- Prove2me | Definitions.hex_ef.hex_99.Def_CVQC_CCZ_439847f5d5
-- name    : CVQC_CCZ_439847f5d5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:39:13.0242+00:00
-- url     : https://prove2.me/theorems/ef9951d3-af89-50b8-830d-23af409eb58a
-- title:
--   CCZ Native Original Clean Placed Reference
-- statement:
--   - **CCZ Native Original Clean Placed Reference.** The clean reconstructed decoder Pauli changes the common ciphertext operator but preserves the full placed reference budget after summing the actual retired reference rows.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalCleanPlacedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanPlacedReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanPlacedReference.lean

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

import Definitions.hex_39.hex_59.Def_CVQC_CCZ_67a31798a3
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_b4.hex_1f.Def_CVQC_CCZ_cbf915dc58



set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option maxRecDepth 10300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
    (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

attribute [local irreducible] refMass

/-- The clean reconstructed decoder Pauli changes the common
ciphertext operator but preserves the full placed reference budget
after summing the actual retired reference rows. -/
theorem originalNodePlacedFrontierBellCharge_reconstructed {n roles outside later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : Placed v roles ambient) (outsideWires : Placed v outside ambient) (advance : Placed v later ambient)
    (hApart : Disjoint (Set.range (P.fullBankPlace node member)) (Set.range outsideWires))
    (hAll : Set.range all = Set.range (P.fullBankPlace node member) ∪ Set.range outsideWires)
    (hNext : Set.range advance = Set.range (P.originalNodeDecoderActivePlace node member) ∪ Set.range outsideWires)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range advance)
    (ξ : AmbientPacketReference all → ℂ) (records : Use v) (tail : Tail v)
    (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v))) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
      P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q) :
    let R := originalDecoderRetainedPauli (Ref := P.Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    (∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      P.originalNodePlacedFrontierBellCharge node member split tr all advance ξ records tail (Q*R) i l) =
    ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
      P.originalNodePlacedFrontierBellCharge node member split tr all advance ξ records tail Q i l := by
  intro R
  let X := originalCCZPlacedOutsideReference (P.fullBankPlace node member) outsideWires all ξ
  let Ω := liveReference (Alt v) X
  let D := P.originalNodeParentReferenceEquiv node member split tr
  let δ : Matrix (Use v) (Use v) ℂ := Matrix.of (fun a b => if a = records ∧ b = records then 1 else 0)
  let Ξ := ((δ ⊗ₖ Ω).submatrix D D)
  let M := liveReference (RegisterBasis v 3) Ξ
  let E := P.originalDecoderActiveLowerBasis node member
  let L := P.originalDecoderLowerBasis node member
  let A := originalDecoderActiveBasis v (P.Ext node member)
  let U := (liveReference (SyndromeRetiredBank v) M).submatrix E E
  let V := (liveReference (SyndromeRetiredBank v) Ξ).submatrix L L
  let budget := liveReference (Old v) (liveReference (RegisterBasis v 11) V)
  let J (G : Matrix (Qubits n) (P.Ret node member) ℂ) (i : Inactive v) :=
    discardedResourceResidual (G.submatrix id A.symm) i
  have hLower : U = liveReference (RegisterBasis v 3) V := P.originalDecoderActiveLowerBasis_uniformReference node member Ξ
  have hDecoder : ((liveReference (Inactive v) U).submatrix A A) = budget := by
    rw [hLower]
    exact originalDecoderActiveBasis_uniformReference v V
  let total (G : Matrix (Qubits n) (P.Ret node member) ℂ) := ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
    P.originalNodePlacedFrontierBellCharge node member split tr all advance ξ records tail G i l
  have hTotal (G : Matrix (Qubits n) (P.Ret node member) ℂ)
      (hG : G * ((1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr records)) = G) : total G = refMass budget G := by
    calc
      _ = ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v, refMass M (discardedResourceResidual ((J G i).submatrix id E.symm) l) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro l _
        have hPlaced := P.originalCCZPlacedNextReference_charge node member split tr all outsideWires advance hApart hAll hNext hRetired
          (records,tail,i,l) ξ (P.originalNodeFrontierBellOuter node member split tr records G i l)
        exact hPlaced.trans (P.originalNodeFrontierBellOuter_reference node member split tr records G hG Ω i l).symm
      _ = ∑ i : Inactive v, refMass U (J G i) :=
        Finset.sum_congr rfl fun i _ => P.originalDecoderLowerResidual_reference node member M (J G i)
      _ = refMass ((liveReference (Inactive v) U).submatrix A A) G := by
        let law (I : Fintype (P.Ret node member)) : Prop := by
          letI := I
          exact (∑ i : Inactive v, refMass U (J G i)) = refMass ((liveReference (Inactive v) U).submatrix A A) G
        let canonical := instFintypeProd (Old v) (RegisterBasis v 11 × P.Ext node member)
        have hCanon : law canonical := decoderInactiveResidual_reference U G
        exact Eq.mp (congrArg law (Subsingleton.elim canonical (P.originalDecoderRetainedBasis_fintype node member))) hCanon
      _ = _ := congrArg (fun B : Matrix (P.Ret node member) (P.Ret node member) ℂ => refMass B G) hDecoder
  have hQR : (Q*R) * ((1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
      P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q*R :=
    P.originalNodeReconstructedCiphertext_fixedUseRecord node member split tr records bad syn Q hQ
  have hR : R * budget * Rᴴ = budget := by
    let law (I : Fintype (P.Ret node member)) : Prop := by
      letI := I
      exact R * budget * Rᴴ = budget
    let canonical : Fintype (P.Ret node member) := instFintypeProd (Old v) (RegisterBasis v 11 × P.Ext node member)
    have hCanon : law canonical := originalDecoderRetainedPauli_uniformReference
      (originalDecoderReconstructedOutsidePauli bad syn) V
    have hSame : canonical = P.originalDecoderRetainedBasis_fintype node member := Subsingleton.elim _ _
    exact Eq.mp (congrArg law hSame) hCanon
  have hInv : refMass budget (Q*R) = refMass budget Q := by
    unfold refMass
    simp only [Matrix.conjTranspose_mul,← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Q R budget,Matrix.mul_assoc Q (R*budget) Rᴴ,hR]
  exact (hTotal (Q*R) hQR).trans (hInv.trans (hTotal Q hQ).symm)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


