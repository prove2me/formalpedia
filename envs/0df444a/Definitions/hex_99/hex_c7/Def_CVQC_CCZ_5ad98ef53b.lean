-- Prove2me | Definitions.hex_99.hex_c7.Def_CVQC_CCZ_5ad98ef53b
-- name    : CVQC_CCZ_5ad98ef53b
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:13:11.351785+00:00
-- url     : https://prove2.me/theorems/99c72714-97d2-5d0f-bc79-477f728bd63c
-- title:
--   CCZ Native Original Arbitrary Parent Factor
-- statement:
--   - **CCZ Native Original Arbitrary Parent Factor.** The actual local clear parent before its retained original pad. This definition applies to every accepted branch, even with arbitrary faults on several of the node's fourteen incoming children.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryParentFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryParentFactor.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryParentFactor.lean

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

import Definitions.hex_4e.hex_e3.Def_CVQC_CCZ_8e373e0496
import Definitions.hex_d0.hex_1b.Def_CVQC_CCZ_c436a63082



set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Children (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem matrixTensorIdentity_factor {A R S : Type*}
    [Fintype A] [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (M : Matrix A A ℂ) (e : R → S) (f : R → ℂ) (φ : A × S → ℂ) (a : A) (r : R) :
    ((M ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (fun x : A × R => φ (x.1,e x.2) * f x.2)) (a,r) =
      ((M ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ φ) (a,e r) * f r := by
  rw [matrixTensorIdentity_mulVec,matrixTensorIdentity_mulVec]
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,mul_assoc]

private theorem receiverFrame_chart {v : ℕ} {R : Type*} [DecidableEq R] (b : Fin 11 → BellLabel) :
    let E := originalDecoderRetainedReportEquiv v R
    let k : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩)
    let U := packetBankPadMatrix (Equiv.refl _) (originalDecoderRetainedKeyEquiv v k)
    (originalDecoderReceiverFrame (R := R) b)ᴴ = (Uᴴ ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E := by
  intro E k U
  have hFrame : originalDecoderReceiverFrame (R := R) b = (U ⊗ₖ (1 : Matrix R R ℂ)).submatrix E E :=
    originalDecoderRetainedPad_packetBank (Equiv.refl _) k 1
  rw [hFrame,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]

private theorem originalDecoderRetiredClearColumn_factor {v : ℕ} {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (b : Fin 11 → BellLabel) (e : R → S) (f : R → ℂ) (φ : OriginalDecoderPadReference v S → ℂ)
    (i : Inactive v) (a : RegisterBasis v 3) (r : R) :
    originalDecoderRetiredClearColumn b (fun x : OriginalDecoderPadReference v R => φ (x.1,x.2.1,e x.2.2) * f x.2.2) i (a,r) =
      originalDecoderRetiredClearColumn b φ i (a,e r) * f r := by
  let ER := originalDecoderRetainedReportEquiv v R
  let ES := originalDecoderRetainedReportEquiv v S
  let DR := originalDecoderActiveBasis v R
  let DS := originalDecoderActiveBasis v S
  let k : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩)
  let U := (packetBankPadMatrix (Equiv.refl _) (originalDecoderRetainedKeyEquiv v k))ᴴ
  let x := DR.symm (i,a,r)
  let y := DS.symm (i,a,e r)
  have hxy : ES y = ((ER x).1,e r) := rfl
  let Φ (z : Bank v × S) := φ (ES.symm z)
  let Ψ (z : OriginalDecoderPadReference v R) := φ (z.1,z.2.1,e z.2.2) * f z.2.2
  have hΨ : Ψ ∘ ER.symm = fun t : Bank v × R => Φ (t.1,e t.2) * f t.2 := rfl
  change ((originalDecoderReceiverFrame b)ᴴ *ᵥ Ψ) x = ((originalDecoderReceiverFrame b)ᴴ *ᵥ φ) y * f r
  rw [receiverFrame_chart,receiverFrame_chart,Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv]
  change ((U ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ (Ψ ∘ ER.symm)) (ER x) =
    ((U ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ Φ) (ES y) * f r
  rw [hΨ,hxy]
  exact matrixTensorIdentity_factor U e f Φ ((ER x).1) r

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member

/-- The actual local clear parent before its retained original pad.
This definition applies to every accepted branch, even with arbitrary
faults on several of the node's fourteen incoming children. -/
noncomputable def originalNodeArbitraryLocalParent {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
    (ψ : Children v → ℂ) (i : Inactive v) (l : SyndromeRetiredBank v) (a : RegisterBasis v 3) : ℂ :=
  let φ := originalNodeLocalBellInput split tr π raw b q y s ψ
  let row := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ z
  originalDecoderRetiredClearColumn decoded row i (a,l)

/-- Every arbitrary local clear parent separates from the same original
untouched coherent column after the complete guarded decoder and both
physical retirements. -/
theorem originalNodeArbitraryDoubleRetired_factor {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v) (z : OriginalDecoderLabelOutcomes π cap F decoded)
    (ψ : Children v → ℂ) (c : P.Passive node member → ℂ) (k : RegisterKeys v 3)
    (i : Inactive v) (l : SyndromeRetiredBank v) (x : RegisterBasis v 3 × P.Rest node member) :
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (fun u r => ψ u * c r)
    let D := P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π s D)
    let row := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ z
    let parent := originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ i l
    P.originalNodeDoubleRetiredClearColumn node member π decoded k row i l x =
      (packetBankPadMatrix π k *ᵥ parent) x.1 * c ((P.originalNodeParentReferenceEquiv node member split tr x.2).2) := by
  intro T ξ D φ row parent
  let L := P.originalDecoderLowerBasis node member
  let E := P.originalNodeDecoderPassiveSpectators node member split tr
  let e (r : P.Ext node member) := (L r).1
  let g (r : P.Ext node member) := c (E r)
  let φ' := originalNodeLocalBellInput split tr π raw b q y s ψ
  let row' := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d) φ' z
  have hφ : φ = fun w (r : OriginalDecoderPadReference v (P.Ext node member)) => φ' w (r.1,r.2.1,e r.2.2) * g r.2.2 := by
    funext w r
    exact P.originalNodeArbitraryBellInput_factor node member split tr π raw b q y s ψ c w r
  have hRow : row = fun r : OriginalDecoderPadReference v (P.Ext node member) => row' (r.1,r.2.1,e r.2.2) * g r.2.2 := by
    unfold row
    rw [hφ]
    funext r
    exact originalDecoderLiteralClearRow_factorReference π cap F decoded (originalDecoderAbsolutePauliTape d) e g φ' z r
  let f (a : RegisterBasis v 3 × SyndromeRetiredBank v) := originalDecoderRetiredClearColumn decoded row' i a
  let A := P.originalDecoderActiveLowerBasis node member
  let V := packetBankPadMatrix π k
  let u := A.symm (l,x)
  have hu : u = (x.1,L.symm (l,x.2)) := rfl
  rw [P.originalNodeDoubleRetiredClearColumn_eq_retired]
  change ((V ⊗ₖ (1 : Matrix (P.Ext node member) (P.Ext node member) ℂ)) *ᵥ
    (originalDecoderRetiredClearColumn decoded row i)) u = _
  rw [hRow]
  have hRetired : originalDecoderRetiredClearColumn decoded
      (fun r : OriginalDecoderPadReference v (P.Ext node member) => row' (r.1,r.2.1,e r.2.2) * g r.2.2) i =
        fun a : RegisterBasis v 3 × P.Ext node member => f (a.1,e a.2) * g a.2 := by
    funext a
    exact originalDecoderRetiredClearColumn_factor decoded e g row' i a.1 a.2
  rw [hRetired,hu,matrixTensorIdentity_factor,matrixTensorIdentity_mulVec]
  have he : e (L.symm (l,x.2)) = l := congrArg Prod.fst (L.apply_symm_apply (l,x.2))
  rw [he,show g (L.symm (l,x.2)) = c ((P.originalNodeParentReferenceEquiv node member split tr x.2).2) from
    congrArg c (P.originalNodeParentReference_passive node member split tr l x.2)]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ


