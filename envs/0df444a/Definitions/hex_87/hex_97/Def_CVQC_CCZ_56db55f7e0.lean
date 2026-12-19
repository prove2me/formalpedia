-- Prove2me | Definitions.hex_87.hex_97.Def_CVQC_CCZ_56db55f7e0
-- name    : CVQC_CCZ_56db55f7e0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:00:44.7061+00:00
-- url     : https://prove2.me/theorems/8797c11f-0ff9-5c0c-9a31-f2bad1acdf67
-- title:
--   CCZ Native Original Node Complete Retire
-- statement:
--   - **CCZ Native Original Node Complete Retire.** The complete original syndrome/decoder expansion after retiring both physical discarded banks, at the original live parent pad.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodeCompleteRetire](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeCompleteRetire.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeCompleteRetire.lean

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

import Definitions.hex_32.hex_93.Def_CVQC_CCZ_591866cd14
import Definitions.hex_f1.hex_78.Def_CVQC_CCZ_7305a0d185



set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7900
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

attribute [local irreducible] originalDecoderDirectOuter originalDecoderNativeActiveRow

@[instance_reducible] private noncomputable def defaultActiveFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderPadReference v R) := inferInstance

private theorem originalDecoderDirectOuter_decidableEq {v n : ℕ} {R : Type*} [Fintype R]
    (i : DecidableEq R) (cap : ℕ) (F : NativePacketPathFields n) (π : Equiv.Perm (Positions v))
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v R 0) ℂ) :
    @originalDecoderDirectOuter v n R _ i cap F π decoded d G =
      @originalDecoderDirectOuter v n R _ (Classical.decEq R) cap F π decoded d G := by
  cases Subsingleton.elim i (Classical.decEq R)
  rfl

private theorem discardedResourceResidual_decidableEq {A R B : Type*} [Fintype A] [Fintype R]
    (i : DecidableEq A) (j : DecidableEq R) (G : Matrix B (A × R) ℂ) (a : A) :
    @discardedResourceResidual A R B _ _ i j G a =
      @discardedResourceResidual A R B _ _ (Classical.decEq A) (Classical.decEq R) G a := by
  cases Subsingleton.elim i (Classical.decEq A)
  cases Subsingleton.elim j (Classical.decEq R)
  rfl

private theorem decoderActiveResidual_rightReference_on {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R)) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (r : InactiveReports v) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    letI := I
    discardedResourceResidual ((G * U).submatrix id E.symm) r =
      discardedResourceResidual (G.submatrix id E.symm) r * ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) := by
  have hEnum : (defaultActiveFintype : Fintype (OriginalDecoderPadReference v R)) = I := Subsingleton.elim _ _
  rw [← hEnum]
  exact @originalDecoderActiveResidual_rightReference v R B inferInstance inferInstance Ω G r

private theorem lowerAverage_commute_decoderSums {L S Z D Y I A : Type*}
    [Fintype L] [Fintype S] [Fintype D] [Fintype Y] [Fintype I]
    [AddCommMonoid A] [Module ℂ A] (c : ℂ) (z : Finset Z) (f : L → S → Z → D → Y → I → A) :
    c • (∑ l, ∑ s, ∑ j ∈ z, ∑ d, ∑ y, ∑ i, f l s j d y i) =
      ∑ s, ∑ j ∈ z, ∑ d, ∑ y, ∑ i, c • (∑ l, f l s j d y i) := by
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm,Finset.smul_sum]

/-- The complete original syndrome/decoder expansion after retiring
both physical discarded banks, at the original live parent pad. -/
noncomputable def originalNodeArbitraryTailRetiredDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let BF := originalNodeFieldSuffix F 143
  let m : ℕ → ℕ := fun _ => BellWidth v
  let path := originalDecoderLiteralReadPath cap BF π decoded
  let w i := path.select i (path.raw i)
  let test (i : ℕ) (_ : NativeMeasuredWord (BellWidth v)) := path.accept i
  let Y := FutureUseOutcomes m w test 0 11
  let E := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
    (G * Sᴴ) (F.raw 141)
  if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
    ∑ s : Word v × Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
      let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
      let B := (J * K s) * Wᴴ
      ∑ d : OriginalDecoderPauliTape v,
        let Q := originalDecoderDirectOuter cap BF π decoded d B
        let H (i : InactiveReports v) := discardedResourceResidual (Q.submatrix id E.symm) i
        let H' (i : InactiveReports v) (l : SyndromeRetiredBank v) :=
          discardedResourceResidual ((H i).submatrix id L.symm) l
        ∑ y : Y,
          let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
          let σ := P.originalDecoderNativeActiveRow node member π decoded k a
          let τ := traceExtracted (σ.submatrix L.symm L.symm)
          ∑ i : InactiveReports v, ∑ l : SyndromeRetiredBank v, H' i l * τ * (H' i l)ᴴ
  else 0

/-- Move the original carried lower key through the complete actual
tail, then average it on the exact original active decoder reference. -/
theorem originalNodeArbitraryTailActiveDensity_lowerAverage {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let K (l : Lower v) := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      ((G * P.originalNodeCompressedAmbientLowerPad node member split tr π l) * Sᴴ) (F.raw 141)
    (Fintype.card (Lower v) : ℂ)⁻¹ • ∑ l : Lower v,
      P.originalNodeArbitraryTailActiveDensity node member π cap F decoded k D (K l) =
      P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded k D G := by
  intro S K
  let E := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  let L := P.originalDecoderActiveLowerBasis node member
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let BF := originalNodeFieldSuffix F 143
  let K₀ := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
    (G * Sᴴ) (F.raw 141)
  let U (q : Lower v) := P.originalDecoderExternalLowerPad node member π q
  let Q (s : Word v × Word v) (d : OriginalDecoderPauliTape v) :=
    originalDecoderDirectOuter cap BF π decoded d ((J * K₀ s) * Wᴴ)
  have hQ (l : Lower v) (s : Word v × Word v) (d : OriginalDecoderPauliTape v) :
      originalDecoderDirectOuter cap BF π decoded d ((J * K l s) * Wᴴ) =
        Q s d * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
          ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ U l)) := by
    have h := P.originalNodeCiphertextTail_rightExternal node member (U l) π cap F decoded s d G
    dsimp only at h
    unfold K originalNodeCompressedAmbientLowerPad
    rw [P.originalNodeCompressedLowerPad_external]
    dsimp only [BF,J,W,Q,K₀,S,U] at h ⊢
    simp only [originalDecoderDirectOuter_decidableEq] at h ⊢
    exact h
  by_cases wide : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  · simp only [originalNodeArbitraryTailActiveDensity,originalNodeArbitraryTailRetiredDensity,wide,if_true]
    rw [lowerAverage_commute_decoderSums]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro i _
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
    let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
    let σ := P.originalDecoderNativeActiveRow node member π decoded k a
    let H := discardedResourceResidual ((Q s d).submatrix id E.symm) i
    let Ω (l : Lower v) := (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ U l
    let H' (l : SyndromeRetiredBank v) := discardedResourceResidual (H.submatrix id L.symm) l
    have hH (l : Lower v) :
        discardedResourceResidual ((originalDecoderDirectOuter cap BF π decoded d ((J * K l s) * Wᴴ)).submatrix id E.symm) i =
          H * Ω l := by
      let take (A : Matrix (Qubits n) (P.Ret node member) ℂ) :=
        discardedResourceResidual (A.submatrix id E.symm) i
      have hTail := decoderActiveResidual_rightReference_on (P.originalDecoderRetainedBasis_fintype node member)
        (U l) (Q s d) i
      dsimp only at hTail
      exact (congrArg take (hQ l s d)).trans hTail
    let c := (Fintype.card (Lower v) : ℂ)⁻¹
    calc
      _ = c • ∑ l : Lower v, (H * Ω l) * σ * (H * Ω l)ᴴ := by
        apply congrArg (c • ·)
        apply Finset.sum_congr rfl
        intro l _
        have hRow := hH l
        dsimp only [BF,J,W,E] at hRow ⊢
        simp only [originalDecoderDirectOuter_decidableEq,discardedResourceResidual_decidableEq] at hRow ⊢
        rw [hRow]
      _ = ∑ l : SyndromeRetiredBank v, H' l * traceExtracted (σ.submatrix L.symm L.symm) * (H' l)ᴴ :=
        P.originalDecoderExternalLowerPad_average node member π H σ
      _ = _ := rfl
  · simp only [originalNodeArbitraryTailActiveDensity,originalNodeArbitraryTailRetiredDensity,wide,if_false,
      Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


