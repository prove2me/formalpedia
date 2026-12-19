-- Prove2me | Definitions.hex_f2.hex_f8.Def_CVQC_CCZ_ae0b71aa2d
-- name    : CVQC_CCZ_ae0b71aa2d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:20:18.289457+00:00
-- url     : https://prove2.me/theorems/f2f81308-a2e2-55e6-be49-f46cb6b66819
-- title:
--   CCZ Native Original First High Parent Reference
-- statement:
--   - **CCZ Native Original First High Parent Reference.** Restricting to the actual completed original use report leaves the Bell reference on exactly the same original parent and passive chart used by the next chronological frontier.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFirstHighParentReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighParentReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighParentReference.lean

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

import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd
import Definitions.hex_3b.hex_86.Def_CVQC_CCZ_71546fb589



set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Restricting to the actual completed original use report leaves the
Bell reference on exactly the same original parent and passive chart
used by the next chronological frontier. -/
theorem originalNodeFirstHighBell_parentReference {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : SynWord v × SynWord v) (d : OriginalDecoderPauliTape v) (η : P.Passive node member → ℂ) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr raw G
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B*K)*Wᴴ)
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.Rest node member → ℂ := fun a => η (D a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    originalDecoderReferenceMass (liveReference (Old v) (liveReference (RegisterBasis v 11) Ω)) Q =
      ∑ i : Inactive v, ∑ l : SyndromeRetiredBank v,
        refMass (liveReference (RegisterBasis v 3) (amplitudeDensity η))
          (P.originalNodeFrontierBellOuter node member split tr raw Q i l) := by
  intro S G' W B K Q L D ξ Ω
  let A := originalDecoderActiveBasis v (P.Ext node member)
  let V := P.originalDecoderActiveLowerBasis node member
  let H (i : Inactive v) (l : SyndromeRetiredBank v) :=
    discardedResourceResidual ((discardedResourceResidual (Q.submatrix id A.symm) i).submatrix id V.symm) l
  let δ : Matrix (Fin 14 → UseBankReports v) (Fin 14 → UseBankReports v) ℂ :=
    Matrix.of (fun a b => if a = raw ∧ b = raw then 1 else 0)
  let M := liveReference (RegisterBasis v 3) (amplitudeDensity η)
  let E := P.originalNodeRetiredParentChart node member split tr
  have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr raw G π cap F decoded s d
  dsimp only at hQ
  have hLift : (M ⊗ₖ δ).submatrix E E =
      liveReference (RegisterBasis v 3) ((δ ⊗ₖ amplitudeDensity η).submatrix D D) := by
    ext x y
    change (nativePacketUniformReference (RegisterBasis v 3) x.1 y.1 *
        amplitudeDensity η (D x.2).2 (D y.2).2) * δ (D x.2).1 (D y.2).1 =
      nativePacketUniformReference (RegisterBasis v 3) x.1 y.1 *
        (δ (D x.2).1 (D y.2).1 * amplitudeDensity η (D x.2).2 (D y.2).2)
    ring
  refine (P.originalNodeFirstHighBell_reference node member split tr raw G π cap F decoded s d η).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  have hH := P.originalNodeRetiredOuter_fixedUseRecord node member split tr raw Q hQ i l
  have h := P.originalNodeRetiredParentOperator_reference node member split tr raw (H i l) hH M
  dsimp only at h
  change refMass ((M ⊗ₖ δ).submatrix E E) (H i l) = _ at h
  rw [hLift] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


