-- Prove2me | Definitions.hex_63.hex_75.Def_CVQC_CCZ_b49b9bd951
-- name    : CVQC_CCZ_b49b9bd951
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:23:35.986722+00:00
-- url     : https://prove2.me/theorems/63755ae3-7136-5f6a-a5e1-1d4ca45ca4b8
-- title:
--   CCZ Native Original Frontier Density
-- statement:
--   - **CCZ Native Original Frontier Density.** The complete original pad-fiber density at a physical node equals the next chronological frontier. The remaining key is the actual retained parent key.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFrontierDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierDensity.lean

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

import Definitions.hex_e0.hex_28.Def_CVQC_CCZ_93c2dcb0b5
import Definitions.hex_ae.hex_78.Def_CVQC_CCZ_15a61f0ba4
import Definitions.hex_56.hex_f2.Def_CVQC_CCZ_1ed130f835



set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Load := P.OriginalNodeLoadedReference node member
private abbrev Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower (v : ℕ) := SyndromeRetiredBank v
private abbrev LowerKey (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev InactiveKey (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private noncomputable def matrixMean {I A : Type*} [Fintype I] (f : I → Matrix A A ℂ) : Matrix A A ℂ :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

private theorem matrixMean_sum {I J A : Type*} [Fintype I] (s : Finset J) (f : I → J → Matrix A A ℂ) :
    matrixMean (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, matrixMean (fun i => f i j) := by
  simp only [matrixMean,Finset.smul_sum]
  exact Finset.sum_comm

private theorem matrixMean_zero {I A : Type*} [Fintype I] :
    matrixMean (fun _ : I => (0 : Matrix A A ℂ)) = 0 := by
  simp [matrixMean]

attribute [local irreducible] NativePacketReadPath.fixedDirectPauliOperator
  nativeUseLayerPrepareAt originalDecoderDirectOuter nativePacketResponsePauli
  originalNodeDoubleRetiredClearColumn originalNodeFrontierParentRow
  originalNodeCompressedCiphertextOperator originalNodeEncoderOuter

/-- The complete original pad-fiber density at a physical node
equals the next chronological frontier. The remaining key is the
actual retained parent key. The ciphertext maps have the same fixed
complete original response fields across all compatible clear rows. -/
theorem originalNodeOpenedFrontierDensity_next {n : ℕ}
    [Fintype (P.Load node member)] [DecidableEq (P.Load node member)]
    [Fintype (P.Spectator node member)] [DecidableEq (P.Spectator node member)]
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys, w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (b : Fin 14 → UseDecodedRecord) (decoded : Fin 11 → BellLabel)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ)
    {done future : List (CCZTreeNode depth)} (hOrder : cczTreeNodeOrder depth = done ++ node :: future)
    (ρ external : QState ambient) (hρ : P.TreeResidueSupported member done ρ) (hExt : P.TreeExternal member external) :
    let E := originalNodeKeyTapeEquiv node member tr
    let B := P.fullNodeBankBasis node member
    let out := P.originalArbitraryFrontierOutside member gates reports hDigits hSlots column done future node ρ external
    let c (u : OriginalNodeUnopenedKeys v) (r : P.Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * out (B.symm (0,r.2))
    let η (u : OriginalNodeUnopenedKeys v) (x : Fin 14 → RegisterBasis v 3) (r : P.Passive node member) := ψ x * c u r
    let record := originalNodeClippedRecord v (fun j => (List.ofFn (F.raw j.val)).take cap)
    let tail := ((record.2.1.2,record.2.1.1),fun j : OriginalDecoderRemaining 0 => record.2.2 j.1)
    let BF := originalNodeFieldSuffix F 143
    let UF := originalNodeFieldSuffix F 1
    let raw := nativeCCZOriginalLayerRaw v cap UF
    let records (a : Fin 14) := (useBankRawRecordEquiv v).symm (raw a)
    let G' := P.originalNodeEncoderOuter node member split tr F G
    let Q (q : Mask v) (s : Syn v × Syn v) (d : OriginalDecoderPauliTape v) :=
      P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d G'
    let U := ∀ j : Fin N, nativeUseLayerGroupWidth v j ≤ ((List.ofFn (UF.raw j)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℂ)⁻¹ • ∑ u : OriginalNodeUnopenedKeys v,
      (Fintype.card (LowerKey v) : ℂ)⁻¹ • ∑ l : LowerKey v,
        (Fintype.card (InactiveKey v) : ℂ)⁻¹ • ∑ i : InactiveKey v,
          P.originalNodeOpenedConsumedDensity node member split tr π b decoded u (η u) l cap F G i live =
    if U ∧ S then
      ∑ q : Mask v, ∑ y : Outcomes v split tr π raw b, ∑ s : Syn v × Syn v, ∑ w ∈ nativeOriginalSyndromeAccept v π,
        ∑ d : OriginalDecoderPauliTape v, ∑ z : OriginalDecoderLabelOutcomes π cap BF decoded,
          ∑ i : Inactive v, ∑ l : Lower v, ∑ j : Inactive v, ∑ t : Lower v,
            let parent := packetBankPadMatrix π live *ᵥ
              originalNodeArbitraryLocalParent split tr π cap BF raw b q y (w+s.1) decoded d z ψ j t
            P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail (Q q s d)
              i l parent column done future ρ external
    else 0 := by
  intro E B out c η record tail BF UF raw records G' Q U S
  let field (u : OriginalNodeUnopenedKeys v) :=
    (Fintype.card (LowerKey v) : ℂ)⁻¹ • ∑ l : LowerKey v,
      (Fintype.card (InactiveKey v) : ℂ)⁻¹ • ∑ i : InactiveKey v,
        P.originalNodeOpenedConsumedDensity node member split tr π b decoded u (η u) l cap F G i live
  change matrixMean field = _
  have hField (u : OriginalNodeUnopenedKeys v) :
      field u = if U then
        P.originalNodeAfterEncoderHistories node member split tr π b records cap F G'
          (P.originalNodeClearWorkingInput node member (η u))
          (fun _ => P.originalNodeArbitraryTailRetiredDensity node member π cap F decoded live)
      else 0 :=
    P.originalNodeOpenedPhysicalDensity_retiredAverage node member split tr π b decoded u (η u) records cap F G live
  by_cases hu : U
  · by_cases hs : S
    · have hExpanded (u : OriginalNodeUnopenedKeys v) : field u =
          ∑ q : Mask v, ∑ y : Outcomes v split tr π raw b, ∑ s : Syn v × Syn v,
            ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ d : OriginalDecoderPauliTape v,
              ∑ z : OriginalDecoderLabelOutcomes π cap BF decoded, ∑ i : Inactive v, ∑ l : Lower v,
                ∑ j : Inactive v, ∑ t : Lower v,
                  P.originalNodeRetiredBellDyad node member split tr π cap F b decoded G' live ψ (c u) q y s w d z i j l t := by
        have h := P.originalNodeAfterEncoderHistories_retiredBellDyads node member split tr π cap F b decoded G' live ψ (c u)
        dsimp only at h
        rw [hField,if_pos hu]
        exact h.trans (if_pos hs)
      simp only [show field = fun u => _ from funext hExpanded,matrixMean_sum,if_pos (And.intro hu hs)]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro t _
      unfold originalNodeRetiredBellDyad
      exact P.originalNodeFrontierBellRow_mean node member gates reports hDigits hSlots split tr π cap BF raw b q y
        (w+s.1) decoded d z records tail (Q q s d) i j l t live ψ opened order column hOrder ρ external hρ hExt
    · have hZero (u) : field u = 0 := by
        rw [hField,if_pos hu]
        have h := P.originalNodeAfterEncoderHistories_retiredBellDyads node member split tr π cap F b decoded G' live ψ (c u)
        dsimp only at h
        exact h.trans (if_neg hs)
      rw [show field = fun _ => 0 from funext hZero,matrixMean_zero,if_neg (fun h => hs h.2)]
  · have hZero (u) : field u = 0 := (hField u).trans (if_neg hu)
    rw [show field = fun _ => 0 from funext hZero,matrixMean_zero,if_neg (fun h => hu h.1)]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


