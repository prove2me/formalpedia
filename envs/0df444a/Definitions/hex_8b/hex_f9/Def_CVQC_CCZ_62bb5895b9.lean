-- Prove2me | Definitions.hex_8b.hex_f9.Def_CVQC_CCZ_62bb5895b9
-- name    : CVQC_CCZ_62bb5895b9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:27:06.070772+00:00
-- url     : https://prove2.me/theorems/8bf9c345-77b1-5629-adda-bd8784339ec6
-- title:
--   CCZ Native Original First High Common Charge
-- statement:
--   - **CCZ Native Original First High Common Charge.** Both types of first-high read use the same actual complete original node reference. The fixed-history estimate holds for every coherent outside input, including one chosen using the other physical coin data.
--   - **CCZ Native Original First High Unopened Charge.** The original unopened physical supplies contribute exactly their mixed reference to a first-high exception, keeping the true exterior coherent and all original reply coordinates fixed.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFirstHighCommonCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighCommonCharge.lean), [Lem_QSampVerif_CCZNativeOriginalFirstHighUnopenedCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighUnopenedCharge.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighCommonCharge.lean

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

import Definitions.hex_ff.hex_be.Def_CVQC_CCZ_8ebaf56d02
import Definitions.hex_f2.hex_f8.Def_CVQC_CCZ_ae0b71aa2d
import Definitions.hex_c5.hex_83.Def_CVQC_CCZ_3043b2294d
import Definitions.hex_bd.hex_27.Def_CVQC_CCZ_325adc7b0a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighCommonCharge


set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_N := 14*10
private abbrev cvqcPrivate1_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate1_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate1_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate1_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate1_N
private abbrev cvqcPrivate1_Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

attribute [local irreducible] originalNodeRetiredBellRefinementMass originalNodeOneBadDecoderMass
  originalDecoderDirectOuter nativePacketResponsePauli
  originalNodeFrontierBellOuter originalNodeClearWorkingInput

private theorem cvqcPrivate1_decoderCharge_nonneg {w : ℕ} {R B : Type*} [Fintype R] [Fintype B]
    (Ω : Matrix (OriginalDecoderPadReference w R) (OriginalDecoderPadReference w R) ℂ)
    (Q : Matrix B (OriginalDecoderPadReference w R) ℂ) (hΩ : Ω.PosSemidef) :
    0 ≤ originalDecoderReferenceMass Ω Q :=
  (Complex.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same Q).trace_nonneg).1

/-- Both types of first-high read use the same actual complete original
node reference. The fixed-history estimate holds for every coherent
outside input, including one chosen using the other physical coin data. -/
theorem originalNodeRetiredFirstHigh_commonCharge {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : cvqcPrivate1_Mask v) (s : cvqcPrivate1_SynWord v × cvqcPrivate1_SynWord v) (d : OriginalDecoderPauliTape v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ) (η : P.cvqcPrivate1_Passive node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate1_N (P.cvqcPrivate1_Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hMagic : nativePlainMass magic ≤ 1)
    (j : cvqcPrivate1_Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (raw : Fin 14 → UseRawRecord v := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) :
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr records G
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap BF (Equiv.refl _) (fun _ => (false,false)) d ((B*K)*Wᴴ)
    let L := P.originalDecoderLowerBasis node member
    let D := P.originalNodeParentReferenceEquiv node member split tr
    let ξ : P.cvqcPrivate1_Rest node member → ℂ := fun a => η (D a).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity ξ)).submatrix L L
    let μ := originalDecoderReferenceMass (liveReference (cvqcPrivate1_Old v) (liveReference (RegisterBasis v 11) Ω)) Q
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)) Q ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then μ else 0 := by
  intro records BF syn S G' W B K Q L D ξ Ω μ t
  cases j with
  | inr j =>
    have h := P.originalNodeOneBadDecoderFirstHigh_fixedTape node member split tr π cap BF raw bad q syn d j
      aux magic η Q hWidth hMagic hFirst
    dsimp only at h
    rw [P.originalNodeRetiredBellRefinementMass_oneBad]
    exact h
  | inl j =>
    by_cases hTrap : t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked
    · rw [if_pos hTrap]
      let ψ u := originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u ()
      have hψ : (fun u r => ψ u * η r) = originalNodeOneBadChildColumn v bad magic η := by
        funext u r
        simp only [ψ,originalNodeOneBadChildColumn,mul_one]
      have hWeight : nativePlainMass ψ ≤ 1 := (originalNodeOneBadChildColumn_weight bad magic).trans_le hMagic
      have hQ := P.originalNodeCiphertextTail_fixedUseRecord node member split tr records G
        (Equiv.refl _) cap F (fun _ => (false,false)) s d
      dsimp only at hQ
      have hBudget := P.originalNodeRetiredBellRefinementMass_arbitrary_le node member
        split tr π cap BF raw q syn d records Q hQ ψ η
      dsimp only at hBudget
      have hRef := P.originalNodeFirstHighBell_parentReference node member split tr records G
        (Equiv.refl _) cap F (fun _ => (false,false)) s d η
      dsimp only at hRef
      rw [hψ] at hBudget
      have hΩ : Ω.PosSemidef := (liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star ξ)).submatrix L
      have hρ := liveReference_pos (L := cvqcPrivate1_Old v) _ (liveReference_pos (L := RegisterBasis v 11) _ hΩ)
      have hμ : 0 ≤ μ := cvqcPrivate1_decoderCharge_nonneg _ Q hρ
      refine hBudget.trans ?_
      rw [← hRef]
      exact (mul_le_mul_of_nonneg_right hWeight hμ).trans_eq (one_mul μ)
    · rw [if_neg hTrap]
      exact (P.originalNodeRetiredBellRefinementMass_firstHighUse_zero node member split tr π cap BF raw bad q syn d
        magic η Q j hFirst hTrap).le

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighUnopenedCharge


set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_N := 14*10
private abbrev cvqcPrivate2_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate2_Outside := AmbientPacketReference (P.fullBankPlace node member)
private abbrev cvqcPrivate2_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate2_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate2_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate2_SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate2_N
private abbrev cvqcPrivate2_Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

private theorem cvqcPrivate2_sumMean_swap {I J : Type*} [Fintype I] [Fintype J] (a : ℝ) (f : I → J → ℝ) :
    a * (∑ i, ∑ j, f i j) = ∑ j, a * ∑ i, f i j := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The original unopened physical supplies contribute exactly their
mixed reference to a first-high exception, keeping the true exterior
coherent and all original reply coordinates fixed. -/
theorem originalNodeRetiredFirstHigh_unopenedCharge {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (bad : Fin 14) (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_SynWord v × cvqcPrivate2_SynWord v) (d : OriginalDecoderPauliTape v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ)
    (opened : OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (χ : P.cvqcPrivate2_Outside node member → ℂ)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr cvqcPrivate2_N (P.cvqcPrivate2_Load node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (hMagic : nativePlainMass magic ≤ 1)
    (j : cvqcPrivate2_Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (raw : Fin 14 → UseRawRecord v := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)) :
    let E := originalNodeKeyTapeEquiv node member tr
    let η (u : OriginalNodeUnopenedKeys v) (r : P.cvqcPrivate2_Passive node member) :=
      P.originalNodePreparedInactiveColumn node member π (E.symm (opened,u)).1 order r * χ r.2
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let BF := originalNodeFieldSuffix F 143
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := P.originalNodeCiphertextTail node member cap F s d (P.originalNodeUseTerminalOuter node member split tr records G)
    let K (i : cvqcPrivate2_Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    let Ω := liveReference (RegisterBasis v 3) (liveReference (cvqcPrivate2_Alt v) (amplitudeDensity χ))
    (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u : OriginalNodeUnopenedKeys v,
      P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))) Q ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then
        ∑ i : cvqcPrivate2_Inactive v, ∑ l : SyndromeRetiredBank v, refMass Ω (K i l)
      else 0 := by
  intro E η records BF syn Q K t Ω
  let test := t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked
  let ϕ (u : OriginalNodeUnopenedKeys v) := liveReference (RegisterBasis v 3) (amplitudeDensity (η u))
  let a := (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹
  let mass (u : OriginalNodeUnopenedKeys v) :=
    P.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
      (P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic (η u))) Q
  have hPoint (u : OriginalNodeUnopenedKeys v) :
      mass u ≤ if test then ∑ i : cvqcPrivate2_Inactive v, ∑ l : SyndromeRetiredBank v, refMass (ϕ u) (K i l) else 0 := by
    have h := P.originalNodeRetiredFirstHigh_commonCharge node member split tr π cap F bad q s d aux magic
      (η u) G hWidth hMagic j hFirst raw
    dsimp only at h
    have hRef := P.originalNodeFirstHighBell_parentReference node member split tr records G (Equiv.refl _) cap F
      (fun _ => (false,false)) s d (η u)
    dsimp only at hRef
    rw [hRef] at h
    exact h
  change a * (∑ u, mass u) ≤ if test then _ else 0
  by_cases h : test
  · rw [if_pos h]
    calc
      _ ≤ a * ∑ u, ∑ i : cvqcPrivate2_Inactive v, ∑ l : SyndromeRetiredBank v, refMass (ϕ u) (K i l) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_le_sum (fun u _ => (hPoint u).trans_eq (if_pos h))
      _ = _ := by
        rw [cvqcPrivate2_sumMean_swap]
        apply Finset.sum_congr rfl
        intro i _
        rw [cvqcPrivate2_sumMean_swap]
        apply Finset.sum_congr rfl
        intro l _
        exact P.originalNodePreparedInactive_referenceMass_average node member tr π opened order χ (K i l)
  · rw [if_neg h]
    have hTotal : (∑ u, mass u) ≤ ∑ _ : OriginalNodeUnopenedKeys v, (0 : ℝ) :=
      Finset.sum_le_sum (fun u _ => (hPoint u).trans_eq (if_neg h))
    exact (mul_le_mul_of_nonneg_left hTotal (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by simp)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


