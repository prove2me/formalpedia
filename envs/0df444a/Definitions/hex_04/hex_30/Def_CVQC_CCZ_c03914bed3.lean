-- Prove2me | Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
-- name    : CVQC_CCZ_c03914bed3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:38:59.365814+00:00
-- url     : https://prove2.me/theorems/04308d14-481b-51fc-ab03-69c97550e9a0
-- title:
--   CCZ Native Original Compressed Decoder Spectators
-- statement:
--   - **CCZ Native Original Compressed Decoder Spectators.** Separate both original decoder resource endpoints from the unchanged external wires of the syndrome reference.
--   - **CCZ Native Original Compressed Syndrome Input Pads.** The syndrome packets already supplied at the original native use boundary have their own original trap order and pad keys.
--   - **CCZ Native Original Decoder Reconstructed Rows.** The reconstructed fault has one original control component on each measured old data packet and a separate fixed component on the retained old data packets. These are the clear rows of the original Bell decoder.
--   - **CCZ Native Original Initial Cipher Rows.** The ciphertext column for one original use at its actual six working packets and all ten scheduled loaded resources.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators.lean), [Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeInputPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeInputPads.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedRows.lean), [Lem_QSampVerif_CCZNativeOriginalInitialCipherRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInitialCipherRows.lean), [Lem_QSampVerif_CCZNativeOriginalCiphertextSpectator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCiphertextSpectator.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators.lean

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

import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_17.hex_3f.Def_CVQC_CCZ_da06bf9690
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_41.hex_b4.Def_CVQC_CCZ_1e1a013635
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_fe.hex_71.Def_CVQC_CCZ_ac59585a1c
import Definitions.hex_42.hex_97.Def_CVQC_CCZ_f2ce0f32ad
import Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedDecoderSpectators


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev cvqcPrivate1_Passive := (Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v) ×
  AmbientPacketReference (P.fullBankPlace node member)

/-- Separate both original decoder resource endpoints from the
unchanged external wires of the syndrome reference. -/
noncomputable def originalNodeSyndromeDecoderExternalBasis :
    P.cvqcPrivate1_Ref node member ≃ (RegisterBasis v 11 × RegisterBasis v 11) × P.cvqcPrivate1_Ext node member :=
  (relativePacketBasis (P.originalDecoderFirstFreshPlace node member)).trans
    (((Equiv.refl _).prodCongr (relativePacketBasis (P.originalDecoderSecondFreshPlace node member))).trans
      (Equiv.prodAssoc _ _ _).symm)

theorem originalNodeSyndromeDecoderExternalBasis_at
    (r : P.cvqcPrivate1_Ref node member) (j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)})
    (h₁ : j ∉ Set.range (P.originalDecoderFirstFreshPlace node member))
    (h₂ : (⟨j,h₁⟩ : {j // j ∉ Set.range (P.originalDecoderFirstFreshPlace node member)}) ∉
      Set.range (P.originalDecoderSecondFreshPlace node member)) :
    (P.originalNodeSyndromeDecoderExternalBasis node member r).2 ⟨⟨j,h₁⟩,h₂⟩ = r j := rfl

private theorem cvqcPrivate1_originalDecoderFresh_mem_fullNodeBank (g : Fin 11) (s : Fin 2) (p : Fin (3*7^v)) :
    P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),p) ∈ Set.range (P.fullBankPlace node member) :=
  P.fullNodeBank_mem node member (.inr (.inr (.inr (g,s)))) p

/-- The untouched alternate members and the original outside wires of
the loaded node, with the fresh decoder pairs supplied separately. -/
abbrev OriginalNodePassiveSpectators := P.cvqcPrivate1_Passive node member

/-- Read the original untouched spectators in the decoder reference,
with both original decoder H endpoints separated. -/
noncomputable def originalNodeDecoderPassiveSpectators
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (t : P.cvqcPrivate1_Ext node member) :
    P.OriginalNodePassiveSpectators node member :=
  let E := P.originalNodeUseTerminalBasis node member split tr
  let r := (P.originalNodeSyndromeDecoderExternalBasis node member).symm ((0,0),t)
  let x := ((E (P.syndromeFiberBase node member r)).1).2
  (x.1,x.2.2)

/-- Recharting the original syndrome reference into decoder coordinates
does not move the unopened alternate members or any outside wire. -/
theorem originalNodeDecoderPassiveSpectators_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.cvqcPrivate1_Ref node member) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let y := P.syndromeFiberBase node member r
    let D := P.originalDecoderFullInputBasis node member (0,r)
    let t := ((E y).1).2
    (t.1,t.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr D.2.2.2 := by
  intro E y D t
  let B := P.originalNodeSyndromeDecoderExternalBasis node member
  let r' := B.symm ((0,0),(B r).2)
  let z := P.syndromeFiberBase node member r'
  let S := ambientPacketBasis (P.syndromePlace node member)
  let J₁ := P.originalDecoderFirstFreshPlace node member
  let J₂ := P.originalDecoderSecondFreshPlace node member
  have hR : (B r').2 = (B r).2 := by
    change (B (B.symm ((0,0),(B r).2))).2 = (B r).2
    rw [Equiv.apply_symm_apply]
  have hY : (S y).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
  have hZ : (S z).2 = r' := congrArg Prod.snd (S.apply_symm_apply (0,r'))
  have hOutside (j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)})
      (h₁ : j ∉ Set.range J₁) (h₂ : (⟨j,h₁⟩ : {j // j ∉ Set.range J₁}) ∉ Set.range J₂) :
      y j.val = z j.val := by
    rw [← ambientPacketBasis_unused _ y j,← ambientPacketBasis_unused _ z j,hY,hZ]
    let u : {j // j ∉ Set.range J₂} := ⟨⟨j,h₁⟩,h₂⟩
    exact (P.originalNodeSyndromeDecoderExternalBasis_at node member r j h₁ h₂).symm.trans
      ((congrFun hR.symm u).trans (P.originalNodeSyndromeDecoderExternalBasis_at node member r' j h₁ h₂))
  have hKeep (j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)})
      (h : ∀ (g : Fin 11) (s : Fin 2) (p : Fin (3*7^v)), j.val ≠ P.place (.inr (node,CCZNodeAuxPacket.decoderH g s),p)) :
      y j.val = z j.val := by
    have h₁ : j ∉ Set.range J₁ := by
      rintro ⟨⟨g,p⟩,he⟩
      exact h g 0 p (congrArg Subtype.val he.symm)
    have h₂ : (⟨j,h₁⟩ : {j // j ∉ Set.range J₁}) ∉ Set.range J₂ := by
      rintro ⟨⟨g,p⟩,he⟩
      exact h g 1 p (congrArg (Subtype.val ∘ Subtype.val) he.symm)
    exact hOutside j h₁ h₂
  change (((E y).1).2.1,((E y).1).2.2.2) = (((E z).1).2.1,((E z).1).2.2.2)
  apply Prod.ext
  · funext i g s u
    change ((E y).1).2.1 i g s u = ((E z).1).2.1 i g s u
    rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let slot := terminalInactiveSlot (member node i) (g,s)
    let p := finProdFinEquiv u
    have hSlot (k : Fin 3) : slot ≠ useBankOutputSlot node member i k :=
      (terminalWork_ne_inactive (member node i) k (g,s)).symm
    have hSyn : P.place (node.useBankPacket member i slot,p) ∉ Set.range (P.syndromePlace node member) := by
      have h := (P.useBankRetired_mem_nodeMemory node member i slot hSlot p).1
      rw [P.useBankPlace_packet] at h
      exact h
    let j : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)} :=
      ⟨P.place (node.useBankPacket member i slot,p),hSyn⟩
    change packetBit (y j.val) = packetBit (z j.val)
    apply congrArg packetBit
    apply hKeep j
    intro k b p' h
    exact useBankPacket_ne_postUseFresh node member i slot (.inr (.inr (k,b)))
      (congrArg Prod.fst (P.place.injective h))
  · funext j
    change ((E y).1).2.2.2 j = ((E z).1).2.2.2 j
    rw [P.originalNodeUseTerminalBasis_outside,P.originalNodeUseTerminalBasis_outside,
      ambientPacketBasis_unused,ambientPacketBasis_unused]
    have hSyn : j.val ∉ Set.range (P.syndromePlace node member) := fun h =>
      j.2 (P.syndromePlace_subset_fullNodeBank node member h)
    let u : {u : Fin ambient // u ∉ Set.range (P.syndromePlace node member)} := ⟨j.val,hSyn⟩
    apply hKeep u
    intro g s p h
    exact j.2 (h.symm ▸ P.cvqcPrivate1_originalDecoderFresh_mem_fullNodeBank node member g s p)

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCompressedSyndromeInputPads


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private theorem cvqcPrivate2_identityTensor_syndromeFiber {B R : Type*} [Fintype B] [DecidableEq B] [Fintype R]
    (F : Matrix R R ℂ) (ξ : B × R → ℂ) (b : B) (r : R) :
    (((1 : Matrix B B ℂ) ⊗ₖ F) *ᵥ ξ) (b,r) = (F *ᵥ (fun s => ξ (b,s))) r := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply]
  rw [Finset.sum_eq_single b]
  · simp only [if_true,one_mul]
  · intro j _ hj
    simp only [Ne.symm hj,if_false,zero_mul,Finset.sum_const_zero]
  · simp

private theorem cvqcPrivate2_middleIdentityTensor_mulVec {A B R : Type*}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype R]
    (M : Matrix A A ℂ) (F : Matrix R R ℂ) (ξ : B → ℂ) (D : A → R → ℂ)
    (a : A) (b : B) (r : R) :
    (((M ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F) *ᵥ (fun x => ξ x.1.2 * D x.1.1 x.2)) ((a,b),r) =
      (F *ᵥ (fun s => ξ b * (M *ᵥ fun u => D u s) a)) r := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun s u => F r s * (ξ b * (M a u * D u s)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single b]
  · simp only [if_true,mul_one]
    apply Finset.sum_congr rfl
    intro s _
    ac_rfl
  · intro t _ ht
    simp only [Ne.symm ht,if_false,mul_zero,zero_mul,Finset.sum_const_zero]
  · simp

private theorem cvqcPrivate2_tensorSyndromeData_multiply {v : ℕ} {B R : Type*}
    [Fintype B] [DecidableEq B] [Fintype R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (F : Matrix R R ℂ)
    (A : B → ℂ) (D : RegisterBasis v 42 → R → ℂ) (a : RegisterBasis v 42) (b : B) (r : R) :
    (((packetBankPadMatrix π k ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ F) *ᵥ
      (fun x => A x.1.2 * D x.1.1 x.2)) ((a,b),r) =
    (F *ᵥ (fun s => A b * applyRegisterPads π k D a s)) r := by
  refine (cvqcPrivate2_middleIdentityTensor_mulVec (packetBankPadMatrix π k) F A D a b r).trans ?_
  congr 1
  funext s
  exact congrArg (A b * ·) (packetBankPadMatrix_mulVec π k (fun x => D x s) a)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate2_Live (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev cvqcPrivate2_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate2_Check (v : ℕ) := (Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)
private abbrev cvqcPrivate2_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate2_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate2_Aux (v : ℕ) := SyndromeRegisters (Report v → Unit → ℂ)
private abbrev cvqcPrivate2_AuxKey (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- The syndrome packets already supplied at the original native use
boundary have their own original trap order and pad keys. -/
noncomputable def originalSyndromePaddedAux {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : cvqcPrivate2_AuxKey v) (A : cvqcPrivate2_Aux v) : cvqcPrivate2_Aux v :=
  (fun j c => encrypt π (k.1 j c) (A.1 j c),fun j c => encrypt π (k.2 j c) (A.2 j c))

/-- The ambient operator for precisely the lower use pads, leaving all
original syndrome packet coordinates unchanged. -/
noncomputable def originalNodeCompressedAmbientLowerPad
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (d : cvqcPrivate2_Lower v) : Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let C := ambientPacketBasis (P.syndromePlace node member)
  ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
      P.originalNodeCompressedLowerPad node member split tr π d).submatrix C C

/-- Move the original use terminal frame to the true syndrome input.
The independent syndrome auxiliary pads join the live data pads, and
the retired lower pads remain a single fixed physical reference operator. -/
theorem originalNodeCompressedTerminalPad_mulVec
    [DecidableEq (P.cvqcPrivate2_Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : cvqcPrivate2_Live v) (d : cvqcPrivate2_Lower v) (k : cvqcPrivate2_AuxKey v)
    (D : RegisterBasis v 42 → P.cvqcPrivate2_Ref node member → ℂ) (A : cvqcPrivate2_Aux v) :
    let place := P.syndromePlace node member
    let E := P.originalNodeUseTerminalBasis node member split tr
    let T := nativeUseLayerTerminalPadMatrix (Ref := P.cvqcPrivate2_Load node member) v split tr π l d
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π d
    let p := interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v l) k
    let ξ := ambientPacketState place (syndromeReadProduct D (originalSyndromePaddedAux π k A))
    let η := ambientPacketState place (applyRegisterPads π p (syndromeReadProduct D A))
    ((T ⊗ₖ (1 : Matrix (cvqcPrivate2_Raw v) (cvqcPrivate2_Raw v) ℂ)).submatrix E E) *ᵥ ξ = L *ᵥ η := by
  intro place E T L p ξ η
  let S := ambientPacketBasis place
  let B := syndromeRegisterBasis (Report v)
  let C := S.trans (B.prodCongr (Equiv.refl (P.cvqcPrivate2_Ref node member)))
  let R := P.originalNodeCompressedLowerPad node member split tr π d
  let M := (packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ (1 : Matrix (cvqcPrivate2_Check v) (cvqcPrivate2_Check v) ℂ)) ⊗ₖ R
  let N := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ R
  let A' := originalSyndromePaddedAux π k A
  let α (b : cvqcPrivate2_Check v) := (∏ j : Fin 3, ∏ c : Fin 9, A'.1 j c (b.2 j c) ()) *
    ∏ j : Fin 3, ∏ c : Fin 3, A'.2 j c (b.1 j c) ()
  have hξ : ξ ∘ C.symm = fun x => α x.1.2 * D x.1.1 x.2 := by
    funext x
    change α (C (C.symm x)).1.2 * D (C (C.symm x)).1.1 (C (C.symm x)).2 = _
    rw [Equiv.apply_symm_apply]
  have hη : η ∘ S.symm = fun x => α (B x.1).2 * applyRegisterPads π (nativeUseLayerSyndromeKeys v l) D (B x.1).1 x.2 := by
    funext x
    change applyRegisterPads π p (syndromeReadProduct D A) (S (S.symm x)).1 (S (S.symm x)).2 = _
    rw [Equiv.apply_symm_apply,applyRegisterPads_syndromeReadProduct]
    have hData : syndromeDataKeys p = nativeUseLayerSyndromeKeys v l := by
      unfold p interleaveSyndromeKeys syndromeDataKeys
      rw [Equiv.apply_symm_apply]
    have hAux : syndromeReportKeys p = k := by
      unfold p interleaveSyndromeKeys syndromeReportKeys
      rw [Equiv.apply_symm_apply]
    rw [hData,hAux]
    rfl
  rw [P.originalNodeCompressedTerminalPad_syndrome]
  change M.submatrix C C *ᵥ ξ = N.submatrix S S *ᵥ η
  rw [Matrix.submatrix_mulVec_equiv,Matrix.submatrix_mulVec_equiv,hξ,hη]
  funext x
  change (M *ᵥ (fun y => α y.1.2 * D y.1.1 y.2)) (C x) =
    (N *ᵥ (fun y => α (B y.1).2 * applyRegisterPads π (nativeUseLayerSyndromeKeys v l) D (B y.1).1 y.2)) (S x)
  let z := B (S x).1
  let r := (S x).2
  change (M *ᵥ (fun y => α y.1.2 * D y.1.1 y.2)) ((z.1,z.2),r) =
    (N *ᵥ (fun y => α (B y.1).2 * applyRegisterPads π (nativeUseLayerSyndromeKeys v l) D (B y.1).1 y.2)) ((S x).1,r)
  unfold M N
  rw [cvqcPrivate2_tensorSyndromeData_multiply,cvqcPrivate2_identityTensor_syndromeFiber]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedRows


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] decoderPhysicalPadTable decoderReconstructedPadTable originalDecoderPackedInput

private abbrev cvqcPrivate3_Keys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private noncomputable def cvqcPrivate3_originalDecoderPackedFaultRows {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : RegisterKeys v 42) (ψ : Qubits 42 → R → ℂ) :
    (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ :=
  let C := originalDecoderRetainedPauli (Ref := R) (fun i => p i.val)
  let F := originalDecoderEncodedLogicalInput (v := v) ψ
  let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) F
  fun w => C *ᵥ bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w

/-- The reconstructed fault has one original control component on each
measured old data packet and a separate fixed component on the retained
old data packets. These are the clear rows of the original Bell decoder. -/
noncomputable def originalDecoderReconstructedRows {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : cvqcPrivate3_Keys v) (η : R → ℂ) :
    (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ :=
  let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
  cvqcPrivate3_originalDecoderPackedFaultRows (fun j => unpermutePhysicalPad π.symm (Q j)) (decodedPhaseInput η)

theorem originalDecoderReconstructedRows_formula {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : cvqcPrivate3_Keys v) (η : R → ℂ) :
    let d := originalDecoderReconstructedOutsidePauli bad syn
    let C := originalDecoderRetainedPauli (Ref := R) (fun i => ⟨(d i).x ∘ π,(d i).z ∘ π⟩)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    originalDecoderReconstructedRows π bad syn η =
      fun w => C *ᵥ bellPairBankDataFault v 11 (clearDecoderDataFault π (decoderMeasuredControlPads bad syn)) φ w := by
  intro d C ψ φ
  let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
  let p (j : Fin 42) := unpermutePhysicalPad π.symm (Q j)
  have hMeas : (fun j => p (decoderHData j)) = clearDecoderDataFault π (decoderMeasuredControlPads bad syn) := by
    funext j
    change unpermutePhysicalPad π.symm (decoderMeasuredControlPads bad syn j) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm,clearDecoderDataFault]
  have hKeep : (fun j : OriginalDecoderOutsideData => p j.val) =
      fun j => (⟨(d j).x ∘ π,(d j).z ∘ π⟩ : Pad (Positions v)) := by
    funext j
    change unpermutePhysicalPad π.symm (d j) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm]
  change (fun w => originalDecoderRetainedPauli (Ref := R) (fun i => p i.val) *ᵥ
    bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w) = _
  rw [hMeas,hKeep]

/-- A Pauli fault on a factored original decoder input keeps every
fresh H column unchanged and routes the fault to the original control
and retained data factors. -/
theorem originalDecoderPackedProduct_dataFault {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : RegisterKeys v 42) (D : RegisterBasis v 42 → R → ℂ) (H : (Fin 11 → BellRecord v) → ℂ)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (hΦ : originalDecoderPackedInput (fun a w r => D a r * H w) =
      fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) :
    originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) p D a r * H w) =
      fun x => (originalDecoderRetainedPauli (Ref := R) (fun j => p j.val) *ᵥ
        bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ (fun j => x.1 ⟨j,Nat.zero_le _⟩)) x.2 := by
  have hMove : (fun a w r => applyRegisterPads (Equiv.refl _) p D a r * H w) =
      fun a w r => applyRegisterPads (Equiv.refl _) p (fun a' r' => D a' r' * H w) a r := by
    funext a w r
    simp only [registerPads_explicit,mul_assoc]
  exact (congrArg originalDecoderPackedInput hMove).trans (originalDecoderPackedInput_dataFault p _ _ hΦ)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalInitialCipherRows


set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate4_Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

/-- The ciphertext column for one original use at its actual six
working packets and all ten scheduled loaded resources. -/
noncomputable def nativeUseLayerInitialCipherColumn (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v)
    (b : UseDecodedRecord) (a : Qubits 6) (x : RegisterBasis v 6 × cvqcPrivate4_Tail v split tr) : ℂ :=
  (∏ j : Fin 6, cipherBasis v π (nativeUseOriginalWorkingPads p j) (a j) (x.1 j)) *
    nativeUseOriginalCipherResourceTail v split tr π p b 0 10 x.2

private theorem cvqcPrivate4_nativeUseInitialColumn_applyPad {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord) (a : Qubits 6)
    (x : RegisterBasis v 6 × cvqcPrivate4_Tail v split tr) :
    let F := packetBankPadMatrix π (nativeUseOriginalWorkingPads p)
    let G := nativeUseResourceTailPadMatrix v split tr π p 0 10
    ((F ⊗ₖ G) *ᵥ nativeUseLayerInitialClearColumn v split tr b a) x =
      nativeUseLayerInitialCipherColumn v split tr π p b a x := by
  intro F G
  let w (u : RegisterBasis v 6) := ∏ j : Fin 6, cipherBasis v (Equiv.refl _) ⟨0,0⟩ (a j) (u j)
  let r := nativeUseClearResourceTail v split tr b 0 10
  have hw : nativeUseLayerInitialClearColumn v split tr b a = fun z => w z.1 * r z.2 :=
    funext fun z => mul_comm _ _
  rw [hw]
  obtain ⟨i,j⟩ := x
  refine (tensorColumn_mulVec F G w r i j).trans ?_
  have hR := congrFun (nativeUseResourceTailPadMatrix_mulVec_clear v split tr π p b 0 10) j
  have hW : (F *ᵥ w) i = ∏ j : Fin 6, cipherBasis v π (nativeUseOriginalWorkingPads p j) (a j) (i j) := by
    let ψ (a' : Qubits 6) (_ : Unit) : ℂ := if a' = a then 1 else 0
    let k := nativeUseOriginalWorkingPads p
    have hw' : w = fun z => encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ z () := by
      funext z
      simp only [w,encodeRegister,ψ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    unfold F
    rw [hw',packetBankPadMatrix_mulVec]
    change applyRegisterPads π k (encodeRegister v 6 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ) i () = _
    rw [applyRegisterPads_encodeRegister]
    simp only [encodeRegister,ψ,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rfl
  exact congrArg₂ (· * ·) hW hR

/-- A product matrix maps a product column to the product of its
individual images, in the unchanged ordered tuple basis. -/
theorem matrixProductColumn_mulVec {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (M : I → Matrix A A ℂ) (u : I → A → ℂ) (a : I → A) :
    ((Matrix.of fun x y : I → A => ∏ i, M i (x i) (y i)) *ᵥ (fun x => ∏ i, u i (x i))) a =
      ∏ i, (M i *ᵥ u i) (a i) := by
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun i x => M i (a i) x * u i x) |>.symm

/-- The actual initial joint pad sends any coherent logical working state
to the fourteen physical ciphertext kernel columns, with the same jointly
entangled reference kept throughout the original 140-use schedule. -/
theorem nativeUseLayerOriginalPadMatrix_initial_mulVec {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (φ : (Fin 14 → Qubits 6) → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 (fun a r => φ (nativeUseLayerInitialLogicalEquiv a) r)) x =
      ∑ a : Fin 14 → Qubits 6, (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) ((E x).1 i)) *
        φ a (E x).2 := by
  intro E
  let Q (i : Fin 14) := packetBankPadMatrix π (nativeUseOriginalWorkingPads (p i)) ⊗ₖ
    nativeUseResourceTailPadMatrix v split tr π (p i) 0 10
  let A := RegisterBasis v 6 × cvqcPrivate4_Tail v split tr
  let M : Matrix (Fin 14 → A) (Fin 14 → A) ℂ := Matrix.of fun z y => ∏ i, Q i (z i) (y i)
  let P := M ⊗ₖ (1 : Matrix Ref Ref ℂ)
  let ξ := nativeUseClearLayerEncode v split tr b 0 (fun a r => φ (nativeUseLayerInitialLogicalEquiv a) r)
  let u (a : Fin 14 → Qubits 6) (z : (Fin 14 → A) × Ref) :=
    (∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (a i) (z.1 i)) * φ a z.2
  have hP : nativeUseLayerOriginalPadMatrix (Ref := Ref) v split tr π p b 0 = P.submatrix E E :=
    nativeUseLayerOriginalPadMatrix_initial v split tr π b p
  have hξ : ξ ∘ E.symm = ∑ a, u a := by
    funext z
    have h := nativeUseClearLayerEncode_initial (v := v) split tr b φ (E.symm z)
    change ξ (E.symm z) = ∑ a, u a (E (E.symm z)) at h
    rw [E.apply_symm_apply] at h
    simp only [Function.comp_apply,Finset.sum_apply]
    exact h
  change (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) x = _
  rw [hP,Matrix.submatrix_mulVec_equiv,hξ,Function.comp_apply,Matrix.mulVec_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  let z := E x
  let V (y : Fin 14 → A) := ∏ i, nativeUseLayerInitialClearColumn v split tr (b i) (a i) (y i)
  unfold P
  change ((M ⊗ₖ (1 : Matrix Ref Ref ℂ)) *ᵥ (fun y => V y.1 * φ a y.2)) (z.1,z.2) = _
  rw [tensorColumn_mulVec,Matrix.one_mulVec]
  have h := matrixProductColumn_mulVec Q (fun i => nativeUseLayerInitialClearColumn v split tr (b i) (a i)) z.1
  change (M *ᵥ V) z.1 = _ at h
  rw [h]
  apply congrArg (· * φ a z.2)
  apply Finset.prod_congr rfl
  intro i _
  exact cvqcPrivate4_nativeUseInitialColumn_applyPad split tr π (p i) (b i) (a i) (z.1 i)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCiphertextSpectator


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderPrepareAt

private abbrev cvqcPrivate5_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate5_Place (v ambient : ℕ) := Fin 78 × Fin (3*7^v) ↪ Fin ambient
private abbrev cvqcPrivate5_Bank (v k : ℕ) := OriginalDecoderRemaining k → BellRecord v

/-- An original syndrome spectator operator passes to the same carried
register through every literal native raw and Pauli response. -/
theorem originalSyndromeResponsePauli_rightReference {v ambient n : ℕ} (place : cvqcPrivate5_Place v ambient)
    (Ω : Matrix (AmbientPacketReference place) (AmbientPacketReference place) ℂ)
    (cap : ℕ) (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (q : cvqcPrivate5_Word v × cvqcPrivate5_Word v) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let E := ambientPacketBasis place
    let W := nativeOriginalSyndromePrepare place
    let V := (1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ Ω
    let T := (1 : Matrix (RegisterBasis v 42) (RegisterBasis v 42) ℂ) ⊗ₖ Ω
    nativePacketResponsePauli step (nativeOriginalSyndromeSelector v cap) msg
        (G * V.submatrix E E * Wᴴ) raw q =
      nativePacketResponsePauli step (nativeOriginalSyndromeSelector v cap) msg (G * Wᴴ) raw q * T := by
  intro E W V T
  have h := originalSyndromePrepare_intertwinesExternal place Ωᴴ
  dsimp only at h
  have hMove : V.submatrix E E * Wᴴ =
      Wᴴ * ((1 : Matrix (cvqcPrivate5_Word v) (cvqcPrivate5_Word v) ℂ) ⊗ₖ T) := by
    have hAdj := congrArg Matrix.conjTranspose h
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] using hAdj.symm
  rw [Matrix.mul_assoc G,hMove,← Matrix.mul_assoc,nativePacketResponsePauli_rightReference]

/-- The arbitrary carried operator is unaffected by every original
decoder Bell response and appears on the exact original retained chart. -/
theorem originalDecoderDirectOuter_rightReference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (cap : ℕ) (F : NativePacketPathFields n) (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (G : Matrix (Qubits n) (OriginalDecoderBasis v Ref 0) ℂ)
    (Ω : Matrix Ref Ref ℂ) :
    originalDecoderDirectOuter cap F π decoded q (G * ((1 : Matrix (cvqcPrivate5_Bank v 0) (cvqcPrivate5_Bank v 0) ℂ) ⊗ₖ Ω)) =
      originalDecoderDirectOuter cap F π decoded q G * Ω := by
  let R := originalDecoderLiteralReadPath cap F π decoded
  let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
  let T (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
    (1 : Matrix (cvqcPrivate5_Bank v k) (cvqcPrivate5_Bank v k) ℂ) ⊗ₖ Ω
  let E := originalDecoderFinalBasis v Ref
  have hMove (j : ℕ) (hj : j < 11) : T j * (W j)ᴴ =
      (W j)ᴴ * ((1 : Matrix (NativeMeasuredWord (1*(3*7^v+3*7^v))) (NativeMeasuredWord (1*(3*7^v+3*7^v))) ℂ)
        ⊗ₖ T (j+1)) := by
    have h := originalDecoderPrepareAt_intertwinesReference (Equiv.refl (Positions v)) Ωᴴ j hj
    change ((1 : Matrix _ _ ℂ) ⊗ₖ ((1 : Matrix (cvqcPrivate5_Bank v (j+1)) (cvqcPrivate5_Bank v (j+1)) ℂ) ⊗ₖ Ωᴴ)) * W j =
      W j * ((1 : Matrix (cvqcPrivate5_Bank v j) (cvqcPrivate5_Bank v j) ℂ) ⊗ₖ Ωᴴ) at h
    have hAdj := congrArg Matrix.conjTranspose h
    simpa only [T,Matrix.conjTranspose_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,Matrix.conjTranspose_conjTranspose] using hAdj.symm
  have hStep := R.fixedDirectPauliOperator_rightReference W T 0 11
    (fun j _ hj => hMove j hj) q G
  have hEnd : (T 11).submatrix E.symm E.symm = Ω := by
    ext a b
    let _ : IsEmpty (OriginalDecoderRemaining 11) :=
      ⟨fun j => (Nat.not_le_of_lt j.val.isLt j.2).elim⟩
    have hEq : (E.symm a).1 = (E.symm b).1 := Subsingleton.elim _ _
    change (1 : Matrix (cvqcPrivate5_Bank v 11) (cvqcPrivate5_Bank v 11) ℂ) (E.symm a).1 (E.symm b).1 * Ω a b = _
    rw [Matrix.one_apply,if_pos hEq,one_mul]
  change (R.fixedDirectPauliOperator W 0 11 q (G * T 0)).submatrix id E.symm =
    (R.fixedDirectPauliOperator W 0 11 q G).submatrix id E.symm * Ω
  rw [hStep,← hEnd]
  let H : Matrix (Qubits n) (OriginalDecoderBasis v Ref 11) ℂ := R.fixedDirectPauliOperator W 0 11 q G
  change (H * T 11).submatrix id E.symm = H.submatrix id E.symm * (T 11).submatrix E.symm E.symm
  exact (Matrix.submatrix_mul_equiv H (T 11) id E.symm E.symm).symm

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryInput


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderPadMatrix
  originalDecoderPackedInput originalDecoderLiteralReadPath

/-- A physical CNOT word acts on the packet coordinates and preserves
an independently carried function of its reference. -/
theorem runAddressedCnotCipher_carryReference {v m : ℕ} {A R : Type*} (gs : List (Fin 2 ↪ Fin m))
    (f : RegisterBasis v m → R → ℂ) (e : A → R) (g : A → ℂ) :
    runAddressedCnotCipher id gs (fun a r => f a (e r)*g r) =
      fun a r => runAddressedCnotCipher id gs f a (e r)*g r := by
  induction gs generalizing f with
  | nil => rfl
  | cons q gs ih => exact ih (physicalCNOTAt q f)

/-- The arbitrary clear data on the original decoder physically follows
the inverse CNOTs, with the eleven original Hadamard pairs carried as a
separate tensor factor and the entire outside amplitude retained. -/
noncomputable def originalDecoderClearPacked {v : ℕ} {R : Type*}
    (ψ : RegisterBasis v 42 → R → ℂ) :
    OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0 → ℂ :=
  originalDecoderPackedInput fun a b r =>
    runThreeBlockCnot outerDecoderGates ψ a r *
      ∏ j : Fin 11, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate6_Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)

/-- The arbitrary input after original syndrome contraction and before
the literal inverse-CNOT command. The input need not lie in any
code or trap subspace. -/
noncomputable def originalDecoderArbitrarySyndromeInput
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) : P.cvqcPrivate6_Input node member → ℂ :=
  let basis (r : AmbientPacketReference (P.syndromePlace node member)) :=
    P.originalDecoderFullInputBasis node member (0,r)
  let t a r := ψ a (basis r).2.2.2 *
    ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2
      ((basis r).1 ⟨j,Nat.zero_le _⟩).2 ((basis r).2.2.1 j)
  fun x => applyRegisterPads π k t x.1 x.2

/-- On the original inverse-CNOT chart, arbitrary coherent data and
its eleven original Hadamard pairs have the literal padded packed
amplitude on the unchanged original external reference. -/
theorem originalDecoderFullSyndromePrepare_arbitraryPacked
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) :
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let D := runThreeBlockCnot outerDecoderGates ψ
    let θ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : P.OriginalDecoderExternalReference node member) :=
      applyRegisterPads π k' D a r *
        ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2 (b j).1 (b j).2
    P.originalDecoderFullSyndromePrepare node member *ᵥ
        P.originalDecoderArbitrarySyndromeInput node member π k fresh ψ = originalDecoderPackedInput θ := by
  intro k' D θ
  let E := P.originalDecoderFullInputBasis node member
  let lift (r : AmbientPacketReference (P.syndromePlace node member)) := E (0,r)
  let f (r : AmbientPacketReference (P.syndromePlace node member)) := ∏ j : Fin 11,
    encryptedHadamardResource v π (fresh j).1 (fresh j).2 ((lift r).1 ⟨j,Nat.zero_le _⟩).2 ((lift r).2.2.1 j)
  funext x
  obtain ⟨⟨a,r⟩,rfl⟩ := E.surjective x
  have hCarry : runThreeBlockCnot outerDecoderGates (fun a r => ψ a (lift r).2.2.2 * f r) =
      fun a r => D a (lift r).2.2.2 * f r := by
    simp only [D,runThreeBlockCnot_eq_word]
    exact runAddressedCnotCipher_carryReference (threeBlockCNOTWord outerDecoderGates) ψ
      (fun r => (lift r).2.2.2) f
  change (P.originalDecoderFullSyndromePrepare node member *ᵥ
    (fun x => applyRegisterPads π k (fun a r => ψ a (lift r).2.2.2 * f r) x.1 x.2)) (E (a,r)) = _
  rw [P.originalDecoderFullSyndromePrepare_apply,originalDecoderInverseCNOT_applyRegisterPads,hCarry]
  let b₁ (j : Fin 11) (u : Positions v) :=
    packetBit (r (P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv u)))
  let b₂ (j : Fin 11) (u : Positions v) :=
    packetBit (r (P.originalDecoderSecondFreshPlace node member (j,finProdFinEquiv u)).val)
  have hFirst (j : Fin 11) : ((lift r).1 ⟨j,Nat.zero_le _⟩).2 = b₁ j := by
    funext u
    exact (P.originalDecoderSyndromeBasis_selectedPair node member 0 r j u).2
  have hSecond (j : Fin 11) : (lift r).2.2.1 j = b₂ j := by
    funext u
    exact P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (0,r)).2 j u
  have hExt : (lift r).2.2.2 = (E (a,r)).2.2.2 := rfl
  rw [P.originalDecoderFullInputBasis_packed]
  simp only [registerPads_explicit,θ,f,hFirst,hSecond,hExt,← mul_assoc]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end


