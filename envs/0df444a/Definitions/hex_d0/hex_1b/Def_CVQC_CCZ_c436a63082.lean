-- Prove2me | Definitions.hex_d0.hex_1b.Def_CVQC_CCZ_c436a63082
-- name    : CVQC_CCZ_c436a63082
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:55:51.999949+00:00
-- url     : https://prove2.me/theorems/d01ba3b6-d79c-5bf5-8263-a2a08bd16adf
-- title:
--   CCZ Native Original One Bad Clear Syndrome
-- statement:
--   - **CCZ Native Original One Bad Clear Syndrome.** The scalar of the physically shifted clear syndrome contraction, with its exact original X/Z response phases.
--   - **CCZ Native Original Parent Reference.** The decoder's remaining physical reference consists of the exact 140-use report directions and the original unopened passive reference. The chosen chart resets the already separated lower and H endpoints.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadClearSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadClearSyndrome.lean), [Lem_QSampVerif_CCZNativeOriginalParentReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalParentReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadClearSyndrome.lean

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

import Definitions.hex_62.hex_04.Def_CVQC_CCZ_9849c0d5ab
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadClearSyndrome


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private def cvqcPrivate1_bringSyndromePauliClear {v : ℕ} (π : Equiv.Perm (Positions v)) (q : cvqcPrivate1_Syn v) : cvqcPrivate1_Syn v :=
  (fun j c => ⟨(q.1 j c).x ∘ π,(q.1 j c).z ∘ π⟩,
   fun j c => ⟨(q.2 j c).x ∘ π,(q.2 j c).z ∘ π⟩)

private def cvqcPrivate1_bringSyndromeRawClear {v : ℕ} (π : Equiv.Perm (Positions v))
    (r : SyndromeRegisters (Report v)) : SyndromeRegisters (Report v) :=
  (fun j c => r.1 j c ∘ π,fun j c => r.2 j c ∘ π)

private noncomputable def cvqcPrivate1_bringSyndromeWordClear {v : ℕ} (π : Equiv.Perm (Positions v)) (r : cvqcPrivate1_Word v) : cvqcPrivate1_Word v :=
  (nativeOriginalSyndromeWord v).symm (cvqcPrivate1_bringSyndromeRawClear π (nativeOriginalSyndromeWord v r))

private theorem cvqcPrivate1_clearSyndromeWord_add {v : ℕ} (π : Equiv.Perm (Positions v)) (y : cvqcPrivate1_Word v) (q : cvqcPrivate1_Syn v) :
    nativeOriginalSyndromeWord v (cvqcPrivate1_bringSyndromeWordClear π y+(nativeOriginalSyndromeMaskEquiv v (cvqcPrivate1_bringSyndromePauliClear π q)).1) =
      cvqcPrivate1_bringSyndromeRawClear π (nativeOriginalSyndromeWord v (y+(nativeOriginalSyndromeMaskEquiv v q).1)) := by
  rw [nativeOriginalSyndromeWord_add,nativeOriginalSyndromeWord_add]
  simp only [cvqcPrivate1_bringSyndromeWordClear,nativeOriginalSyndromeMaskEquiv,Equiv.coe_fn_mk,Equiv.apply_symm_apply,
    cvqcPrivate1_bringSyndromePauliClear,cvqcPrivate1_bringSyndromeRawClear]
  rfl

private theorem cvqcPrivate1_clearSyndromeWord_accept {v : ℕ} (π : Equiv.Perm (Positions v)) (y : cvqcPrivate1_Word v)
    (hy : y ∈ nativeOriginalSyndromeAccept v π) :
    zeroSyndromeAccepted v (Equiv.refl _) (zeroSyndromePads v)
      (nativeOriginalSyndromeWord v (cvqcPrivate1_bringSyndromeWordClear π y)) := by
  unfold nativeOriginalSyndromeAccept at hy
  have H : zeroSyndromeAccepted v π (zeroSyndromePads v) (nativeOriginalSyndromeWord v y) :=
    (Finset.mem_filter.mp hy).2
  simp only [cvqcPrivate1_bringSyndromeWordClear,Equiv.apply_symm_apply]
  unfold zeroSyndromeAccepted at H ⊢
  simpa only [decodeRawZ,decodeRawX,rawZIndex,rawXIndex,zeroSyndromePads,add_zero,
    Equiv.coe_refl,Function.comp_id,cvqcPrivate1_bringSyndromeRawClear] using H

private theorem cvqcPrivate1_syndromeRegisterZeroPad {v n : ℕ} {R : Type*} (φ : RegisterBasis v n → R → ℂ) :
    applyRegisterPads (Equiv.refl _) (fun _ => ⟨0,0⟩) φ = φ := by
  funext a r
  rw [registerPads_explicit]
  simp only [rawZIndex,Equiv.coe_refl,Function.comp_id,add_zero,zero_dotProduct,PauliBinary.sign_zero,
    Finset.prod_const_one,one_mul]

private theorem cvqcPrivate1_originalSyndromeClearRow_refCongr
    (π : Equiv.Perm (Positions v)) (s : cvqcPrivate1_Word v) (a : RegisterBasis v 42) (r : P.cvqcPrivate1_Ext node member)
    (D D' : RegisterBasis v 42 → P.cvqcPrivate1_Ext node member → ℂ) (h : ∀ x, D x r = D' x r) :
    P.originalSyndromeArbitraryClearRow node member π s D a r =
      P.originalSyndromeArbitraryClearRow node member π s D' a r := by
  unfold originalSyndromeArbitraryClearRow physicalSyndromeRead
  rw [runSyndromeCipher_eq_word,runSyndromeCipher_eq_word]
  apply Finset.sum_congr rfl
  intro u _
  apply congrArg (_ * ·)
  apply syndromeCnotWord_refCongr
  intro x
  unfold syndromeReadProduct
  dsimp only
  rw [h]

/-- The scalar of the physically shifted clear syndrome contraction,
with its exact original X/Z response phases. -/
noncomputable def originalClearSyndromePauliScalar {v : ℕ}
    (π : Equiv.Perm (Positions v)) (y : cvqcPrivate1_Word v) (q : cvqcPrivate1_Syn v) : ℂ :=
  let Q := cvqcPrivate1_bringSyndromePauliClear π q
  let z := cvqcPrivate1_bringSyndromeWordClear π y
  let mask := nativeOriginalSyndromeMaskEquiv v Q
  (sign (syndromeXPadPhase Q) * sign (mask.2 ⬝ᵥ (z+mask.1))) *
    referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) Q (nativeOriginalSyndromeWord v z)

private theorem cvqcPrivate1_originalSyndromeSign_norm (b : ZMod 2) : ‖sign b‖ = 1 := by
  have hb : b = 0 ∨ b = 1 := by decide +revert
  rcases hb with rfl | rfl <;> simp

private theorem cvqcPrivate1_originalSyndromeReference_norm {v : ℕ}
    (q : cvqcPrivate1_Syn v) (r : SyndromeRegisters (Report v)) :
    ‖referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) q r‖ =
      ‖referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) (zeroSyndromePads v) r‖ := by
  simp only [referenceSyndromeAmplitude,norm_mul,norm_prod,cvqcPrivate1_originalSyndromeSign_norm,one_mul]

private def cvqcPrivate1_originalSyndromeRawPerm {v : ℕ} (π : Equiv.Perm (Positions v)) :
    Equiv.Perm (SyndromeRegisters (Report v)) where
  toFun := cvqcPrivate1_bringSyndromeRawClear π
  invFun := cvqcPrivate1_bringSyndromeRawClear π.symm
  left_inv r := by apply Prod.ext <;> funext j c u <;> simp [cvqcPrivate1_bringSyndromeRawClear]
  right_inv r := by apply Prod.ext <;> funext j c u <;> simp [cvqcPrivate1_bringSyndromeRawClear]

/-- The original clear syndrome coefficient, including its measured
Pauli phase and exact trap permutation, has total squared norm one.
The strictly accepted original syndrome reports are a subfamily. -/
theorem originalClearSyndromePauliScalar_weight {v : ℕ}
    (π : Equiv.Perm (Positions v)) (q : cvqcPrivate1_Syn v) :
    (∑ s : cvqcPrivate1_Word v, ‖originalClearSyndromePauliScalar π s q‖ ^ 2) = 1 := by
  let E := (nativeOriginalSyndromeWord v).trans (cvqcPrivate1_originalSyndromeRawPerm π)
  let f (r : SyndromeRegisters (Report v)) :=
    ‖referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) (zeroSyndromePads v) r‖ ^ 2
  have h (s : cvqcPrivate1_Word v) : ‖originalClearSyndromePauliScalar π s q‖ ^ 2 = f (E s) := by
    simp only [originalClearSyndromePauliScalar,norm_mul,cvqcPrivate1_originalSyndromeSign_norm,one_mul,
      cvqcPrivate1_originalSyndromeReference_norm,cvqcPrivate1_bringSyndromeWordClear,Equiv.apply_symm_apply,f,E,Equiv.trans_apply]
    rfl
  exact (Finset.sum_congr rfl (fun s _ => h s)).trans
    ((E.sum_comp f).trans (honestSyndrome_weight v (Equiv.refl _) (zeroSyndromePads v)))

theorem originalClearSyndromePauliScalar_accepted_weight_le {v : ℕ}
    (π : Equiv.Perm (Positions v)) (q : cvqcPrivate1_Syn v) :
    (∑ s ∈ nativeOriginalSyndromeAccept v π, ‖originalClearSyndromePauliScalar π s q‖ ^ 2) ≤ 1 := by
  rw [← originalClearSyndromePauliScalar_weight π q]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem cvqcPrivate1_syndromeTwoSigns_sq (a b : ZMod 2) : (sign a * sign b) * (sign a * sign b) = 1 := by
  rw [← PauliBinary.sign_add,← PauliBinary.sign_add,show (a+b)+(a+b)=0 from (by decide : ∀ z : ZMod 2, z+z=0) (a+b)]
  exact PauliBinary.sign_zero

/-- In the original arbitrary clear expansion a syndrome row with
one unsupported coordinate is exactly its reconstructed Pauli row.
The coefficients may depend arbitrarily on the retained reference.
The equality holds before any of the subsequent decoder masks are summed. -/
theorem originalSyndromeArbitraryClearRow_oneBad
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (y : cvqcPrivate1_Word v) (q : cvqcPrivate1_Syn v)
    (hy : y ∈ nativeOriginalSyndromeAccept v π)
    (M : P.cvqcPrivate1_Ext node member → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (η : Blocks Logical → P.cvqcPrivate1_Ext node member → ℂ) :
    let D := sourceClearSyndromeData v η
    let ξ (a : RegisterBasis v 42) (r : P.cvqcPrivate1_Ext node member) := syndromeLiveOperator bad (M r) D a r
    let f := unpermuteSyndromeFlips π q
    let R := reconstructedTriple bad f
    let c := originalClearSyndromePauliScalar π y q
    P.originalSyndromeArbitraryClearRow node member π (y+(nativeOriginalSyndromeMaskEquiv v q).1) ξ =
      fun a r => c * (oneBadCoefficient v bad (M r) f * syndromeLivePauli bad R D a r) := by
  intro D ξ f R c
  funext a r
  let D' := syndromeLiveOperator bad (M r) D
  rw [P.cvqcPrivate1_originalSyndromeClearRow_refCongr node member π _ a r ξ D' (fun _ => rfl)]
  let Q := cvqcPrivate1_bringSyndromePauliClear π q
  let z := cvqcPrivate1_bringSyndromeWordClear π y
  let mask := nativeOriginalSyndromeMaskEquiv v Q
  let raw := nativeOriginalSyndromeWord v z
  let τ := runSyndromeCipher (syndromeReadProduct D' (clearSyndromeAncillas v))
  let A := physicalSyndromeRead (syndromeMeasuredFault Q τ) raw a r
  let phase := sign (syndromeXPadPhase Q) * sign (mask.2 ⬝ᵥ (z+mask.1))
  let ref := referenceSyndromeAmplitude v (Equiv.refl _) (zeroSyndromePads v) Q raw
  let coef := oneBadCoefficient v bad (M r) f
  let out := syndromeLivePauli bad R D a r
  let k : RegisterKeys v 42 := fun _ => ⟨0,0⟩
  let zero := zeroSyndromePads v
  have hInter : interleaveSyndromeKeys k zero = (fun _ => ⟨0,0⟩) := by
    let E := syndromeRegisterBasis (Pad (Positions v))
    apply E.injective
    change E (E.symm (k,zero.2,zero.1)) = _
    rw [E.apply_symm_apply]
    rfl
  have hS : runSyndromeKeys (interleaveSyndromeKeys k zero) = (fun _ => ⟨0,0⟩) := by
    rw [hInter,runSyndromeKeys_zero]
  have hGood : zeroSyndromeAccepted v (Equiv.refl _) (syndromeReportKeys (runSyndromeKeys (interleaveSyndromeKeys k zero))) raw := by
    rw [hS]
    exact cvqcPrivate1_clearSyndromeWord_accept π y hy
  have hF := literalSyndromeOperator_reconstructed (Equiv.refl _) bad (M r) k zero Q η raw hGood a r
  dsimp only at hF
  unfold literalSyndromeOperator at hF
  rw [hS,appendSyndromeCipher_applyRegisterPads,hInter,cvqcPrivate1_syndromeRegisterZeroPad,
    show syndromeDataKeys (fun _ : Fin 78 => (⟨0,0⟩ : Pad (Positions v))) = k from rfl,
    show syndromeReportKeys (fun _ : Fin 78 => (⟨0,0⟩ : Pad (Positions v))) = zero from rfl,
    show k = fun _ => ⟨0,0⟩ from rfl,cvqcPrivate1_syndromeRegisterZeroPad] at hF
  have hf : unpermuteSyndromeFlips (Equiv.refl _) Q = f := rfl
  rw [hf] at hF
  change A = coef * (ref * out) at hF
  have hA := nativeOriginalSyndromeFault_transport Q τ z a r
  dsimp only at hA
  rw [cvqcPrivate1_clearSyndromeWord_add] at hA
  have hTransport : A = phase * P.originalSyndromeArbitraryClearRow node member π
      (y+(nativeOriginalSyndromeMaskEquiv v q).1) D' a r := by
    simpa only [A,raw,phase,mask,τ,originalSyndromeArbitraryClearRow,cvqcPrivate1_bringSyndromeRawClear,← mul_assoc] using hA
  calc
    _ = phase * A := by
      let out' := P.originalSyndromeArbitraryClearRow node member π
        (y+(nativeOriginalSyndromeMaskEquiv v q).1) D' a r
      have hp : phase * phase = 1 := cvqcPrivate1_syndromeTwoSigns_sq _ _
      exact (one_mul out').symm.trans ((congrArg (· * out') hp.symm).trans
        ((mul_assoc phase phase out').trans (congrArg (phase * ·) hTransport.symm)))
    _ = c * (coef * out) := by
      rw [hF]
      change phase * (coef * (ref * out)) = (phase * ref) * (coef * out)
      ac_rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalParentReference


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate2_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate2_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate2_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate2_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate2_Pair (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11
private abbrev cvqcPrivate2_Active (v : ℕ) := SyndromeRetiredBank v × cvqcPrivate2_Pair v
private abbrev cvqcPrivate2_Raw (v : ℕ) := Fin 14 → UseBankReports v

def decoderFreshPairBasis (v : ℕ) : (Fin 11 × Fin 2 → Report v) ≃ cvqcPrivate2_Pair v where
  toFun f := (fun j => f (j,0),fun j => f (j,1))
  invFun p a := Fin.cases (p.1 a.1) (fun _ => p.2 a.1) a.2
  left_inv f := by
    funext a
    obtain ⟨i,j⟩ := a
    fin_cases j <;> rfl
  right_inv _ := rfl

private noncomputable def cvqcPrivate2_originalNodeUsePassiveChart
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    P.cvqcPrivate2_Ref node member ≃ cvqcPrivate2_Active v × (cvqcPrivate2_Raw v × P.cvqcPrivate2_Passive node member) :=
  let E := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let F := decoderFreshPairBasis v
  let reorder : P.OriginalNodeSyndromeResidual node member ≃ cvqcPrivate2_Active v × (cvqcPrivate2_Raw v × P.cvqcPrivate2_Passive node member) :=
    ⟨fun x => ((x.1,F x.2.1.2.1),x.2.2,(x.2.1.1,x.2.1.2.2)),
     fun x => (x.1.1,(x.2.2.1,F.symm x.1.2,x.2.2.2),x.2.1),
     fun x => by simp only [Equiv.symm_apply_apply,Prod.eta],
     fun x => by simp only [Equiv.apply_symm_apply,Prod.eta]⟩
  E.trans reorder

private noncomputable def cvqcPrivate2_originalNodeDecoderPassiveChart :
    P.cvqcPrivate2_Ref node member ≃ cvqcPrivate2_Active v × P.cvqcPrivate2_Rest node member :=
  let E := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let swap : cvqcPrivate2_Pair v × (SyndromeRetiredBank v × P.cvqcPrivate2_Rest node member) ≃ cvqcPrivate2_Active v × P.cvqcPrivate2_Rest node member :=
    ⟨fun x => ((x.2.1,x.1),x.2.2),fun x => (x.1.2,x.1.1,x.2),fun _ => rfl,fun _ => rfl⟩
  E.trans (((Equiv.refl _).prodCongr L).trans swap)

private theorem cvqcPrivate2_originalNodePassiveCharts_agree
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.cvqcPrivate2_Ref node member) :
    (P.cvqcPrivate2_originalNodeUsePassiveChart node member split tr r).1 =
      (P.cvqcPrivate2_originalNodeDecoderPassiveChart node member r).1 := by
  let E := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let y := P.syndromeFiberBase node member r
  let S := ambientPacketBasis (P.syndromePlace node member)
  let F := P.originalNodeUseTerminalBasis node member split tr
  have hR : (S y).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
  change ((E r).1,decoderFreshPairBasis v (E r).2.1.2.1) = ((L (J r).2).1,(J r).1)
  apply Prod.ext
  · have h₁ := P.originalNodeCompressedSyndromeBasis_lower node member split tr y
    change (E r).1 = (P.originalUseSyndromeReferenceBasis node member (S y).2).1 at h₁
    rw [hR] at h₁
    exact h₁.trans (P.originalDecoderLowerBasis_syndrome node member 0 r).symm
  · apply Prod.ext
    · funext g p
      change ((F y).1).2.2.1 (.inr (.inr (g,0))) p = (J r).1.1 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderFirstFreshPlace node member (g,finProdFinEquiv p)
      have hFirst : (J r).1.1 g p = packetBit (r j) := relativePacketBasis_placed _ _ _ _
      rw [hFirst,← hR,ambientPacketBasis_unused]
      rfl
    · funext g p
      change ((F y).1).2.2.1 (.inr (.inr (g,1))) p = (J r).1.2 g p
      rw [P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at]
      let j := P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv p)
      have hSecond : (J r).1.2 g p = packetBit (r j.val) := relativePacketBasis_placed _ _ _ _
      rw [hSecond,← hR,ambientPacketBasis_unused]
      rfl

private noncomputable def cvqcPrivate2_productSecondEquiv {A B C D : Type*} (z : B)
    (E : A ≃ B × C) (F : A ≃ B × D) (h : ∀ a, (E a).1 = (F a).1) : C ≃ D where
  toFun c := (F (E.symm (z,c))).2
  invFun d := (E (F.symm (z,d))).2
  left_inv c := by
    let a := E.symm (z,c)
    have h₁ : (F a).1 = z := (h a).symm.trans (congrArg Prod.fst (E.apply_symm_apply (z,c)))
    have hF : F a = (z,(F a).2) := Prod.ext h₁ rfl
    change (E (F.symm (z,(F a).2))).2 = c
    rw [← hF,F.symm_apply_apply]
    exact congrArg Prod.snd (E.apply_symm_apply (z,c))
  right_inv d := by
    let a := F.symm (z,d)
    have h₁ : (E a).1 = z := (h a).trans (congrArg Prod.fst (F.apply_symm_apply (z,d)))
    have hE : E a = (z,(E a).2) := Prod.ext h₁ rfl
    change (F (E.symm (z,(E a).2))).2 = d
    rw [← hE,E.symm_apply_apply]
    exact congrArg Prod.snd (F.apply_symm_apply (z,d))

/-- The decoder's remaining physical reference consists of the exact
140-use report directions and the original unopened passive reference.
The chosen chart resets the already separated lower and H endpoints. -/
noncomputable def originalNodeParentReferenceEquiv
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    P.cvqcPrivate2_Rest node member ≃ cvqcPrivate2_Raw v × P.cvqcPrivate2_Passive node member :=
  cvqcPrivate2_productSecondEquiv (0 : cvqcPrivate2_Active v) (P.cvqcPrivate2_originalNodeDecoderPassiveChart node member)
    (P.cvqcPrivate2_originalNodeUsePassiveChart node member split tr)
    (fun r => (P.cvqcPrivate2_originalNodePassiveCharts_agree node member split tr r).symm)


private theorem cvqcPrivate2_originalNodeUsePassiveChart_sameDecoderReference
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (r t : P.cvqcPrivate2_Ref node member)
    (h : (P.originalNodeSyndromeDecoderExternalBasis node member r).2 =
      (P.originalNodeSyndromeDecoderExternalBasis node member t).2) :
    (P.cvqcPrivate2_originalNodeUsePassiveChart node member split tr r).2 =
      (P.cvqcPrivate2_originalNodeUsePassiveChart node member split tr t).2 := by
  let F := P.originalNodeUseTerminalBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let S := ambientPacketBasis (P.syndromePlace node member)
  let x := P.syndromeFiberBase node member r
  let y := P.syndromeFiberBase node member t
  change ((F x).2,((F x).1.2.1,(F x).1.2.2.2)) = ((F y).2,((F y).1.2.1,(F y).1.2.2.2))
  apply Prod.ext
  · funext i s j p
    change (F x).2 i s j p = (F y).2 i s j p
    rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let slot := nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get j)
    let w := finProdFinEquiv p
    have hSlot (k : Fin 3) : slot ≠ useBankOutputSlot node member i k :=
      terminalRaw_ne_work split tr (member node i) i ⟨s,j⟩ k
    have hNot : P.place (node.useBankPacket member i slot,w) ∉ Set.range (P.syndromePlace node member) := by
      have ht := (P.useBankRetired_mem_nodeMemory node member i slot hSlot w).1
      rw [P.useBankPlace_packet] at ht
      exact ht
    let a : {k : Fin ambient // k ∉ Set.range (P.syndromePlace node member)} := ⟨P.place (node.useBankPacket member i slot,w),hNot⟩
    let J₁ := P.originalDecoderFirstFreshPlace node member
    let J₂ := P.originalDecoderSecondFreshPlace node member
    have hFresh (g : Fin 11) (k : Fin 2) (u : Fin (3*7^v)) :
        P.place (.inr (node,CCZNodeAuxPacket.decoderH g k),u) ≠ a.val := by
      intro ha
      exact useBankPacket_ne_postUseFresh node member i slot (.inr (.inr (g,k)))
        (congrArg Prod.fst (P.place.injective ha.symm))
    have h₁ : a ∉ Set.range J₁ := by
      rintro ⟨⟨g,u⟩,ha⟩
      exact hFresh g 0 u (congrArg Subtype.val ha)
    have h₂ : (⟨a,h₁⟩ : {j // j ∉ Set.range J₁}) ∉ Set.range J₂ := by
      rintro ⟨⟨g,u⟩,ha⟩
      exact hFresh g 1 u (congrArg (Subtype.val ∘ Subtype.val) ha)
    let z := (⟨⟨a,h₁⟩,h₂⟩ : {j // j ∉ Set.range J₂})
    have hxy : r a = t a :=
      (P.originalNodeSyndromeDecoderExternalBasis_at node member r a h₁ h₂).symm.trans
        ((congrFun h z).trans (P.originalNodeSyndromeDecoderExternalBasis_at node member t a h₁ h₂))
    change packetBit (x a.val) = packetBit (y a.val)
    apply congrArg packetBit
    rw [← ambientPacketBasis_unused _ x a,← ambientPacketBasis_unused _ y a]
    have hx : (S x).2 = r := congrArg Prod.snd (S.apply_symm_apply (0,r))
    have hy : (S y).2 = t := congrArg Prod.snd (S.apply_symm_apply (0,t))
    rw [hx,hy]
    exact hxy
  · have h₁ := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
    have h₂ := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr t
    dsimp only at h₁ h₂
    change ((F x).1.2.1,(F x).1.2.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr (J r).2 at h₁
    change ((F y).1.2.1,(F y).1.2.2.2) = P.originalNodeDecoderPassiveSpectators node member split tr (J t).2 at h₂
    exact h₁.trans ((congrArg (P.originalNodeDecoderPassiveSpectators node member split tr) h).trans h₂.symm)

/-- The actual use replies survive only as their fixed physical basis
label. The passive input agrees with the decoder's external projection
at every original lower and fresh endpoint value. -/
theorem originalNodeParentReferenceEquiv_at
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (r : P.cvqcPrivate2_Ref node member) :
    let F := P.originalNodeUseTerminalBasis node member split tr
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let L := P.originalDecoderLowerBasis node member
    P.originalNodeParentReferenceEquiv node member split tr (L (J r).2).2 =
      ((F (P.syndromeFiberBase node member r)).2,P.originalNodeDecoderPassiveSpectators node member split tr (J r).2) := by
  intro F J L
  let E := P.cvqcPrivate2_originalNodeUsePassiveChart node member split tr
  let D := P.cvqcPrivate2_originalNodeDecoderPassiveChart node member
  let r' := D.symm (0,(L (J r).2).2)
  let r'' := J.symm (0,(J r).2)
  have hD : D r' = (0,(L (J r).2).2) := D.apply_symm_apply _
  have hJ : J r'' = (0,(J r).2) := J.apply_symm_apply _
  have hD₁ : (J r').1 = 0 := congrArg (fun x => x.1.2) hD
  have hD₂ := congrArg (Prod.snd : cvqcPrivate2_Active v × P.cvqcPrivate2_Rest node member → P.cvqcPrivate2_Rest node member) hD
  change (L (J r').2).2 = (L (J r).2).2 at hD₂
  have hJ₁ : (J r'').1 = 0 := congrArg Prod.fst hJ
  have hJ₂ := congrArg (Prod.snd : cvqcPrivate2_Pair v × P.cvqcPrivate2_Ext node member → P.cvqcPrivate2_Ext node member) hJ
  change (J r'').2 = (J r).2 at hJ₂
  have h : (P.originalUseSyndromeReferenceBasis node member r').2 =
      (P.originalUseSyndromeReferenceBasis node member r'').2 := by
    apply (P.originalSyndromeLowerFreshComplement_eq_iff node member r' r'').2
    change (J r').1 = (J r'').1 ∧ (L (J r').2).2 = (L (J r'').2).2
    exact ⟨hD₁.trans hJ₁.symm,hD₂.trans (congrArg (Prod.snd ∘ L) hJ₂.symm)⟩
  have hE : (E r').2 = (E r'').2 := by
    let A := P.originalNodeCompressedSyndromeResidualBasis node member split tr
    let rest (x : P.OriginalNodeSyndromeSpectators node member × cvqcPrivate2_Raw v) := (x.2,x.1.1,x.1.2.2)
    have hC : (A r').2 = (A r'').2 := P.originalNodeCompressedSyndromeResidualBasis_second node member split tr r' r'' h
    exact congrArg rest hC
  have hE' : (E r'').2 = (E r).2 :=
    P.cvqcPrivate2_originalNodeUsePassiveChart_sameDecoderReference node member split tr r'' r hJ₂
  have hPassive := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  dsimp only at hPassive
  exact hE.trans (hE'.trans (congrArg (fun a => ((F (P.syndromeFiberBase node member r)).2,a)) hPassive))


/-- The clear reference after lower retirement is exactly the original
passive amplitude at its own physical addresses. -/
theorem originalNodeParentReference_passive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (l : SyndromeRetiredBank v) (r : P.cvqcPrivate2_Rest node member) :
    let L := P.originalDecoderLowerBasis node member
    P.originalNodeDecoderPassiveSpectators node member split tr (L.symm (l,r)) =
      (P.originalNodeParentReferenceEquiv node member split tr r).2 := by
  intro L
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let t := J.symm (0,L.symm (l,r))
  have hJ : (J t).2 = L.symm (l,r) := congrArg
    (Prod.snd : cvqcPrivate2_Pair v × P.cvqcPrivate2_Ext node member → P.cvqcPrivate2_Ext node member) (J.apply_symm_apply (0,L.symm (l,r)))
  have h := P.originalNodeParentReferenceEquiv_at node member split tr t
  dsimp only at h
  change P.originalNodeParentReferenceEquiv node member split tr (L (J t).2).2 = _ at h
  rw [hJ,L.apply_symm_apply] at h
  exact (congrArg Prod.snd h).symm

/-- Restoring the retired lower basis word reads back exactly the
original lower coordinates on the designated invocation. -/
theorem originalNodeParentReference_lower
    (l : SyndromeRetiredBank v) (r : P.cvqcPrivate2_Rest node member) (i : Fin 14) (j : Fin 6) :
    let L := P.originalDecoderLowerBasis node member
    P.originalUseDecoderLowerBank node member (L.symm (l,r)) i j = l (i,j) := by
  intro L
  exact (P.originalDecoderLowerBasis_at node member (L.symm (l,r)) i j).symm.trans
    (congrFun (congrArg Prod.fst (L.apply_symm_apply (l,r))) (i,j))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


