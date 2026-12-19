-- Prove2me | Definitions.hex_03.hex_8d.Def_CVQC_CCZ_c167060043
-- name    : CVQC_CCZ_c167060043
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:24:03.94168+00:00
-- url     : https://prove2.me/theorems/038d5efe-d101-5862-b630-94d26372c0ac
-- title:
--   CCZ Native Original Use Syndrome Reference
-- statement:
--   - **CCZ Native Original Use Syndrome Reference.** The original retained lower endpoint selected at a controlled cut.
--   - **CCZ Native Original Syndrome Decoder Operator.** The bare 42-packet basis permutation of the original inverse CNOT decoder, independent of any packet in its carried reference.
--   - **CCZ Native Original Use Syndrome Pads.** Exactly the selected native lower pads act on the syndrome reference. All other original physical wires in that reference remain carried.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalUseSyndromeReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseSyndromeReference.lean), [Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderOperator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderOperator.lean), [Lem_QSampVerif_CCZNativeOriginalUseSyndromePads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseSyndromePads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalUseSyndromeReference.lean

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

import Definitions.hex_fb.hex_45.Def_CVQC_CCZ_270b2e02ec
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999
import Definitions.hex_13.hex_d2.Def_CVQC_CCZ_f83893c53d
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromeReference


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_SyndromeOutside := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}
private abbrev cvqcPrivate1_RetiredIndex := Fin 14 × Fin 6

/-- The original retained lower endpoint selected at a controlled cut. -/
def originalUseLowerPacket (a : cvqcPrivate1_RetiredIndex) : CCZTreePacket depth :=
  let t : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
  node.useBankPacket member a.1 (useBankLowerSlot (member node a.1) t.1 t.2)

private theorem cvqcPrivate1_originalUseLowerPacket_injective : Function.Injective (originalUseLowerPacket node member) := by
  intro a b h
  let t : Fin 3 × Fin 2 ≃ Fin 6 := finProdFinEquiv
  let f (a : cvqcPrivate1_RetiredIndex) : Fin 14 × UseBankPacket :=
    (a.1,useBankLowerSlot (member node a.1) (t.symm a.2).1 (t.symm a.2).2)
  have hp : f a = f b := node.useBankPacket_injective member (a₁ := f a) (a₂ := f b) h
  have hi := congrArg (Prod.fst : Fin 14 × UseBankPacket → Fin 14) hp
  have he := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg
    (Prod.snd : Fin 14 × UseBankPacket → UseBankPacket) hp)))
  have ht : t.symm a.2 = t.symm b.2 := by
    apply Prod.ext
    · exact congrArg (Prod.fst : Fin 3 × GadgetEndpoint 2 → Fin 3) he
    · exact congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.2.2.2) he
  exact Prod.ext hi (t.symm.injective ht)

private theorem cvqcPrivate1_originalUseLowerWire_outsideSyndrome (a : cvqcPrivate1_RetiredIndex) (p : Fin (3*7^v)) :
    P.place (originalUseLowerPacket node member a,p) ∉ Set.range (P.syndromePlace node member) := by
  rintro ⟨⟨r,j⟩,h⟩
  have he := congrArg Prod.fst (P.place.injective h)
  let t : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
  change Sum.inr (node,match syndromeSites.symm r with
    | .inl (i,k) => CCZNodeAuxPacket.useOutput (member node k) k i
    | .inr (.inl (i,c)) => CCZNodeAuxPacket.checkX i c
    | .inr (.inr (i,c)) => CCZNodeAuxPacket.checkZ i c) =
      Sum.inr (node,CCZNodeAuxPacket.gadget a.1 t.1 ((member node a.1 t.1,false,true,t.2),1)) at he
  have hh := congrArg Prod.snd (Sum.inr.inj he)
  rcases hSite : syndromeSites.symm r with ⟨i,k⟩ | (⟨i,c⟩ | ⟨i,c⟩) <;> simp only [hSite] at hh
  · fin_cases i
    · have ht := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))))
      exact Bool.false_ne_true (congrArg (fun x : Fin 14 × Fin 3 × GadgetEndpoint 2 => x.2.2.1.2.2.1) ht)
    · have ht := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hh))))
      exact Bool.false_ne_true (congrArg (fun x : Fin 14 × Fin 3 × GadgetEndpoint 2 => x.2.2.1.2.2.1) ht)
    · cases hh
  · cases hh
  · cases hh

/-- All 84 original lower endpoints occur outside the syndrome bank,
in the same order as the terminal native 140-cut carrier. -/
noncomputable def originalUseLowerPlace :
    Fin (14*6) × Fin (3*7^v) ↪ P.cvqcPrivate1_SyndromeOutside node member where
  toFun a := ⟨P.place (originalUseLowerPacket node member (finProdFinEquiv.symm a.1),a.2),
    P.cvqcPrivate1_originalUseLowerWire_outsideSyndrome node member (finProdFinEquiv.symm a.1) a.2⟩
  inj' := by
    intro a b h
    have he := P.place.injective (congrArg Subtype.val h)
    exact Prod.ext (finProdFinEquiv.symm.injective
      (cvqcPrivate1_originalUseLowerPacket_injective node member (congrArg (Prod.fst : CCZTreePacket depth × Fin (3*7^v) → _) he)))
      (congrArg (Prod.snd : CCZTreePacket depth × Fin (3*7^v) → _) he)

abbrev OriginalUseSyndromeExternal :=
  RelativePacketReference (P.originalUseLowerPlace node member)

/-- Factor the original syndrome's untouched physical reference into
the ordered native lower register and its still untouched complement. -/
noncomputable def originalUseSyndromeReferenceBasis :
    AmbientPacketReference (P.syndromePlace node member) ≃
      SyndromeRetiredBank v × P.OriginalUseSyndromeExternal node member :=
  (relativePacketBasis (P.originalUseLowerPlace node member)).trans
    ((Equiv.arrowCongr (finProdFinEquiv : cvqcPrivate1_RetiredIndex ≃ Fin (14*6)).symm (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem originalUseSyndromeReferenceBasis_lower (x : Qubits ambient) (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    (P.originalUseSyndromeReferenceBasis node member
      (ambientPacketBasis (P.syndromePlace node member) x).2).1 (i,finProdFinEquiv (g,r)) =
      useBankLowerReport (member node i) (ambientPacketBasis (P.useBankPlace node member i) x).1 g r := by
  funext p
  let a : cvqcPrivate1_RetiredIndex := (i,finProdFinEquiv (g,r))
  let place := P.originalUseLowerPlace node member
  let wire := place (finProdFinEquiv a,finProdFinEquiv p)
  change (relativePacketBasis place (ambientPacketBasis (P.syndromePlace node member) x).2).1
    (finProdFinEquiv a) p = _
  rw [relativePacketBasis_placed,ambientPacketBasis_unused]
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,P.useBankPlace_packet]
  change packetBit (x wire.val) = _
  apply congrArg (packetBit ∘ x)
  change P.place (originalUseLowerPacket node member (finProdFinEquiv.symm (finProdFinEquiv a)),finProdFinEquiv p) = _
  rw [Equiv.symm_apply_apply]
  unfold originalUseLowerPacket
  dsimp only [a]
  rw [Equiv.symm_apply_apply]

/-- The live and retired original output packets from the injection layer
are the precise inputs of the actual physical syndrome command. -/
noncomputable def originalUseSyndromeBoundary (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeExternal node member) ≃
      RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member) :=
  (nativeUseLayerSyndromeBankEquiv v split tr).trans
    ((Equiv.refl _).prodCongr (P.originalUseSyndromeReferenceBasis node member).symm)

theorem originalUseSyndromeBoundary_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeExternal node member)) :
    (P.originalUseSyndromeBoundary node member split tr x).1 = nativeUseLayerSyndromeData v split tr x := rfl

theorem originalUseSyndromeBoundary_lower (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (x : NativeUseLayerRegister v split tr (14*10) (P.OriginalUseSyndromeExternal node member))
    (i : Fin 14) (g : Fin 3) (r : Fin 2) :
    (P.originalUseSyndromeReferenceBasis node member
      (P.originalUseSyndromeBoundary node member split tr x).2).1 (i,finProdFinEquiv (g,r)) =
      (nativeUseLayerTerminalEquiv v split tr _ x).1.2 i (finProdFinEquiv (g,r)) := by
  unfold originalUseSyndromeBoundary
  let B := P.originalUseSyndromeReferenceBasis node member
  let y := nativeUseLayerSyndromeBankEquiv v split tr x
  change (B (B.symm y.2)).1 (i,finProdFinEquiv (g,r)) = _
  rw [Equiv.apply_symm_apply]
  exact nativeUseLayerSyndromeBankEquiv_retired v split tr x i _

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderOperator


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

private def cvqcPrivate2_cnotPacketPull {v n : ℕ} (address : Fin 2 ↪ Fin n) (a : RegisterBasis v n) : RegisterBasis v n :=
  Function.update a (address 1) (a (address 1)+a (address 0))

private def cvqcPrivate2_cnotPacketPullEquiv {v n : ℕ} (address : Fin 2 ↪ Fin n) : Equiv.Perm (RegisterBasis v n) :=
  Function.Involutive.toPerm (cvqcPrivate2_cnotPacketPull address) (by
    intro a
    have hNe : address 0 ≠ address 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (address.injective h)
    funext j
    unfold cvqcPrivate2_cnotPacketPull
    by_cases h : j = address 1
    · subst j
      simp only [Function.update_self,Function.update_of_ne hNe,add_assoc]
      have hZero : a (address 0)+a (address 0) = 0 :=
        funext fun i => (by decide : ∀ t : ZMod 2, t+t = 0) (a (address 0) i)
      rw [hZero,add_zero]
    · simp only [Function.update_of_ne h])

private def cvqcPrivate2_cnotPacketWordPullEquiv {v n : ℕ} : List (Fin 2 ↪ Fin n) → Equiv.Perm (RegisterBasis v n)
  | [] => Equiv.refl _
  | g::gs => (cvqcPrivate2_cnotPacketWordPullEquiv gs).trans (cvqcPrivate2_cnotPacketPullEquiv g)

private theorem cvqcPrivate2_cnotPacketWordPullEquiv_apply {v n : ℕ} {Ref : Type*} (gs : List (Fin 2 ↪ Fin n))
    (φ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    runAddressedCnotCipher id gs φ a r = φ (cvqcPrivate2_cnotPacketWordPullEquiv gs a) r := by
  induction gs generalizing φ a with
  | nil => rfl
  | cons g gs ih =>
    change runAddressedCnotCipher id gs (physicalCNOTAt g φ) a r = _
    rw [ih]
    rfl

/-- The bare 42-packet basis permutation of the original inverse CNOT
decoder, independent of any packet in its carried reference. -/
def originalDecoderDataPullback (v : ℕ) : Equiv.Perm (RegisterBasis v 42) :=
  cvqcPrivate2_cnotPacketWordPullEquiv (threeBlockCNOTWord outerDecoderGates)

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_Before := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate2_After := OriginalDecoderBasis v (P.OriginalDecoderSyndromeReference node member) 0

private noncomputable def cvqcPrivate2_originalDecoderSyndromePull : P.cvqcPrivate2_After node member ≃ P.cvqcPrivate2_Before node member :=
  (P.originalDecoderSyndromeBasis node member).symm.trans
    ((cvqcPrivate2_cnotPacketWordPullEquiv (threeBlockCNOTWord outerDecoderGates)).prodCongr (Equiv.refl _))

/-- The literal inverse CNOT decoder on the syndrome's carried input,
reindexed into the original eleven-Bell measured packet chart. -/
noncomputable def originalDecoderSyndromePrepare : Matrix (P.cvqcPrivate2_After node member) (P.cvqcPrivate2_Before node member) ℂ :=
  (1 : Matrix (P.cvqcPrivate2_Before node member) (P.cvqcPrivate2_Before node member) ℂ).submatrix (P.cvqcPrivate2_originalDecoderSyndromePull node member) id

/-- The original inverse CNOT matrix permutes the exact input basis.
Its pullback changes the data word and preserves every other original
wire in the syndrome decoder chart. -/
noncomputable def originalDecoderSyndromeInputPull : P.cvqcPrivate2_After node member ≃ P.cvqcPrivate2_Before node member :=
  P.cvqcPrivate2_originalDecoderSyndromePull node member

theorem originalDecoderSyndromePrepare_eq_submatrix :
    P.originalDecoderSyndromePrepare node member =
      (1 : Matrix (P.cvqcPrivate2_Before node member) (P.cvqcPrivate2_Before node member) ℂ).submatrix
        (P.originalDecoderSyndromeInputPull node member) id := rfl

theorem originalDecoderSyndromeInputPull_reference (x : P.cvqcPrivate2_After node member) :
    (P.originalDecoderSyndromeInputPull node member x).2 =
      ((P.originalDecoderSyndromeBasis node member).symm x).2 := rfl

theorem originalDecoderSyndromeInputPull_symm (a : P.cvqcPrivate2_Before node member) :
    (P.originalDecoderSyndromeInputPull node member).symm a =
      P.originalDecoderSyndromeBasis node member ((originalDecoderDataPullback v).symm a.1,a.2) := rfl

theorem originalDecoderSyndromePrepare_isometry :
    (P.originalDecoderSyndromePrepare node member)ᴴ * P.originalDecoderSyndromePrepare node member = 1 := by
  let O : Matrix (P.cvqcPrivate2_Before node member) (P.cvqcPrivate2_Before node member) ℂ := 1
  let E := P.cvqcPrivate2_originalDecoderSyndromePull node member
  change (O.submatrix E (Equiv.refl _))ᴴ * O.submatrix E (Equiv.refl _) = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  simp only [O,Matrix.conjTranspose_one,Matrix.one_mul]
  rfl

theorem originalDecoderSyndromePrepare_apply
    (φ : RegisterBasis v 42 → AmbientPacketReference (P.syndromePlace node member) → ℂ)
    (x : P.cvqcPrivate2_After node member) :
    (P.originalDecoderSyndromePrepare node member *ᵥ (fun a => φ a.1 a.2)) x =
      let a := (P.originalDecoderSyndromeBasis node member).symm x
      runThreeBlockCnot outerDecoderGates φ a.1 a.2 := by
  let A := P.cvqcPrivate2_Before node member
  let E := P.cvqcPrivate2_originalDecoderSyndromePull node member
  let ξ : A → ℂ := fun r => φ r.1 r.2
  change (((1 : Matrix A A ℂ) *ᵥ ξ) (E x)) = _
  rw [Matrix.one_mulVec,runThreeBlockCnot_eq_word,cvqcPrivate2_cnotPacketWordPullEquiv_apply]
  rfl

/-- Preserve the prover's exact complete reply at the public inverse
CNOT round while moving the literal decoder into the intact clear
syndrome residual chart. -/
theorem originalDecoderSyndromeResponse_factor {n : ℕ} (step : RoundStep n)
    (msg : QAlgorithms.Complexity.Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.cvqcPrivate2_Before node member) ℂ) (ξ : P.cvqcPrivate2_Before node member → ℂ) :
    let W := P.originalDecoderSyndromePrepare node member
    let K := answerOperator step msg raw
    K *ᵥ (G *ᵥ ξ) = (K * G * Wᴴ) *ᵥ (W *ᵥ ξ) := by
  intro W K
  have hW : Wᴴ*W = 1 := P.originalDecoderSyndromePrepare_isometry node member
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,show K*G*Wᴴ*W = K*G by rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalUseSyndromePads


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_LivePads (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev cvqcPrivate3_LowerPads (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

private abbrev cvqcPrivate3_External := P.OriginalUseSyndromeExternal node member
private abbrev cvqcPrivate3_Ref := AmbientPacketReference (P.syndromePlace node member)

/-- Exactly the selected native lower pads act on the syndrome reference.
All other original physical wires in that reference remain carried. -/
noncomputable def originalUseSyndromeReferencePad (π : Equiv.Perm (Positions v)) (d : cvqcPrivate3_LowerPads v) :
    Matrix (P.cvqcPrivate3_Ref node member) (P.cvqcPrivate3_Ref node member) ℂ :=
  let E := P.originalUseSyndromeReferenceBasis node member
  (packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ
    (1 : Matrix (P.cvqcPrivate3_External node member) (P.cvqcPrivate3_External node member) ℂ)).submatrix E E

/-- Transfer the exact original terminal pad through the 140-use-to-syndrome
boundary, retaining the independently sampled live and lower pad tables. -/
theorem originalUseSyndromeBoundary_pad (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (l : cvqcPrivate3_LivePads v) (d : cvqcPrivate3_LowerPads v) :
    let E := P.originalUseSyndromeBoundary node member split tr
    (nativeUseLayerTerminalPadMatrix v split tr π l d).submatrix E.symm E.symm =
      packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l) ⊗ₖ P.originalUseSyndromeReferencePad node member π d := by
  intro E
  let S := P.originalUseSyndromeReferenceBasis node member
  let B := nativeUseLayerSyndromeBankEquiv (Ref := P.cvqcPrivate3_External node member) v split tr
  let T := nativeUseLayerTerminalPadMatrix (Ref := P.cvqcPrivate3_External node member) v split tr π l d
  let A := packetBankPadMatrix π (nativeUseLayerSyndromeKeys v l)
  let R := packetBankPadMatrix π (nativeUseRetiredPacketPad v d) ⊗ₖ
    (1 : Matrix (P.cvqcPrivate3_External node member) (P.cvqcPrivate3_External node member) ℂ)
  have h₁ : T.submatrix B.symm B.symm = A ⊗ₖ R :=
    nativeUseLayerTerminalPadMatrix_syndromeBank v split tr π l d
  let C := (Equiv.refl (RegisterBasis v 42)).prodCongr S
  have h₂ : (B.symm : _ → _) ∘ (C : _ → _) = E.symm := rfl
  change T.submatrix E.symm E.symm = A ⊗ₖ R.submatrix S S
  rw [← h₂,← Matrix.submatrix_submatrix,h₁]
  rfl

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end


