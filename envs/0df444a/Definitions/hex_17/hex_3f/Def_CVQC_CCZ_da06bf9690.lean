-- Prove2me | Definitions.hex_17.hex_3f.Def_CVQC_CCZ_da06bf9690
-- name    : CVQC_CCZ_da06bf9690
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:25:41.54807+00:00
-- url     : https://prove2.me/theorems/173f6523-a825-5897-a63b-2b9753859f4a
-- title:
--   CCZ Native Original Decoder Placed Input
-- statement:
--   - **CCZ Native Original Decoder Placed Input.** The actual 177 original decoder CNOTs on exactly the still active data coordinates. Reindex the outside wires into original old data, original fresh receivers and untouched external reference.
--   - **CCZ Native Original Syndrome Decoder Input.** Logical input of the original clean syndrome-live bank after the fourteen transversal CCZ gates, including an arbitrary joint reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput.lean), [Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput.lean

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
import Definitions.hex_03.hex_8d.Def_CVQC_CCZ_c167060043
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_77.hex_10.Def_CVQC_CCZ_b3ea4eeb8b
import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPlacedInput


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode NativeFixedTranscript CCZInjection
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate1_Output := OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0

noncomputable instance originalDecoderRetainedBasis_fintype : Fintype (P.OriginalDecoderRetainedBasis node member) :=
  Fintype.ofEquiv (P.OriginalDecoderSyndromeReference node member) (P.originalDecoderRetainedBasis node member)

private noncomputable def cvqcPrivate1_decoderFullReferenceChange :
    OriginalDecoderBasis v (P.OriginalDecoderSyndromeReference node member) 0 ≃ P.cvqcPrivate1_Output node member :=
  (Equiv.refl _).prodCongr (P.originalDecoderRetainedBasis node member)

/-- The actual 177 original decoder CNOTs on exactly the still active
data coordinates. Reindex the outside wires into original old data,
original fresh receivers and untouched external reference. -/
noncomputable def originalDecoderFullSyndromePrepare : Matrix (P.cvqcPrivate1_Output node member) (P.cvqcPrivate1_Input node member) ℂ :=
  (P.originalDecoderSyndromePrepare node member).submatrix (P.cvqcPrivate1_decoderFullReferenceChange node member).symm id

/-- The complete original decoder's basis pullback through its fixed
inverse CNOT command, on the chart separating both fresh H endpoints. -/
noncomputable def originalDecoderFullInputPull : P.cvqcPrivate1_Output node member ≃ P.cvqcPrivate1_Input node member :=
  (P.cvqcPrivate1_decoderFullReferenceChange node member).symm.trans (P.originalDecoderSyndromeInputPull node member)

theorem originalDecoderFullSyndromePrepare_eq_submatrix :
    P.originalDecoderFullSyndromePrepare node member =
      (1 : Matrix (P.cvqcPrivate1_Input node member) (P.cvqcPrivate1_Input node member) ℂ).submatrix
        (P.originalDecoderFullInputPull node member) id := by
  unfold originalDecoderFullSyndromePrepare originalDecoderFullInputPull
  rw [P.originalDecoderSyndromePrepare_eq_submatrix,Matrix.submatrix_submatrix]
  rfl

theorem originalDecoderFullInputPull_reference (x : P.cvqcPrivate1_Output node member) :
    (P.originalDecoderFullInputPull node member x).2 =
      ((P.originalDecoderFullInputBasis node member).symm x).2 :=
  P.originalDecoderSyndromeInputPull_reference node member ((P.cvqcPrivate1_decoderFullReferenceChange node member).symm x)

theorem originalDecoderFullInputPull_symm (a : P.cvqcPrivate1_Input node member) :
    (P.originalDecoderFullInputPull node member).symm a =
      P.originalDecoderFullInputBasis node member ((originalDecoderDataPullback v).symm a.1,a.2) := by
  unfold originalDecoderFullInputPull originalDecoderFullInputBasis
  rw [Equiv.symm_trans_apply,Equiv.symm_symm,originalDecoderSyndromeInputPull_symm]
  rfl

/-- Pull back any joint reference exactly through the original inverse
CNOT on the concrete decoder chart. -/
private theorem cvqcPrivate1_basisPermutation_reference {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (E : B ≃ A) (Ω : Matrix B B ℂ) :
    let W := (1 : Matrix A A ℂ).submatrix E id
    Wᴴ * Ω * W = Ω.submatrix E.symm E.symm := by
  intro W
  unfold W
  rw [Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one]
  change (1 : Matrix A A ℂ).submatrix (Equiv.refl _) E * Ω *
    (1 : Matrix A A ℂ).submatrix E (Equiv.refl _) = _
  let X := Ω.submatrix E.symm E.symm
  have hX : Ω = X.submatrix E E := by
    ext a b
    simp only [X,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  calc
    _ = (1 : Matrix A A ℂ).submatrix (Equiv.refl _) E * X.submatrix E E *
        (1 : Matrix A A ℂ).submatrix E (Equiv.refl _) :=
      congrArg (fun Y => (1 : Matrix A A ℂ).submatrix (Equiv.refl _) E * Y *
        (1 : Matrix A A ℂ).submatrix E (Equiv.refl _)) hX
    _ = _ := by
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.one_mul,Matrix.mul_one]
      rfl

theorem originalDecoderFullSyndromePrepare_reference (Ω : Matrix (P.cvqcPrivate1_Output node member) (P.cvqcPrivate1_Output node member) ℂ) :
    let E := P.originalDecoderFullInputPull node member
    let W := P.originalDecoderFullSyndromePrepare node member
    Wᴴ * Ω * W = Ω.submatrix E.symm E.symm := by
  intro E W
  have hW : W = (1 : Matrix (P.cvqcPrivate1_Input node member) (P.cvqcPrivate1_Input node member) ℂ).submatrix E id :=
    P.originalDecoderFullSyndromePrepare_eq_submatrix node member
  have h := cvqcPrivate1_basisPermutation_reference E Ω
  exact (congrArg (fun Z => Zᴴ * Ω * Z) hW).trans h

theorem originalDecoderFullSyndromePrepare_isometry :
    (P.originalDecoderFullSyndromePrepare node member)ᴴ * P.originalDecoderFullSyndromePrepare node member = 1 := by
  let W := P.originalDecoderSyndromePrepare node member
  let E := P.cvqcPrivate1_decoderFullReferenceChange node member
  change (W.submatrix E.symm (Equiv.refl _))ᴴ * W.submatrix E.symm (Equiv.refl _) = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  exact P.originalDecoderSyndromePrepare_isometry node member

theorem originalDecoderFullSyndromePrepare_apply
    (φ : RegisterBasis v 42 → AmbientPacketReference (P.syndromePlace node member) → ℂ)
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) :
    (P.originalDecoderFullSyndromePrepare node member *ᵥ (fun x => φ x.1 x.2))
        (P.originalDecoderFullInputBasis node member (a,r)) =
      runThreeBlockCnot outerDecoderGates φ a r := by
  let W := P.originalDecoderSyndromePrepare node member
  let e := P.originalDecoderSyndromeBasis node member
  let E := P.cvqcPrivate1_decoderFullReferenceChange node member
  let ξ (x : P.cvqcPrivate1_Input node member) := φ x.1 x.2
  change ((W.submatrix E.symm (Equiv.refl _)) *ᵥ (ξ ∘ Equiv.refl _)) (E (e (a,r))) =
    runThreeBlockCnot outerDecoderGates φ a r
  rw [Matrix.submatrix_mulVec_equiv]
  change (W *ᵥ ξ) (E.symm (E (e (a,r)))) = _
  rw [Equiv.symm_apply_apply]
  have h := P.originalDecoderSyndromePrepare_apply node member φ (e (a,r))
  dsimp only at h
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- Rejoin the exact data and both actual original fresh endpoints
from the decoder's packed input chart. -/
theorem originalDecoderFullInputBasis_packed
    (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → P.OriginalDecoderExternalReference node member → ℂ)
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) :
    let x := P.originalDecoderFullInputBasis node member (a,r)
    let first (j : Fin 11) (u : Positions v) :=
      packetBit (r (P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv u)))
    let second (j : Fin 11) (u : Positions v) :=
      packetBit (r (P.originalDecoderSecondFreshPlace node member (j,finProdFinEquiv u)).val)
    originalDecoderPackedInput φ x = φ a (fun j => (first j,second j)) x.2.2.2 := by
  intro x first second
  have hPair (j : Fin 11) (u : Positions v) :
      (x.1 ⟨j,Nat.zero_le _⟩).1 = a (decoderHData j) ∧ (x.1 ⟨j,Nat.zero_le _⟩).2 u = first j u :=
    P.originalDecoderSyndromeBasis_selectedPair node member a r j u
  have hOutside : x.2.1 = fun i => a i.val := rfl
  have hFirst (j : Fin 11) : (x.1 ⟨j,Nat.zero_le _⟩).2 = first j := funext fun u => (hPair j u).2
  have hSecond (j : Fin 11) : x.2.2.1 j = second j := by
    funext u
    exact P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (a,r)).2 j u
  have hData : (fun j : Fin 11 => (x.1 ⟨j,Nat.zero_le _⟩).1) = a ∘ originalDecoderDataSlots :=
    funext fun j => (hPair j ⟨0,0⟩).1
  have hJoin := (selectedRegister originalDecoderDataSlots (Report v)).symm_apply_apply a
  change (selectedRegister originalDecoderDataSlots (Report v)).symm (a ∘ originalDecoderDataSlots,fun i => a i.val) = a at hJoin
  have hPack : (fun j : Fin 11 => ((x.1 ⟨j,Nat.zero_le _⟩).2,x.2.2.1 j)) = fun j => (first j,second j) :=
    funext fun j => Prod.ext (hFirst j) (hSecond j)
  unfold originalDecoderPackedInput
  dsimp only
  rw [hPack,hData,hOutside]
  exact congrArg (fun data => φ data (fun j => (first j,second j)) x.2.2.2) hJoin

/-- The arbitrary prover receives the exact original inverse decoder
command on its complete reply space. The original physical CNOT can
be acted out in the explicit clear chart without changing that reply. -/
theorem originalDecoderFullSyndromeResponse_factor {n : ℕ} (step : RoundStep n)
    (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.cvqcPrivate1_Input node member) ℂ) (ξ : P.cvqcPrivate1_Input node member → ℂ) :
    let W := P.originalDecoderFullSyndromePrepare node member
    let K := answerOperator step msg raw
    K *ᵥ (G *ᵥ ξ) = (K * G * Wᴴ) *ᵥ (W *ᵥ ξ) := by
  intro W K
  have hW : Wᴴ*W = 1 := P.originalDecoderFullSyndromePrepare_isometry node member
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    show K*G*Wᴴ*W = K*G by rw [Matrix.mul_assoc (K*G),hW,Matrix.mul_one]]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderInput


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection PauliBinary
open scoped Classical Matrix

/-- Logical input of the original clean syndrome-live bank after the
fourteen transversal CCZ gates, including an arbitrary joint reference. -/
noncomputable def originalDecoderSyndromeLogicalPhase {Ref : Type*} (η : Ref → ℂ)
    (a : Blocks Logical) (r : Ref) : ℂ :=
  sign (parity a.1 a.2.1 a.2.2) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η r

/-- Acting the literal inverse CNOTs on the phased original syndrome
data gives exactly the authenticated input of the eleven decoder H
commands, for the original propagated key book and arbitrary reference. -/
theorem originalDecoderCnotAfterSyndrome_clean {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (η : Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (applyRegisterPads π k
      (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η))) =
      encodeRegister v 42 π (runThreeBlockCnotKeys outerDecoderGates k) (decodedPhaseInput η) := by
  let ψ (a : Qubits 42) (r : Ref) :=
    let b := transversalBasis a
    encodeThree (originalDecoderSyndromeLogicalPhase η) b r
  have hPad : applyRegisterPads π k (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)) =
      encodeRegister v 42 π k ψ := by
    funext a r
    exact applyRegisterPads_encodeRegister π k ψ a r
  rw [hPad]
  have hψ : ψ = fun a r =>
      let b := transversalBasis a
      sign (parity b.1 b.2.1 b.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) b r := by
    funext a r
    let b := transversalBasis a
    have h := transversal_ccz_encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) b r
    have ho : originalDecoderSyndromeLogicalPhase η =
        fun l t => sign (parity l.1 l.2.1 l.2.2) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) := by
      funext l t
      exact mul_assoc _ _ _
    change encodeThree (originalDecoderSyndromeLogicalPhase η) b r = _
    rw [ho]
    exact h.symm
  rw [hψ]
  exact decodeThreeBlockPhaseCipher_decodedPhaseInput π k η

private theorem cvqcPrivate2_decoderInverseCnot_scale {v : ℕ} {Ref : Type*} (s : ℂ)
    (φ : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (s • φ) = s • runThreeBlockCnot outerDecoderGates φ := by
  rw [runThreeBlockCnot_eq_word,runThreeBlockCnot_eq_word]
  induction threeBlockCNOTWord outerDecoderGates generalizing φ with
  | nil => rfl
  | cons j L ih =>
    change runAddressedCnotCipher id L (s • physicalCNOTAt j φ) =
      s • runAddressedCnotCipher id L (physicalCNOTAt j φ)
    exact ih _

/-- The accepted one-bad reconstruction passes through the literal
original inverse CNOTs as a fixed physical data Pauli. The original
data keys only contribute their exact cancelling scalar phase. -/
theorem originalDecoderCnotAfterSyndrome_reconstructed {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (bad : Fin 14)
    (q : SyndromeRegisters (Pad (Positions v))) (η : Ref → ℂ) :
    let R := reconstructedTriple bad (unpermuteSyndromeFlips π q)
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
    let phase := decoderPadCommutationPhase bad q k
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad q)
    runThreeBlockCnot outerDecoderGates (applyRegisterPads π k (syndromeLivePauli bad R D)) =
      phase • applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k' (decodedPhaseInput η)) := by
  intro R D phase k' Q
  rw [syndromeLivePauli_reconstructed_outsidePads,cvqcPrivate2_decoderInverseCnot_scale,
    runThreeBlockCnot_decoder_physicalPauli,originalDecoderCnotAfterSyndrome_clean π k η]

end QSampVerif.TriorthogonalCCZ

end


