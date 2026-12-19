-- Prove2me | Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494
-- name    : CVQC_CCZ_d7e8704494
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:46:29.872722+00:00
-- url     : https://prove2.me/theorems/10d13ef2-5aa5-53dd-b588-ba2ce88ff47b
-- title:
--   CCZ Native Original Decoder Arbitrary Density
-- statement:
--   - **CCZ Native Original Decoder Arbitrary Density.** The packed physical decoder amplitude after the inverse CNOTs, with the actual fresh Hadamard reports still carried.
--   - **CCZ Native Original Decoder External Transport.** The original inverse CNOT carries an arbitrary operator on the untouched external wire chart identically through its physical input.
--   - **CCZ Native Original Placed Magic Input.** The actual original post-encoder input amplitude, under the original child ledger keys and completed outer-code pad keys. All unopened native resource products occupy their original loaded coordinates.
--   - **CCZ Native Original Syndrome Decoder Density.** An arbitrary original reply applies its rectangular operator on both sides of the carried amplitude density.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryDensity.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderExternalTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderExternalTransport.lean), [Lem_QSampVerif_CCZNativeOriginalPlacedMagicInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPlacedMagicInput.lean), [Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity.lean), [Lem_QSampVerif_CCZNativeOriginalSyndromeLowerTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeLowerTransport.lean), [Lem_QSampVerif_CCZNativeOriginalArbitrarySyndromeDecoder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitrarySyndromeDecoder.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryDensity.lean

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

import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_c2.hex_16.Def_CVQC_CCZ_c44bf5d2fa
import Definitions.hex_62.hex_fc.Def_CVQC_CCZ_dc498d2dcb
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_62.hex_04.Def_CVQC_CCZ_9849c0d5ab
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryDensity


set_option autoImplicit false
set_option maxHeartbeats 325000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderPadMatrix
  originalDecoderPackedInput originalDecoderLiteralReadPath originalDecoderFullSyndromePrepare
  originalDecoderArbitrarySyndromeInput originalDecoderRetainedPad runThreeBlockCnot
  runThreeBlockCnotKeys outerDecoderGates

/-- The packed physical decoder amplitude after the inverse CNOTs,
with the actual fresh Hadamard reports still carried. -/
private noncomputable def cvqcPrivate1_arbitraryCipherPacked {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → R → ℂ) : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0 → ℂ :=
  originalDecoderPackedInput fun a b r =>
    applyRegisterPads π k (runThreeBlockCnot outerDecoderGates ψ) a r *
      ∏ j : Fin 11, encryptedHadamardResource v π (p j).1 (p j).2 (b j).1 (b j).2

private theorem cvqcPrivate1_originalDecoderPackedInput_originalSupplies {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (D : RegisterBasis v 42 → R → ℂ) :
    let meas j := (k (decoderHData j),(p j).1)
    let rem : OriginalDecoderOutsidePads v := (fun i => k i.val,fun j => (p j).2)
    let T := originalDecoderRetainedPad π rem (1 : Matrix R R ℂ)
    let θ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      D a r * ∏ j : Fin 11, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads π k D a r *
        ∏ j : Fin 11, encryptedHadamardResource v π (p j).1 (p j).2 (b j).1 (b j).2
    originalDecoderPackedInput actual = originalDecoderPadMatrix π meas T 0 *ᵥ originalDecoderPackedInput θ := by
  intro meas rem T θ actual
  have h := originalDecoderPackedInput_applyPads π k p (1 : Matrix R R ℂ) θ
  dsimp only at h
  have hEncrypted :
      (fun a (b : Fin 11 → BellRecord v) (r : R) =>
        applyRegisterPads π k (fun d => encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2)
          (fun l => (1 : Matrix R R ℂ) *ᵥ θ d l) b) a r) = actual := by
    funext a b r
    simp only [Matrix.one_mulVec,θ,actual]
    rw [registerPads_explicit,originalDecoderEncryptHadamardPairs π p,← mul_assoc,← registerPads_explicit]
  rw [hEncrypted] at h
  dsimp only [meas,T,rem]
  exact h

private theorem cvqcPrivate1_originalDecoderPackedInput_arbitrary_pads {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → R → ℂ) :
    let meas j := (k (decoderHData j),(p j).1)
    let rem : OriginalDecoderOutsidePads v := (fun i => k i.val,fun j => (p j).2)
    let T := originalDecoderRetainedPad π rem (1 : Matrix R R ℂ)
    cvqcPrivate1_arbitraryCipherPacked π k p ψ = originalDecoderPadMatrix π meas T 0 *ᵥ originalDecoderClearPacked ψ := by
  unfold cvqcPrivate1_arbitraryCipherPacked originalDecoderClearPacked
  exact cvqcPrivate1_originalDecoderPackedInput_originalSupplies π k p (runThreeBlockCnot outerDecoderGates ψ)

attribute [local irreducible] originalDecoderClearPacked cvqcPrivate1_arbitraryCipherPacked

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Input := RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member)

/-- The arbitrary packed amplitude in the ordered eleven-pair chart
used by the original decoder measurements. -/
noncomputable def originalDecoderClearRows (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (b : Fin 11 → BellRecord v) (r : P.OriginalDecoderRetainedBasis node member) : ℂ :=
  originalDecoderClearPacked ψ (b ∘ Subtype.val,r)

attribute [local irreducible] originalDecoderClearRows

/-- For arbitrary coherent data, the original physical inverse-CNOT
chart carries the exact input pad frames and actual fresh H endpoints
to the standard chronological eleven-read decoder chart. -/
theorem originalDecoderFullSyndromePrepare_arbitraryInput
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (I : Fintype (OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0)) :
    let k' := runThreeBlockCnotKeys outerDecoderGates k
    let meas (j : Fin 11) := (k' (decoderHData j),(fresh j).1)
    let rest : OriginalDecoderOutsidePads v := (fun i => k' i.val,fun j => (fresh j).2)
    let T := originalDecoderRetainedPad π rest (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
    let B := OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0
    P.originalDecoderFullSyndromePrepare node member *ᵥ
        P.originalDecoderArbitrarySyndromeInput node member π k fresh ψ =
      @Matrix.mulVec B B ℂ _ I (originalDecoderPadMatrix π meas T 0) (originalDecoderClearPacked ψ) := by
  intro k' meas rest T B
  have hPhys : P.originalDecoderFullSyndromePrepare node member *ᵥ
      P.originalDecoderArbitrarySyndromeInput node member π k fresh ψ = cvqcPrivate1_arbitraryCipherPacked π k' fresh ψ := by
    unfold cvqcPrivate1_arbitraryCipherPacked
    exact P.originalDecoderFullSyndromePrepare_arbitraryPacked node member π k fresh ψ
  rw [hPhys]
  let J : Fintype B := decoderDefaultFintype (v := v) (R := P.OriginalDecoderExternalReference node member)
  let G : Matrix B B ℂ := originalDecoderPadMatrix π meas T 0
  let ξ : B → ℂ := originalDecoderClearPacked ψ
  change cvqcPrivate1_arbitraryCipherPacked π k' fresh ψ = @Matrix.mulVec B B ℂ _ I G ξ
  have h : cvqcPrivate1_arbitraryCipherPacked π k' fresh ψ = @Matrix.mulVec B B ℂ _ J G ξ := by
    have h := cvqcPrivate1_originalDecoderPackedInput_arbitrary_pads (R := P.OriginalDecoderExternalReference node member) π k' fresh ψ
    dsimp only at h
    dsimp only [B,J,decoderDefaultFintype,G,ξ,meas,T,rest]
    exact h
  let goal (F₀ : Fintype B) := cvqcPrivate1_arbitraryCipherPacked π k' fresh ψ = @Matrix.mulVec B B ℂ _ F₀ G ξ
  have hInstances : J = I := Subsingleton.elim J I
  change goal I
  exact Eq.mp (congrArg goal hInstances) h

/-- The complete original decoder consumes its own independent key fiber
on arbitrary retained data. Its actual complete ciphertext replies are
the same common outer operators as in the zero- or one-bad case. -/
theorem originalDecoderFullSyndromeArbitraryDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (G : Matrix (Qubits n) (P.cvqcPrivate1_Input node member) ℂ) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (q : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm q,o)
    let W := P.originalDecoderFullSyndromePrepare node member
    let J := answerOperator step msg raw
    let G' := J*G*Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
    let φ := P.originalDecoderClearRows node member ψ
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ q : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (J *ᵥ (G *ᵥ P.originalDecoderArbitrarySyndromeInput node member π (key q).1 (key q).2 ψ)))) =
      ∑ q : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape q) φ
          (originalDecoderDirectOuter cap F π decoded q G' * T) := by
  intro m path key W J G' T φ
  let E := originalDecoderPadTape v
  let pad (q : OriginalDecoderPauliTape v) := originalDecoderPadMatrix π (E.symm q) T 0
  let χ (x : OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0) :=
    φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hχ : originalDecoderClearPacked ψ = χ := by
    funext x
    unfold χ φ originalDecoderClearRows
    congr 1
  have hBranch (q : OriginalDecoderPauliTape v) :
      J *ᵥ (G *ᵥ P.originalDecoderArbitrarySyndromeInput node member π (key q).1 (key q).2 ψ) =
      G' *ᵥ (pad q *ᵥ χ) := by
    let ξ := P.originalDecoderArbitrarySyndromeInput node member π (key q).1 (key q).2 ψ
    have hPrep := P.originalDecoderFullSyndromePrepare_arbitraryInput node member π (key q).1 (key q).2 ψ inferInstance
    dsimp only at hPrep
    have hkey : originalDecoderSplitInputPads v ((key q).1,(key q).2) = (E.symm q,o) :=
      (originalDecoderSplitInputPads v).apply_symm_apply (E.symm q,o)
    have hSplit := originalDecoderSplitInputPads_apply (key q).1 (key q).2
    dsimp only at hSplit
    rw [hkey] at hSplit
    let k' := runThreeBlockCnotKeys outerDecoderGates (key q).1
    have hSpent : (fun g => (k' (decoderHData g),((key q).2 g).1)) = E.symm q :=
      (congrArg Prod.fst hSplit).symm
    have hKept : ((fun i => k' i.val),fun g => ((key q).2 g).2) = o :=
      (congrArg Prod.snd hSplit).symm
    rw [hSpent,hKept,hχ] at hPrep
    have h := P.originalDecoderFullSyndromeResponse_factor node member step msg raw G ξ
    change J *ᵥ (G *ᵥ ξ) = G' *ᵥ (W *ᵥ ξ) at h
    exact h.trans (congrArg (fun u => G' *ᵥ u) hPrep)
  simp only [hBranch]
  have h := originalDecoderLiteralLayer_completeDensity (Ref := P.OriginalDecoderRetainedBasis node member) π cap F decoded T G' φ
  dsimp only at h
  exact h

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderExternalTransport


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6900
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate2_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate2_In := RegisterBasis v 42 × P.cvqcPrivate2_Ref node member
private abbrev cvqcPrivate2_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate2_Out := OriginalDecoderBasis v (P.cvqcPrivate2_Ret node member) 0
private abbrev cvqcPrivate2_Bank (v : ℕ) := OriginalDecoderRemaining 0 → BellRecord v
private abbrev cvqcPrivate2_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

private theorem cvqcPrivate2_threeIndicator_eq_two (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable e] (h : (a ∧ b ∧ c) ↔ (d ∧ e)) (z : ℂ) :
    (if a then 1 else 0) * ((if b then 1 else 0) * ((if c then 1 else 0) * z)) =
      (if d then 1 else 0) * ((if e then 1 else 0) * z) := by
  by_cases h0 : a ∧ b ∧ c
  · obtain ⟨hd,he⟩ := h.mp h0
    simp only [h0.1,h0.2.1,h0.2.2,hd,he,if_true,one_mul]
  · have h1 := fun k : d ∧ e => h0 (h.mpr k)
    have hleft : (if a then 1 else 0) * ((if b then 1 else 0) * ((if c then 1 else 0) * z)) = 0 := by
      by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all
    have hright : (if d then 1 else 0) * ((if e then 1 else 0) * z) = 0 := by
      by_cases hd : d <;> by_cases he : e <;> simp_all
    exact hleft.trans hright.symm

private theorem cvqcPrivate2_originalDecoderFullInputBasis_mask_eq (a b : P.cvqcPrivate2_In node member) :
    let E := P.originalDecoderFullInputBasis node member
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let x := E a
    let y := E b
    (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1) ↔
      a.1 = b.1 ∧ (J a.2).1 = (J b.2).1 := by
  intro E J x y
  let D := selectedRegister originalDecoderDataSlots (Report v)
  have hx (j : OriginalDecoderRemaining 0) :
      x.1 j = ((D a.1).1 j.val,(J a.2).1.1 j.val) := rfl
  have hy (j : OriginalDecoderRemaining 0) :
      y.1 j = ((D b.1).1 j.val,(J b.2).1.1 j.val) := rfl
  have hOld : (x.2.1 = y.2.1) = ((D a.1).2 = (D b.1).2) := rfl
  have hFresh : (x.2.2.1 = y.2.2.1) = ((J a.2).1.2 = (J b.2).1.2) := rfl
  constructor
  · rintro ⟨first,old,fresh⟩
    rw [hOld] at old
    rw [hFresh] at fresh
    have hFirst (j : Fin 11) : ((D a.1).1 j,(J a.2).1.1 j) = ((D b.1).1 j,(J b.2).1.1 j) := by
      let s : OriginalDecoderRemaining 0 := ⟨j,Nat.zero_le _⟩
      have hs := congrFun first s
      rw [hx,hy] at hs
      exact hs
    exact ⟨D.injective (Prod.ext (funext fun j => congrArg Prod.fst (hFirst j)) old),
      Prod.ext (funext fun j => congrArg Prod.snd (hFirst j)) fresh⟩
  · rintro ⟨hab,hj⟩
    refine ⟨funext fun j => (hx j).trans ((Prod.ext (congrArg (fun r => (D r).1 j.val) hab)
      (congrArg (fun r : RegisterBasis v 11 × RegisterBasis v 11 => r.1 j.val) hj)).trans (hy j).symm),?_,?_⟩
    · rw [hOld,hab]
    · rw [hFresh]
      exact congrArg Prod.snd hj

/-- The original inverse CNOT carries an arbitrary operator on the
untouched external wire chart identically through its physical input. -/
theorem originalDecoderFullSyndromePrepare_externalReference
    (Ω : Matrix (P.cvqcPrivate2_Ext node member) (P.cvqcPrivate2_Ext node member) ℂ) :
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let T := ((1 : Matrix (RegisterBasis v 11 × RegisterBasis v 11) _ ℂ) ⊗ₖ Ω).submatrix J J
    let U : Matrix (P.cvqcPrivate2_Ret node member) _ ℂ :=
      (1 : Matrix (cvqcPrivate2_Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    let U' : Matrix (P.cvqcPrivate2_Out node member) (P.cvqcPrivate2_Out node member) ℂ := (1 : Matrix (cvqcPrivate2_Bank v) _ ℂ) ⊗ₖ U
    let W := P.originalDecoderFullSyndromePrepare node member
    Wᴴ * U' * W = (1 : Matrix (RegisterBasis v 42) _ ℂ) ⊗ₖ T := by
  intro J T U U' W
  refine (P.originalDecoderFullSyndromePrepare_reference node member U').trans ?_
  ext a b
  let D := originalDecoderDataPullback v
  let a' : P.cvqcPrivate2_In node member := (D.symm a.1,a.2)
  let b' : P.cvqcPrivate2_In node member := (D.symm b.1,b.2)
  let x := P.originalDecoderFullInputBasis node member a'
  let y := P.originalDecoderFullInputBasis node member b'
  simp only [Matrix.submatrix_apply,P.originalDecoderFullInputPull_symm]
  change (_ : Matrix (P.cvqcPrivate2_Out node member) _ ℂ) x y = _
  have hEx : x.2.2.2 = (J a.2).2 := rfl
  have hEy : y.2.2.2 = (J b.2).2 := rfl
  have h := P.cvqcPrivate2_originalDecoderFullInputBasis_mask_eq node member a' b'
  dsimp only at h
  change (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1) ↔
    D.symm a.1 = D.symm b.1 ∧ (J a.2).1 = (J b.2).1 at h
  rw [D.symm.injective.eq_iff] at h
  simp only [U',U,T,Matrix.kroneckerMap_apply,Matrix.submatrix_apply,Matrix.one_apply,hEx,hEy]
  exact cvqcPrivate2_threeIndicator_eq_two _ _ _ _ _ h _

private theorem cvqcPrivate2_originalDecoderFullSyndromePrepare_coisometry :
    let W := P.originalDecoderFullSyndromePrepare node member
    W * Wᴴ = (1 : Matrix (P.cvqcPrivate2_Out node member) (P.cvqcPrivate2_Out node member) ℂ) := by
  intro W
  let E := P.originalDecoderFullInputPull node member
  have hW : W = (1 : Matrix (P.cvqcPrivate2_In node member) (P.cvqcPrivate2_In node member) ℂ).submatrix E (Equiv.refl _) :=
    P.originalDecoderFullSyndromePrepare_eq_submatrix node member
  rw [hW,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_one,Matrix.submatrix_mul_equiv,
    Matrix.one_mul,Matrix.submatrix_one_equiv]

/-- Moving a carried external matrix to the entrance of the actual
original syndrome and decoder continuation changes only its final
original unmeasured reference. All complete native replies are fixed. -/
theorem originalNodeCiphertextTail_rightExternal {n : ℕ}
    (Ω : Matrix (P.cvqcPrivate2_Ext node member) (P.cvqcPrivate2_Ext node member) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : cvqcPrivate2_Word v × cvqcPrivate2_Word v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let place := P.syndromePlace node member
    let E := ambientPacketBasis place
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let T := ((1 : Matrix (RegisterBasis v 11 × RegisterBasis v 11) _ ℂ) ⊗ₖ Ω).submatrix J J
    let V := ((1 : Matrix (RegisterBasis v 78) _ ℂ) ⊗ₖ T).submatrix E E
    let U : Matrix (P.cvqcPrivate2_Ret node member) (P.cvqcPrivate2_Ret node member) ℂ :=
      (1 : Matrix (cvqcPrivate2_Old v) _ ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K (H : Matrix (Qubits n) (Qubits ambient) ℂ) :=
      nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
        (H * (nativeOriginalSyndromePrepare place)ᴴ) (F.raw 141) s
    originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B * K (G*V)) * Wᴴ) =
      originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B * K G) * Wᴴ) * U := by
  intro place E J T V U W B K
  let A : Matrix (P.cvqcPrivate2_Out node member) (P.cvqcPrivate2_Out node member) ℂ := (1 : Matrix (cvqcPrivate2_Bank v) _ ℂ) ⊗ₖ U
  let N : Matrix (P.cvqcPrivate2_In node member) (P.cvqcPrivate2_In node member) ℂ := (1 : Matrix (RegisterBasis v 42) _ ℂ) ⊗ₖ T
  have hN : Wᴴ * A * W = N := P.originalDecoderFullSyndromePrepare_externalReference node member Ω
  have hCo : W * Wᴴ = 1 := P.cvqcPrivate2_originalDecoderFullSyndromePrepare_coisometry node member
  have hM : N * Wᴴ = Wᴴ * A := by
    rw [← hN,Matrix.mul_assoc (Wᴴ * A),hCo,Matrix.mul_one]
  have hK : K (G*V) = K G * N :=
    originalSyndromeResponsePauli_rightReference place T cap (F.step 141) (F.msg 141) (F.raw 141) s G
  have hIn : (B * K (G*V)) * Wᴴ = ((B * K G) * Wᴴ) * A := by
    rw [hK,← Matrix.mul_assoc B,Matrix.mul_assoc (B * K G),hM,← Matrix.mul_assoc]
  rw [hIn]
  exact originalDecoderDirectOuter_rightReference cap (originalNodeFieldSuffix F 143) π decoded d ((B * K G) * Wᴴ) U

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedMagicInput


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_Load := P.OriginalNodeLoadedReference node member

theorem originalNodeLoadedWorkingPads_child
    (tr : Fin 4 ≃ Bool × Fin 2) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (i : Fin 14) (j : Fin 3) :
    nativeUseOriginalWorkingPads (originalNodeUsePads node member tr K child i) (j.castAdd 3) = child i j := by
  rw [originalNodeLoadedWorkingPads]
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  unfold originalNodeUseInput
  change (match e.symm (e (.inl j)) with
    | .inl r => child i r
    | .inr r => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i r)) = _
  rw [Equiv.symm_apply_apply]

theorem originalNodeLoadedWorkingPads_encoder
    (tr : Fin 4 ≃ Bool × Fin 2) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (i : Fin 14) (j : Fin 3) :
    nativeUseOriginalWorkingPads (originalNodeUsePads node member tr K child i) (j.natAdd 3) =
      runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i j) := by
  rw [originalNodeLoadedWorkingPads]
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  unfold originalNodeUseInput
  change (match e.symm (e (.inr j)) with
    | .inl r => child i r
    | .inr r => runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K) (transversalAddress i r)) = _
  rw [Equiv.symm_apply_apply]

/-- The actual original post-encoder input amplitude, under the original
child ledger keys and completed outer-code pad keys. All unopened native
resource products occupy their original loaded coordinates. -/
theorem originalNodeLoadedGoodInput_factor
    [Fintype (P.cvqcPrivate3_Load node member)] [DecidableEq (P.cvqcPrivate3_Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (ψ : Qubits 42 → P.cvqcPrivate3_Load node member → ℂ) (x : Qubits ambient) :
    let p := originalNodeUsePads node member tr K child
    let a := P.originalNodeLoadedInputBasis node member split tr x
    let z := nativeUseLayerInitialEquiv v split tr _ a
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let enc := runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)
    let good (i : Fin 14) :=
      authenticatedMagicColumn π (child i) (fun j => P.decoderPacketReport x (node.childPacket member i j))
    let resource (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0
        (nativeUseLayerLoadMagic (fun d r => ψ (transversalQuestions.symm d) r))) a =
      (∏ i, good i) * (∏ i, resource i) *
        encodeRegister v 42 π enc ψ (ambientPacketBasis place x).1 z.2 := by
  intro p a z place enc good resource
  let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
  let y := (ambientPacketBasis place x).1
  let m (i : Fin 14) := authenticatedMagicColumn π (k i ∘ Fin.castAdd 3) ((z.1 i).1 ∘ Fin.castAdd 3)
  have h (i : Fin 14) : m i = good i := by
    unfold m good
    have hk : k i ∘ Fin.castAdd 3 = child i := funext (originalNodeLoadedWorkingPads_child node member tr K child i)
    have hg : (z.1 i).1 ∘ Fin.castAdd 3 = fun j => P.decoderPacketReport x (node.childPacket member i j) :=
      funext (P.originalNodeLoadedInputBasis_child node member split tr x i)
    rw [hk,hg]
  have hKey (i : Fin 14) (r : Fin 3) : k i (r.natAdd 3) = enc (transversalAddress i r) :=
    originalNodeLoadedWorkingPads_encoder node member tr K child i r
  have hRow (i : Fin 14) (r : Fin 3) : (z.1 i).1 (r.natAdd 3) = y (transversalAddress i r) :=
    P.originalNodeLoadedInputBasis_encoder node member split tr x i r
  rw [nativeUseLayerOriginalPadMatrix_loadMagic]
  change (∏ i, m i) * (∏ i, resource i) *
      (∑ d : NativeUseLayerData, (∏ i : Fin 14, ∏ j : Fin 3,
        cipherBasis v π (k i (j.natAdd 3)) (d i j) ((z.1 i).1 (j.natAdd 3))) *
        ψ (transversalQuestions.symm d) z.2) = _
  simp only [h,hKey,hRow]
  apply congrArg (((∏ i, good i) * ∏ i, resource i) * ·)
  rw [← transversalQuestions.sum_comp]
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro d _
  let e : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  let f (j : Fin 42) := cipherBasis v π (enc j) (d j) (y j)
  have hProd : (∏ i : Fin 14, ∏ j : Fin 3,
      cipherBasis v π (enc (transversalAddress i j)) (transversalQuestions d i j) (y (transversalAddress i j))) =
      ∏ j : Fin 42, cipherBasis v π (enc j) (d j) (y j) := by
    change (∏ i : Fin 14, ∏ j : Fin 3, f (e (i,j))) = ∏ j, f j
    exact (Fintype.prod_prod_type (f ∘ e)).symm.trans (e.prod_comp f)
  rw [hProd,Equiv.symm_apply_apply]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderDensity


set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] originalDecoderSplitInputPads originalDecoderPadTape originalDecoderLiteralReadPath
  nativeOriginalSyndromeRetainedInput CCZGlobalPreparationLayout.originalDecoderFullSyndromePrepare

/-- An arbitrary original reply applies its rectangular operator on
both sides of the carried amplitude density. -/
theorem syndromeDecoderDensity_mulVec {A B : Type*} [Fintype A] (G : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (G *ᵥ ψ) = G * amplitudeDensity ψ * Gᴴ := by
  rw [amplitudeDensity,amplitudeDensity,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate4_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate4_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate4_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate4_SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

/-- Fix an actual syndrome Pauli row and sum the original decoder
consumed-pad fiber. The same clean syndrome coefficient factors out,
while the inverse CNOT answer, eleven complete Bell replies and
arbitrary outer ciphertext operator stay on their original charts. -/
theorem originalNodeCleanSyndromeDecoder_conditioned {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (η : P.cvqcPrivate4_Ext node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (K : cvqcPrivate4_Word v × cvqcPrivate4_Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.cvqcPrivate4_Ref node member) ℂ)
    (y : cvqcPrivate4_Word v) (q : cvqcPrivate4_SynKeys v) (hy : y ∈ nativeOriginalSyndromeAccept v π) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (p : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm p,o)
    let U (p : OriginalDecoderPauliTape v) :=
      P.originalDecoderSyndromeFreshInput node member π (key p).2 η
    let φ (p : OriginalDecoderPauliTape v) :=
      syndromeReadProduct (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase (U p)))
        (clearSyndromeAncillas v)
    let ξ (p : OriginalDecoderPauliTape v) :=
      nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π (key p).1 (φ p)
    let s := nativeOriginalSyndromeMaskEquiv v q
    let I := answerOperator step msg raw
    let W := P.originalDecoderFullSyndromePrepare node member
    let G := I * K s * Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.cvqcPrivate4_Ext node member) (P.cvqcPrivate4_Ext node member) ℂ)
    let ψ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η))
    let c := originalSyndromeReferenceScalar π y q
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
        (amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y s *ᵥ ξ p)))) =
      if compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q) then
        (c * star c) • ∑ p : OriginalDecoderPauliTape v,
          originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape p) ψ
            (originalDecoderDirectOuter cap F π decoded p G * T)
      else 0 := by
  intro m path key U φ ξ s I W G T ψ c
  let d (p : OriginalDecoderPauliTape v) (a : RegisterBasis v 42 × P.cvqcPrivate4_Ref node member) :=
    applyRegisterPads π (key p).1 (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase (U p))) a.1 a.2
  let L (p : OriginalDecoderPauliTape v) :=
    nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
  have hRows (p : OriginalDecoderPauliTape v) :
      amplitudeDensity (retainedDecodedPauliBranch K y s *ᵥ ξ p) =
        if compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q)
        then (c * star c) • amplitudeDensity (K s *ᵥ d p) else 0 :=
    nativeOriginalSyndromeClean_retainedDensity (P.syndromePlace node member) π (key p).1
      (originalDecoderSyndromeLogicalPhase (U p)) K y q hy
  change (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p, L p _) = _
  simp only [syndromeDecoderDensity_mulVec I,hRows]
  by_cases h : compatibleSyndromes 0 ((0,0) : CoordinateFrame v) (unpermuteSyndromeFlips π q)
  · rw [if_pos h]
    simp only [if_pos h,Matrix.mul_smul,Matrix.smul_mul,map_smul,← Finset.smul_sum]
    rw [smul_comm (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ (c * star c)]
    apply congrArg ((c * star c) • ·)
    simp only [← syndromeDecoderDensity_mulVec I]
    have hDecoder := P.originalDecoderFullSyndromeCleanDensity node member π cap F decoded o η step msg raw (K s)
    dsimp only at hDecoder
    exact hDecoder
  · simp only [if_neg h,Matrix.mul_zero,Matrix.zero_mul,map_zero,Finset.sum_const_zero,smul_zero]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeLowerTransport


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate5_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate5_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- If two product charts have the same first coordinate and agreement
in one second coordinate implies agreement in the other, then the
second coordinates determine one another. -/
theorem productCharts_second_eq_iff {A B C D : Type*} [Nonempty B]
    (E : A ≃ B × C) (e : A ≃ B × D)
    (h₁ : ∀ a, (E a).1 = (e a).1)
    (h₂ : ∀ a b, (E a).2 = (E b).2 → (e a).2 = (e b).2)
    (a b : A) : (E a).2 = (E b).2 ↔ (e a).2 = (e b).2 := by
  constructor
  · exact h₂ a b
  · intro h
    let z : B := Classical.choice inferInstance
    let a' := E.symm (z,(E a).2)
    let b' := E.symm (z,(E b).2)
    have ha : E a' = (z,(E a).2) := E.apply_symm_apply _
    have hb : E b' = (z,(E b).2) := E.apply_symm_apply _
    have ha₂ := congrArg (Prod.snd : B × C → C) ha
    have hb₂ := congrArg (Prod.snd : B × C → C) hb
    have h₃ : (e a').1 = (e b').1 := by rw [← h₁ a',← h₁ b',ha,hb]
    have h₄ : (e a').2 = (e b').2 := by
      rw [h₂ a' a ha₂,h₂ b' b hb₂,h]
    have he : a' = b' := e.injective (Prod.ext h₃ h₄)
    exact ha₂.symm.trans ((congrArg (Prod.snd ∘ E) he).trans hb₂)

private theorem cvqcPrivate5_originalUseRaw_ne_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (i j : Fin 14) (s : Fin 10) (r : Fin (cczUseReadWord s).length) (g : Fin 3) (t : Fin 2) :
    node.useBankPacket member i (nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get r)) ≠
      originalUseLowerPacket node member (j,finProdFinEquiv (g,t)) := by
  intro h
  unfold originalUseLowerPacket at h
  rw [Equiv.symm_apply_apply] at h
  have e := node.useBankPacket_injective member (a₁ := (i,_)) (a₂ := (j,_)) h
  have hij : i = j := congrArg Prod.fst e
  subst j
  have hs := congrArg Prod.snd e
  have hs' : localUseRecordIndex split tr (member node i) i (.inl ⟨s,r⟩) =
      localUseRecordIndex split tr (member node i) i (.inr (g,t)) := congrArg useBankPacketIndex hs
  cases (localUseRecordIndex split tr (member node i) i).injective hs'

private theorem cvqcPrivate5_originalUseInactive_ne_lower
    (i j : Fin 14) (g h : Fin 3) (e : GadgetMemberEndpoint 2) (t : Fin 2) :
    node.useBankPacket member i (terminalInactiveSlot (member node i) (g,e)) ≠
      originalUseLowerPacket node member (j,finProdFinEquiv (h,t)) := by
  intro eq
  unfold originalUseLowerPacket at eq
  rw [Equiv.symm_apply_apply] at eq
  have r := node.useBankPacket_injective member (a₁ := (i,_)) (a₂ := (j,_)) eq
  have hij : i = j := congrArg Prod.fst r
  subst j
  have p := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (congrArg Prod.snd r)))
  have hg : g = h := congrArg Prod.fst p
  subst h
  have hp : (!(member node i g)) = member node i g :=
    congrArg (fun x : Fin 3 × GadgetEndpoint 2 => x.2.1.1) p
  cases hs : member node i g <;> simp [hs] at hp

private theorem cvqcPrivate5_originalNodeSyndromeFiber_outsideLower
    (r s : P.cvqcPrivate5_Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member r).2 = (P.originalUseSyndromeReferenceBasis node member s).2)
    (a : Fin ambient)
    (ha : ∀ p : Fin (14*6) × Fin (3*7^v), a ≠ (P.originalUseLowerPlace node member p).val) :
    P.syndromeFiberBase node member r a = P.syndromeFiberBase node member s a := by
  let U := P.syndromePlace node member
  let T := ambientPacketBasis U
  let x := P.syndromeFiberBase node member r
  let y := P.syndromeFiberBase node member s
  have hx : T x = (0,r) := T.apply_symm_apply _
  have hy : T y = (0,s) := T.apply_symm_apply _
  by_cases hU : a ∈ Set.range U
  · obtain ⟨⟨j,k⟩,rfl⟩ := hU
    obtain ⟨p,rfl⟩ := (finProdFinEquiv : Positions v ≃ Fin (3*7^v)).surjective k
    have bitInjective : Function.Injective packetBit := by
      intro a b ha
      cases a <;> cases b <;> simp_all [packetBit]
    apply bitInjective
    rw [← ambientPacketBasis_used U x,← ambientPacketBasis_used U y]
    exact congrFun (congrFun ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm) j) p
  · let d : {u // u ∉ Set.range U} := ⟨a,hU⟩
    have hd : d ∉ Set.range (P.originalUseLowerPlace node member) := by
      rintro ⟨p,hp⟩
      exact ha p (congrArg Subtype.val hp.symm)
    have hEq := congrFun h ⟨d,hd⟩
    change r d = s d at hEq
    exact (ambientPacketBasis_unused U x d).symm.trans
      ((congrFun (congrArg Prod.snd hx) d).trans
       (hEq.trans ((congrFun (congrArg Prod.snd hy) d).symm.trans (ambientPacketBasis_unused U y d))))

/-- Altering the original lower words preserves the unopened resources
and the actual earlier use report table on the syndrome complement. -/
theorem originalNodeCompressedSyndromeResidualBasis_second
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (r s : P.cvqcPrivate5_Ref node member)
    (h : (P.originalUseSyndromeReferenceBasis node member r).2 = (P.originalUseSyndromeReferenceBasis node member s).2) :
    (P.originalNodeCompressedSyndromeResidualBasis node member split tr r).2 =
      (P.originalNodeCompressedSyndromeResidualBasis node member split tr s).2 := by
  let x := P.syndromeFiberBase node member r
  let y := P.syndromeFiberBase node member s
  let E := P.originalNodeUseTerminalBasis node member split tr
  let eqOutside := P.cvqcPrivate5_originalNodeSyndromeFiber_outsideLower node member r s h
  let full := P.fullBankPlace node member
  let inside (p : Fin (14*6) × Fin (3*7^v)) :=
    let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
    let d : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
    P.place (node.useBankPacket member a.1 (useBankLowerSlot (member node a.1) d.1 d.2),p.2)
  have hIn (p : Fin (14*6) × Fin (3*7^v)) :
      inside p ∈ Set.range full := by
    let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
    let d : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
    exact P.fullNodeBank_mem node member (.inl (a.1,useBankLowerSlot (member node a.1) d.1 d.2)) p.2
  change (P.originalNodeLoadedSpectators node member ((E x).1).2,(E x).2) =
    (P.originalNodeLoadedSpectators node member ((E y).1).2,(E y).2)
  apply Prod.ext
  · apply Prod.ext
    · funext i g t u
      change ((E x).1).2.1 i g t u = ((E y).1).2.1 i g t u
      rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,P.fullNodeBankBasis_at,
        P.fullNodeBankBasis_at]
      apply congrArg packetBit
      apply eqOutside
      rintro p hp
      have e := congrArg Prod.fst (P.place.injective hp)
      let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
      obtain ⟨⟨g',t'⟩,ha⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective a.2
      change node.useBankPacket member i (terminalInactiveSlot (member node i) (g,t)) =
        originalUseLowerPacket node member (a.1,a.2) at e
      rw [← ha] at e
      exact cvqcPrivate5_originalUseInactive_ne_lower node member i a.1 g g' t t' e
    · apply Prod.ext
      · funext j u
        change ((E x).1).2.2.1 (.inr (.inr j)) u = ((E y).1).2.2.1 (.inr (.inr j)) u
        rw [P.originalNodeUseTerminalBasis_fresh,P.originalNodeUseTerminalBasis_fresh,P.fullNodeBankBasis_at,
          P.fullNodeBankBasis_at]
        apply congrArg packetBit
        apply eqOutside
        rintro p hp
        let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
        let z : Fin 3 × Fin 2 := finProdFinEquiv.symm a.2
        have e := congrArg Prod.fst (P.place.injective hp)
        exact useBankPacket_ne_postUseFresh node member a.1 (useBankLowerSlot (member node a.1) z.1 z.2)
          (.inr (.inr j)) e.symm
      · funext j
        change ((E x).1).2.2.2 j = ((E y).1).2.2.2 j
        rw [P.originalNodeUseTerminalBasis_outside,P.originalNodeUseTerminalBasis_outside,
          ambientPacketBasis_unused,ambientPacketBasis_unused]
        apply eqOutside
        intro p hp
        exact j.2 (hp.symm ▸ hIn p)
  · funext i j t u
    rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    apply congrArg packetBit
    apply eqOutside
    rintro p hp
    have e := congrArg Prod.fst (P.place.injective hp)
    let a : Fin 14 × Fin 6 := finProdFinEquiv.symm p.1
    obtain ⟨⟨g,s⟩,ha⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective a.2
    change node.useBankPacket member i (nativeLocalUseRole split tr (member node i) i j ((cczUseReadWord j).get t)) =
      originalUseLowerPacket node member (a.1,a.2) at e
    rw [← ha] at e
    exact cvqcPrivate5_originalUseRaw_ne_lower node member split tr i a.1 j t g s e

/-- The compressed lower key matrix acts on the original physical
lower packet wires and as the identity on their complete complement. -/
theorem originalNodeCompressedLowerPad_physical
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : cvqcPrivate5_Lower v) :
    let E := P.originalUseSyndromeReferenceBasis node member
    let L := packetBankPadMatrix π (originalUseRetiredKeyEquiv v p)
    P.originalNodeCompressedLowerPad node member split tr π p =
      (L ⊗ₖ (1 : Matrix (P.OriginalUseSyndromeExternal node member) _ ℂ)).submatrix E E := by
  intro E L
  let C := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  have h₁ (r : P.cvqcPrivate5_Ref node member) : (E r).1 = (C r).1 := by
    let x := P.syndromeFiberBase node member r
    let D := ambientPacketBasis (P.syndromePlace node member)
    have h := P.originalNodeCompressedSyndromeBasis_lower node member split tr x
    change (C r).1 = (E (D x).2).1 at h
    rw [show D x = (0,r) from D.apply_symm_apply _] at h
    exact h.symm
  have h₂ (r s : P.cvqcPrivate5_Ref node member) : (E r).2 = (E s).2 ↔ (C r).2 = (C s).2 :=
    productCharts_second_eq_iff E C h₁ (P.originalNodeCompressedSyndromeResidualBasis_second node member split tr) r s
  ext r s
  simp only [originalNodeCompressedLowerPad,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,L,originalUseRetiredKeyEquiv_apply]
  change L (C r).1 (C s).1 * (1 : Matrix (P.OriginalNodeSyndromeSpectators node member ×
    (Fin 14 → UseBankReports v)) _ ℂ) (C r).2 (C s).2 =
    L (E r).1 (E s).1 * (1 : Matrix (P.OriginalUseSyndromeExternal node member) _ ℂ) (E r).2 (E s).2
  simp only [← h₁,Matrix.one_apply,← h₂]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalArbitrarySyndromeDecoder


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode PauliBinary CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate6_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate6_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- The original syndrome-to-decoder handoff for an arbitrary live
data and reference amplitude, summing exactly the consumed decoder
keys while holding every original complete response fixed. -/
theorem originalNodeArbitrarySyndromeDecoder_conditioned {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (o : OriginalDecoderOutsidePads v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (step : RoundStep n) (msg : Str) (raw : Qubits step.outW.length)
    (K : cvqcPrivate6_Word v × cvqcPrivate6_Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.cvqcPrivate6_Ref node member) ℂ)
    (y : cvqcPrivate6_Word v) (q : cvqcPrivate6_Word v × cvqcPrivate6_Word v) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let path := originalDecoderLiteralReadPath cap F π decoded
    let key (p : OriginalDecoderPauliTape v) :=
      (originalDecoderSplitInputPads v).symm ((originalDecoderPadTape v).symm p,o)
    let ξ (p : OriginalDecoderPauliTape v) :=
      let x (r : P.cvqcPrivate6_Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
      let D (a : RegisterBasis v 42) (r : P.cvqcPrivate6_Ref node member) := ψ a (x r).2.2.2 *
        ∏ j : Fin 11, encryptedHadamardResource v π ((key p).2 j).1 ((key p).2 j).2
          ((x r).1 ⟨j,Nat.zero_le _⟩).2 ((x r).2.2.1 j)
      nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π (key p).1
        (syndromeReadProduct D (clearSyndromeAncillas v))
    let I := answerOperator step msg raw
    let W := P.originalDecoderFullSyndromePrepare node member
    let G := I * K q * Wᴴ
    let T := originalDecoderRetainedPad π o (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
    let row := P.originalSyndromeArbitraryClearRow node member π (y+q.1) ψ
    let φ := P.originalDecoderClearRows node member row
    (Fintype.card (OriginalDecoderPauliTape v) : ℂ)⁻¹ • (∑ p : OriginalDecoderPauliTape v,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 p
        (amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y q *ᵥ ξ p)))) =
      ∑ p : OriginalDecoderPauliTape v,
        originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape p) φ
          (originalDecoderDirectOuter cap F π decoded p G * T) := by
  intro m path key ξ I W G T row φ
  let U (p : OriginalDecoderPauliTape v) := P.originalDecoderArbitrarySyndromeInput node member π (key p).1 (key p).2 row
  have hRow (p : OriginalDecoderPauliTape v) :
      amplitudeDensity (I *ᵥ (retainedDecodedPauliBranch K y q *ᵥ ξ p)) = amplitudeDensity (I *ᵥ (K q *ᵥ U p)) := by
    rw [syndromeDecoderDensity_mulVec I,syndromeDecoderDensity_mulVec I]
    exact congrArg (fun ρ => I*ρ*Iᴴ)
      (P.originalNodeArbitrarySyndrome_retainedDensity node member π (key p).1 (key p).2 K y q ψ)
  simp only [hRow]
  exact P.originalDecoderFullSyndromeArbitraryDensity node member π cap F decoded o row step msg raw (K q)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


