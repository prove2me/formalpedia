-- Prove2me | Definitions.hex_62.hex_04.Def_CVQC_CCZ_9849c0d5ab
-- name    : CVQC_CCZ_9849c0d5ab
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:40:39.900669+00:00
-- url     : https://prove2.me/theorems/6204c3c8-de6a-5c1c-9744-0c57d5d79859
-- title:
--   CCZ Native Original Lower Pad Average
-- statement:
--   - **CCZ Native Original Lower Pad Average.** The 84 original retained lower packet keys, with the two original controlled-output endpoints at their exact addresses.
--   - **CCZ Native Original Arbitrary Syndrome.** Resolve one arbitrary clear syndrome row on the retained data. All original decoder H pairs remain unopened until their own native calls.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalLowerPadAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLowerPadAverage.lean), [Lem_QSampVerif_CCZNativeOriginalArbitrarySyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitrarySyndrome.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalLowerPadAverage.lean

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
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalLowerPadAverage


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate1_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate1_Raw (v : ℕ) := Fin 14 → CCZGlobalPreparationLayout.UseBankReports v

/-- The 84 original retained lower packet keys, with the two original
controlled-output endpoints at their exact addresses. -/
def originalUseRetiredKeyEquiv (v : ℕ) : cvqcPrivate1_Lower v ≃ (Fin 14 × Fin 6 → Pad (Positions v)) :=
  let E : Fin 14 × (Fin 3 × Fin 2) ≃ Fin 14 × Fin 6 :=
    (Equiv.refl (Fin 14)).prodCongr finProdFinEquiv
  let a : cvqcPrivate1_Lower v ≃ (Fin 14 × (Fin 3 × Fin 2) → Report v × Report v) :=
    (Equiv.piCongrRight fun _ : Fin 14 => (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm
  a.trans (Equiv.arrowCongr E (padComponents (Positions v)))

theorem originalUseRetiredKeyEquiv_apply {v : ℕ} (p : cvqcPrivate1_Lower v) :
    originalUseRetiredKeyEquiv v p = nativeUseRetiredPacketPad v p := rfl

private theorem cvqcPrivate1_discardBankDensity_fibers {A L R : Type*} [Fintype L] [DecidableEq L]
    (E : A ≃ L × R) (ξ : A → ℂ) :
    let χ (i j : L) (x : A) := if (E x).1 = i then ξ (E.symm (j,(E x).2)) else 0
    (liveReference L (traceExtracted ((amplitudeDensity ξ).submatrix E.symm E.symm))).submatrix E E =
      (Fintype.card L : ℂ)⁻¹ • ∑ i : L, ∑ j : L, amplitudeDensity (χ i j) := by
  intro χ
  ext x y
  simp only [liveReference,traceExtracted,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Matrix.smul_apply,Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,
    Matrix.one_apply,smul_eq_mul]
  let a := (E x).1
  let b := (E y).1
  let f (j : L) := ξ (E.symm (j,(E x).2)) * star (ξ (E.symm (j,(E y).2)))
  let c := (Fintype.card L : ℂ)⁻¹
  change c * (if a = b then 1 else 0) * (∑ j, f j) = c * ∑ i, ∑ j,
    (if a = i then ξ (E.symm (j,(E x).2)) else 0) * star (if b = i then ξ (E.symm (j,(E y).2)) else 0)
  let t (i : L) := ∑ j, (if a = i then ξ (E.symm (j,(E x).2)) else 0) *
    star (if b = i then ξ (E.symm (j,(E y).2)) else 0)
  have ht : (∑ i, t i) = t a := by
    apply Finset.sum_eq_single
    · intro i _ hi
      simp only [t,Ne.symm hi,if_false,zero_mul,Finset.sum_const_zero]
    · simp
  change _ = c * ∑ i, t i
  rw [ht]
  by_cases h : a = b
  · simp only [h,t,if_true,mul_one,f]
  · simp only [h,t,Ne.symm h,if_false,if_true,star_zero,mul_zero,zero_mul,Finset.sum_const_zero]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Joint :=
  RegisterBasis v 78 × (P.OriginalNodeSyndromeSpectators node member × cvqcPrivate1_Raw v)

/-- Separate the original retired lower bank from the retained original
syndrome packets, untouched spectators and previously read raw words. -/
noncomputable def originalNodeSyndromeLowerBasis
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Qubits ambient ≃ SyndromeRetiredBank v × P.cvqcPrivate1_Joint node member :=
  let E := ambientPacketBasis (P.syndromePlace node member)
  let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  let s : RegisterBasis v 78 × P.OriginalNodeSyndromeResidual node member ≃ SyndromeRetiredBank v × P.cvqcPrivate1_Joint node member :=
    ⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),fun _ => rfl,fun _ => rfl⟩
  E.trans (((Equiv.refl _).prodCongr R).trans s)

private theorem cvqcPrivate1_originalNodeSyndromeLowerPad_matrix
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p : cvqcPrivate1_Lower v) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    P.originalNodeCompressedAmbientLowerPad node member split tr π p =
      (packetBankPadMatrix π (originalUseRetiredKeyEquiv v p) ⊗ₖ
        (1 : Matrix (P.cvqcPrivate1_Joint node member) (P.cvqcPrivate1_Joint node member) ℂ)).submatrix E E := by
  intro E
  let S := ambientPacketBasis (P.syndromePlace node member)
  let R := P.originalNodeCompressedSyndromeResidualBasis node member split tr
  ext x y
  rw [originalUseRetiredKeyEquiv_apply]
  unfold originalNodeCompressedAmbientLowerPad originalNodeCompressedLowerPad
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  have hE (z : Qubits ambient) : E z = ((R (S z).2).1,(S z).1,(R (S z).2).2) := rfl
  rw [hE x,hE y]
  simp only [Matrix.one_apply,Prod.mk.injEq]
  by_cases hData : (S x).1 = (S y).1 <;> by_cases hRef : (R (S x).2).2 = (R (S y).2).2 <;>
    simp [S,R] at hData hRef <;> simp [S,R,hData,hRef]

/-- Averaging precisely the 84 independent original retained lower keys
depolarizes their own physical bank and preserves the entire carried
syndrome-and-reference marginal. -/
theorem originalNodeSyndromeLowerPad_average
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (ρ : Matrix (Qubits ambient) (Qubits ambient) ℂ) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π
    (Fintype.card (cvqcPrivate1_Lower v) : ℂ)⁻¹ • (∑ p : cvqcPrivate1_Lower v, L p * ρ * (L p)ᴴ) =
      (liveReference (SyndromeRetiredBank v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
  intro E L
  simp only [L,P.cvqcPrivate1_originalNodeSyndromeLowerPad_matrix]
  exact packetBankPadMatrix_indexed_average_on π E (originalUseRetiredKeyEquiv v) ρ

/-- The exact original lower-pad average separates a fixed physical
lower basis label from the coherent plaintext fiber, with the original
syndrome packets, raw words and arbitrary joint reference carried. -/
theorem originalNodeSyndromeLowerPad_fibers
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeSyndromeLowerBasis node member split tr
    let L := P.originalNodeCompressedAmbientLowerPad node member split tr π
    let χ (i j : SyndromeRetiredBank v) (x : Qubits ambient) :=
      if (E x).1 = i then ξ (E.symm (j,(E x).2)) else 0
    (Fintype.card (cvqcPrivate1_Lower v) : ℂ)⁻¹ • (∑ p : cvqcPrivate1_Lower v, L p * amplitudeDensity ξ * (L p)ᴴ) =
      (Fintype.card (SyndromeRetiredBank v) : ℂ)⁻¹ • ∑ i : SyndromeRetiredBank v,
        ∑ j : SyndromeRetiredBank v, amplitudeDensity (χ i j) := by
  intro E L χ
  rw [P.originalNodeSyndromeLowerPad_average]
  exact cvqcPrivate1_discardBankDensity_fibers E ξ

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalArbitrarySyndrome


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

private abbrev cvqcPrivate2_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

/-- Resolve one arbitrary clear syndrome row on the retained data. All
original decoder H pairs remain unopened until their own native calls. -/
noncomputable def originalSyndromeArbitraryClearRow (π : Equiv.Perm (Positions v))
    (s : cvqcPrivate2_Word v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ :=
  let raw := nativeOriginalSyndromeWord v s
  physicalSyndromeRead (runSyndromeCipher (syndromeReadProduct ψ (clearSyndromeAncillas v)))
    (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)

/-- One accepted original syndrome Pauli row on arbitrary clear data
is the identical unnormalized logical-reference amplitude for every
retained decoder key, followed by that original live key and the actual
padded fresh H pairs. -/
theorem originalNodeArbitrarySyndrome_retainedDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (fresh : DecoderPairKeys v)
    (K : cvqcPrivate2_Word v × cvqcPrivate2_Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.cvqcPrivate2_Ref node member) ℂ)
    (y : cvqcPrivate2_Word v) (q : cvqcPrivate2_Word v × cvqcPrivate2_Word v) (ψ : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ) :
    let basis (r : P.cvqcPrivate2_Ref node member) := P.originalDecoderFullInputBasis node member (0,r)
    let D (a : RegisterBasis v 42) (r : P.cvqcPrivate2_Ref node member) :=
      ψ a (basis r).2.2.2 * ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2
        ((basis r).1 ⟨j,Nat.zero_le _⟩).2 ((basis r).2.2.1 j)
    let ξ := nativeOriginalSyndromeRetainedInput (P.syndromePlace node member) π k
      (syndromeReadProduct D (clearSyndromeAncillas v))
    let row := P.originalSyndromeArbitraryClearRow node member π (y+q.1) ψ
    amplitudeDensity (retainedDecodedPauliBranch K y q *ᵥ ξ) =
      amplitudeDensity (K q *ᵥ P.originalDecoderArbitrarySyndromeInput node member π k fresh row) := by
  intro basis D ξ row
  let f (r : P.cvqcPrivate2_Ref node member) := ∏ j : Fin 11, encryptedHadamardResource v π (fresh j).1 (fresh j).2
    ((basis r).1 ⟨j,Nat.zero_le _⟩).2 ((basis r).2.2.1 j)
  let e (r : P.cvqcPrivate2_Ref node member) := (basis r).2.2.2
  let B := syndromeReadProduct ψ (clearSyndromeAncillas v)
  have hB : syndromeReadProduct D (clearSyndromeAncillas v) =
      fun a r => B a (e r)*f r := by
    funext a r
    simp only [syndromeReadProduct,D,B,e,f,mul_assoc]
  have hCnot : runSyndromeCipher (fun a r => B a (e r)*f r) =
      fun a r => runSyndromeCipher B a (e r)*f r := by
    simp only [runSyndromeCipher_eq_word]
    exact runAddressedCnotCipher_carryReference syndromeCNOTWord B e f
  have hSlice : (fun c => ξ (y+q.1,c)) =
      P.originalDecoderArbitrarySyndromeInput node member π k fresh row := by
    funext ⟨a,r⟩
    let raw := nativeOriginalSyndromeWord v (y+q.1)
    let w := (fun j c => raw.1 j c ∘ π,fun j c => raw.2 j c ∘ π)
    let t (j : Fin 42) := rawZIndex π (k j) (a j)
    let p : ℂ := ∏ j : Fin 42, sign ((k j).z ⬝ᵥ (a j+(k j).x))
    change p * physicalSyndromeRead (runSyndromeCipher (syndromeReadProduct D (clearSyndromeAncillas v))) w t r =
      applyRegisterPads π k (fun a r => row a (e r)*f r) a r
    rw [hB,hCnot,registerPads_explicit]
    change p * physicalSyndromeRead (fun a r => runSyndromeCipher B a (e r)*f r) w t r =
      p * (physicalSyndromeRead (runSyndromeCipher B) w t (e r)*f r)
    congr 1
    unfold physicalSyndromeRead
    simp only [Finset.sum_mul,mul_assoc]
  rw [nativePacketDecodedPauliBranch_apply,amplitudeDensity_sign,hSlice]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


