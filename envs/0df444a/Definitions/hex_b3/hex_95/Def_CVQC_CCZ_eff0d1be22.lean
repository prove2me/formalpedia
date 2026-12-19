-- Prove2me | Definitions.hex_b3.hex_95.Def_CVQC_CCZ_eff0d1be22
-- name    : CVQC_CCZ_eff0d1be22
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:51:50.267847+00:00
-- url     : https://prove2.me/theorems/b395c3a8-5699-5f83-b411-b05c60c3df94
-- title:
--   CCZ Native Original Bare Initial
-- statement:
--   - **CCZ Native Original Bare Initial.** The bare physical entry carrier contains the 84 original working packet words and the complete unmeasured reference.
--   - **CCZ Native Original Decoder Arbitrary Retire.** The exact final original Bell row for a retained arbitrary clear amplitude and that row's chronological original Pauli history.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalBareInitial](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalBareInitial.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryRetire](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryRetire.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalBareInitial.lean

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

import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
import Definitions.hex_57.hex_b7.Def_CVQC_CCZ_38d88635b8
import Definitions.hex_44.hex_65.Def_CVQC_CCZ_1ab2a2ec3c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalBareInitial


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Classical Matrix

private def cvqcPrivate1_stripInitialBare (v : ℕ) : NativeUseBareRegister v 0 Unit ≃ RegisterBasis v 6 where
  toFun := Prod.fst
  invFun r := (r,(fun i => i.elim0),())
  left_inv r := by
    obtain ⟨a,c,⟨⟩⟩ := r
    have h : (fun i : Fin 0 => i.elim0) = c := funext fun i => i.elim0
    change (a,(fun i : Fin 0 => i.elim0),()) = (a,c,())
    rw [h]
  right_inv _ := rfl

/-- The bare physical entry carrier contains the 84 original working
packet words and the complete unmeasured reference. -/
def nativeUseBareInitialEquiv (v : ℕ) (Ref : Type*) :
    NativeUseLayerBareRegister v 0 Ref ≃ (Fin 14 → RegisterBasis v 6) × Ref :=
  (Equiv.piCongrRight (fun i => (Equiv.cast (congrArg (fun s => NativeUseBareRegister v s Unit)
    (nativeUseLayerStage_initial i))).trans (cvqcPrivate1_stripInitialBare v))).prodCongr (Equiv.refl Ref)

private theorem cvqcPrivate1_nativeUseBareInitialEquiv_local (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord) (s : Fin 11) (hs : s = 0)
    (x : NativeUseRegister v split tr s Unit) :
    let y := cast (congrArg (fun k => NativeUseRegister v split tr k Unit) hs) x
    (cvqcPrivate1_stripInitialBare v (cast (congrArg (fun k => NativeUseBareRegister v k Unit) hs)
      (nativeUseForgetFuture v split tr s x))) = y.1 ∧
    nativeUseClearResourceTail v split tr b s (10-s) x.2.1 = nativeUseClearResourceTail v split tr b 0 10 y.2.1 := by
  subst s
  exact ⟨rfl,rfl⟩

/-- The bare original input tensor places the working words, all
future clear resource columns and the unchanged reference. -/
theorem nativeUseLayerFutureTensor_initial {Ref : Type*} (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let L := nativeUseBareInitialEquiv v Ref
    nativeUseLayerFutureTensor v split tr b 0 ψ x =
      ψ (L.symm (fun i => ((E x).1 i).1,(E x).2)) *
        ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((E x).1 i).2 := by
  intro E L
  let X := nativeUseLayerForgetFuture v split tr 0 x
  have hWord (i : Fin 14) : (L X).1 i = ((E x).1 i).1 :=
    (cvqcPrivate1_nativeUseBareInitialEquiv_local v split tr (b i) (nativeUseLayerStage 0 i) (nativeUseLayerStage_initial i) (x.1 i)).1
  have hResource (i : Fin 14) : nativeUseClearResourceTail v split tr (b i) (nativeUseLayerStage 0 i)
        (10-(nativeUseLayerStage 0 i : ℕ)) (x.1 i).2.1 =
      nativeUseClearResourceTail v split tr (b i) 0 10 ((E x).1 i).2 :=
    (cvqcPrivate1_nativeUseBareInitialEquiv_local v split tr (b i) (nativeUseLayerStage 0 i) (nativeUseLayerStage_initial i) (x.1 i)).2
  have hX : L X = (fun i => ((E x).1 i).1,(E x).2) := Prod.ext (funext hWord) rfl
  unfold nativeUseLayerFutureTensor
  change (∏ i, _) * ψ X = _
  rw [← hX,Equiv.symm_apply_apply,mul_comm]
  exact congrArg (ψ X * ·) (Finset.prod_congr rfl fun i _ => hResource i)

/-- The original full physical entry pad applied to the on-demand
bare carrier acts exactly by the original working pad plus the
separate placed original selected resource columns. -/
theorem nativeUseLayerOriginalPadMatrix_futureTensor {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerBareRegister v 0 Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let L := nativeUseBareInitialEquiv v Ref
    let a (i : Fin 14) := ((E x).1 i).1
    let c (i : Fin 14) := ((E x).1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ nativeUseLayerFutureTensor v split tr b 0 ψ) x =
      (nativeUseInitialWorkingPadMatrix π p *ᵥ (fun u => ψ (L.symm (u,(E x).2)))) a *
        ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (c i) := by
  intro E L a c
  have h := funext (nativeUseLayerFutureTensor_initial v split tr b ψ)
  rw [h]
  exact nativeUseLayerOriginalPadMatrix_initial_arbitrary v split tr π p b (fun u r => ψ (L.symm (u,r))) x

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderArbitraryRetire


set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate2_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate2_Width v)
private abbrev cvqcPrivate2_InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev cvqcPrivate2_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The exact final original Bell row for a retained arbitrary clear
amplitude and that row's chronological original Pauli history. -/
noncomputable def originalDecoderLiteralClearRow {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → cvqcPrivate2_Word v × cvqcPrivate2_Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate2_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate2_Word v) := path.accept i
    FutureUseOutcomes m w test 0 11 → OriginalDecoderPadReference v R → ℂ := by
  intro m path w test y
  exact measureRawPairs v 11 φ
    (fun j => originalDecoderClearBell π (nativePacketAbsoluteOutcomes w test 11 y j+(q j).1))

/-- The original guarded eleven-Bell density is the sum over its
actual distinct accepted clear row amplitudes. -/
theorem originalDecoderLiteralClearDensity_rows {v ambient : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → cvqcPrivate2_Word v × cvqcPrivate2_Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate2_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate2_Word v) := path.accept i
    originalDecoderLiteralClearDensity π cap F decoded q φ G =
      ∑ y : FutureUseOutcomes m w test 0 11, amplitudeDensity (G *ᵥ originalDecoderLiteralClearRow π cap F decoded q φ y) := by
  intro m path w test
  unfold originalDecoderLiteralClearDensity
  apply Finset.sum_congr rfl
  intro y _
  let ξ (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) :=
    φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  refine congrArg (fun t => amplitudeDensity (G *ᵥ t)) ?_
  funext r
  exact originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w test q y ξ
    ((originalDecoderFinalBasis v (OriginalDecoderPadReference v R)).symm r)

attribute [local irreducible] originalDecoderActiveBasis originalDecoderRetainedPad originalDecoderFinalActivePadTape
  originalDecoderLiteralClearDensity originalDecoderReceiverFrame originalDecoderLiteralClearRow

/-- After any original fixed Bell history and arbitrary coherent input,
average exactly the original retired key fiber at fixed live keys. The
external ciphertext index is the retired native report, while the
internal clear index retains each distinct accepted read row. -/
theorem originalDecoderLiteralClearDensity_inactiveAverage {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → cvqcPrivate2_Word v × cvqcPrivate2_Word v) (k : RegisterKeys v 3)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate2_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate2_Word v) := path.accept i
    let U (r : cvqcPrivate2_InactiveKeys v) := originalDecoderRetainedPad π ((originalDecoderFinalActivePadTape π decoded).symm (r,k))
      (1 : Matrix R R ℂ)
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ (y : FutureUseOutcomes m w test 0 11) :=
      amplitudeDensity (Tᴴ *ᵥ originalDecoderLiteralClearRow π cap F decoded q φ y)
    let σ (y : FutureUseOutcomes m w test 0 11) := P * traceExtracted ((ρ y).submatrix A.symm A.symm) * Pᴴ
    let H (a : cvqcPrivate2_InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) a
    (Fintype.card (cvqcPrivate2_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate2_InactiveKeys v,
      originalDecoderLiteralClearDensity π cap F decoded q φ (G*U r) =
        ∑ y : FutureUseOutcomes m w test 0 11, ∑ a : cvqcPrivate2_InactiveReports v, H a * σ y * (H a)ᴴ := by
  intro m path w test U A T P ρ σ H
  let Y := FutureUseOutcomes m w test 0 11
  let X (r : cvqcPrivate2_InactiveKeys v) (y : Y) :=
    amplitudeDensity ((G*U r) *ᵥ originalDecoderLiteralClearRow π cap F decoded q φ y)
  have hRows (r : cvqcPrivate2_InactiveKeys v) : originalDecoderLiteralClearDensity π cap F decoded q φ (G*U r) =
      ∑ y : Y, X r y := originalDecoderLiteralClearDensity_rows π cap F decoded q φ (G*U r)
  simp only [hRows]
  rw [Finset.sum_comm,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact originalDecoderArbitraryColumn_inactiveAverage π decoded k
    (originalDecoderLiteralClearRow π cap F decoded q φ y) G

/-- The exact coherent amplitude on the original live magic triple
for one clear retired basis component and one accepted decoder row. -/
noncomputable def originalDecoderRetiredClearColumn {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (decoded : Fin 11 → BellLabel) (ψ : OriginalDecoderPadReference v R → ℂ)
    (r : cvqcPrivate2_InactiveReports v) (x : RegisterBasis v 3 × R) : ℂ :=
  ((originalDecoderReceiverFrame (R := R) decoded)ᴴ *ᵥ ψ) ((originalDecoderActiveBasis v R).symm (r,x))

/-- The inner retirement index is the clear retired word. Summing it
keeps all ket-bra coordinates of the original live triple and reference. -/
theorem originalDecoderRetiredClearColumn_marginal {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (ψ : OriginalDecoderPadReference v R → ℂ) :
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ := amplitudeDensity (Tᴴ *ᵥ ψ)
    P * traceExtracted (ρ.submatrix A.symm A.symm) * Pᴴ =
      ∑ r : cvqcPrivate2_InactiveReports v, amplitudeDensity (P *ᵥ originalDecoderRetiredClearColumn decoded ψ r) := by
  intro A T P ρ
  have hTrace : traceExtracted (ρ.submatrix A.symm A.symm) =
      ∑ r : cvqcPrivate2_InactiveReports v, amplitudeDensity (originalDecoderRetiredClearColumn decoded ψ r) := by
    ext x y
    simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
      amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,ρ,originalDecoderRetiredClearColumn]
    rfl
  rw [hTrace,Matrix.mul_sum,Matrix.sum_mul]
  simp only [syndromeDecoderDensity_mulVec]

end QSampVerif.TriorthogonalCCZ

end


