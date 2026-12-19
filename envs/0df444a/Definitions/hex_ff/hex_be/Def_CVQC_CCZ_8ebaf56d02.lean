-- Prove2me | Definitions.hex_ff.hex_be.Def_CVQC_CCZ_8ebaf56d02
-- name    : CVQC_CCZ_8ebaf56d02
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:26:07.011666+00:00
-- url     : https://prove2.me/theorems/ffbebdbe-2c4b-5225-8541-d387aa1ede76
-- title:
--   CCZ Native Original Physical Frontier Charge
-- statement:
--   - **CCZ Native Original Physical Frontier Charge.** The actual original accepted Bell refinement mass, after both original retirement averages and the independent retained key, is bounded by the arbitrary local clear mass times its exact physical ciphertext reference. The original use reply remains fixed.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPhysicalFrontierCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalFrontierCharge.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPhysicalFrontierCharge.lean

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

import Definitions.hex_14.hex_3b.Def_CVQC_CCZ_7a2b883b22
import Definitions.hex_3e.hex_d3.Def_CVQC_CCZ_c7f45b72ea
import Definitions.hex_29.hex_d4.Def_CVQC_CCZ_1b746fc26d



set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8700
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev Lower := SyndromeRetiredBank
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem parentDensity_trace {A : Type*} [Fintype A] (x : A → ℂ) :
    (amplitudeDensity x).trace.re = nativePlainMass x := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

private theorem realMean_sum {I J : Type*} [Fintype I] (s : Finset J) (a : ℝ) (f : I → J → ℝ) :
    a * (∑ i, ∑ j ∈ s, f i j) = ∑ j ∈ s, a * ∑ i, f i j := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- The actual original accepted Bell refinement mass, after both
original retirement averages and the independent retained key, is
bounded by the arbitrary local clear mass times its exact physical
ciphertext reference. The original use reply remains fixed. -/
theorem originalNodeRetiredBellRefinementMass_arbitrary_le {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (syn : SyndromeRegisters (Pad (Positions v)))
    (d : OriginalDecoderPauliTape v) (records : Fin 14 → UseBankReports v)
    (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (hQ : Q * ((1 : Matrix (Old v) (Old v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr records)) = Q)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (c : P.Passive node member → ℂ) :
    let K (i : Inactive v) (l : Lower v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let Ω := liveReference (RegisterBasis v 3) (amplitudeDensity c)
    P.originalNodeRetiredBellRefinementMass node member split tr π cap F raw q syn d
      (P.originalNodeClearWorkingInput node member (fun u r => ψ u*c r)) Q ≤
      nativePlainMass ψ * (∑ i : Inactive v, ∑ l : Lower v, refMass Ω (K i l)) := by
  intro K Ω
  let A := P.originalNodeRetiredParentChart node member split tr
  let shift := (nativeOriginalSyndromeMaskEquiv v syn).1
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let ξ := P.originalNodeClearWorkingInput node member (fun u r => ψ u*c r)
  let D (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
    P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
  let φ (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) (s : SynWord v) :=
    P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (s+shift) (D b y))
  let term (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) (s : SynWord v)
      (decoded : Fin 11 → BellLabel) (z : OriginalDecoderLabelOutcomes π cap F decoded)
      (i j : Inactive v) (l t : Lower v) (k : RegisterKeys v 3) :=
    let row := P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y (s+shift) decoded d z ψ c
    nativePlainMass (K i l *ᵥ (fun a =>
      P.originalNodeDoubleRetiredClearColumn node member π decoded k row j t (A.symm (a,records))))
  have hCell (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) (s : SynWord v)
      (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3) :
      (P.originalNodeRetiredBellCell node member π cap F decoded d k (φ b y s) Q).trace.re =
        ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, ∑ i : Inactive v, ∑ l : Lower v,
          ∑ j : Inactive v, ∑ t : Lower v, term b y s decoded z i j l t k := by
    unfold originalNodeRetiredBellCell
    simp only [Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro z _
    let row := P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y (s+shift) decoded d z ψ c
    have hDyads := P.originalNodeArbitraryRetiredParent_density node member split tr records Q hQ π decoded k row
    dsimp only at hDyads
    have hTrace := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re) hDyads
    simp only [Matrix.trace_sum,Complex.re_sum,parentDensity_trace] at hTrace
    exact hTrace
  let f (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
    ∑ decoded : Fin 11 → BellLabel, (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ *
      ∑ k : RegisterKeys v 3, (P.originalNodeRetiredBellCell node member π cap F decoded d k (φ b y s) Q).trace.re
  change (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b, ∑ y, f s b y) ≤ _
  have hSwap : (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b, ∑ y, f s b y) =
      ∑ b, ∑ y, ∑ s ∈ nativeOriginalSyndromeAccept v π, f s b y := by
    calc
      _ = ∑ b, ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ y, f s b y := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hSwap]
  conv_lhs => simp only [f,hCell,realMean_sum]
  exact P.originalNodeArbitraryFrontierCharge_total_le node member split tr π cap F raw q shift d records Q ψ c

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


