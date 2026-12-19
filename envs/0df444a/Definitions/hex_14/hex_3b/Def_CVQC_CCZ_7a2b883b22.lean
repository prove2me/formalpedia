-- Prove2me | Definitions.hex_14.hex_3b.Def_CVQC_CCZ_7a2b883b22
-- name    : CVQC_CCZ_7a2b883b22
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:25:32.298523+00:00
-- url     : https://prove2.me/theorems/143bde09-c8dc-58c9-91fe-a8e722378b0b
-- title:
--   CCZ Native Original Arbitrary Frontier Charge
-- statement:
--   - **CCZ Native Original Arbitrary Frontier Charge.** For one complete original compatible Bell word, both original ciphertext retirements charge the squared weight of each exact clear retained parent times the same reference after the original live key average. All fourteen original inputs can be arbitrary.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalArbitraryFrontierCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryFrontierCharge.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryFrontierCharge.lean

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

import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd
import Definitions.hex_02.hex_a8.Def_CVQC_CCZ_676e89a337
import Definitions.hex_b7.hex_a1.Def_CVQC_CCZ_5d649bde68



set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev N := 14*10
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev Lower := SyndromeRetiredBank
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem weightedParents_mass {I L J T : Type*} [Fintype I] [Fintype L] [Fintype J] [Fintype T]
    (a : J → T → ℝ) (b : I → L → ℝ) :
    (∑ i, ∑ l, ∑ j, ∑ t, a j t * b i l) = (∑ j, ∑ t, a j t) * (∑ i, ∑ l, b i l) := by
  simp only [← Finset.sum_mul,← Finset.mul_sum]

/-- For one complete original compatible Bell word, both original
ciphertext retirements charge the squared weight of each exact clear
retained parent times the same reference after the original live key
average. All fourteen original inputs can be arbitrary. -/
theorem originalNodeArbitraryFrontierCharge_at {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : Mask v) (y : Outcomes v split tr π raw b) (s : SynWord v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (z : OriginalDecoderLabelOutcomes π cap F decoded)
    (records : Fin 14 → UseBankReports v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (c : P.Passive node member → ℂ) :
    let A := P.originalNodeRetiredParentChart node member split tr
    let row := P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y s decoded d z ψ c
    let K (i : Inactive v) (l : Lower v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let p (j : Inactive v) (t : Lower v) := originalNodeArbitraryLocalParent split tr π cap F raw b q y s decoded d z ψ j t
    let Ω := liveReference (RegisterBasis v 3) (amplitudeDensity c)
    (∑ i : Inactive v, ∑ l : Lower v, ∑ j : Inactive v, ∑ t : Lower v,
      (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
        nativePlainMass (K i l *ᵥ (fun a =>
          P.originalNodeDoubleRetiredClearColumn node member π decoded k row j t (A.symm (a,records))))) =
    (∑ j : Inactive v, ∑ t : Lower v, nativePlainMass (p j t)) *
      ∑ i : Inactive v, ∑ l : Lower v, refMass Ω (K i l) := by
  intro A row K p Ω
  have hRow (j : Inactive v) (t : Lower v) (k : RegisterKeys v 3) :
      (fun a : RegisterBasis v 3 × P.Passive node member =>
        P.originalNodeDoubleRetiredClearColumn node member π decoded k row j t (A.symm (a,records))) =
      fun a => (packetBankPadMatrix π k *ᵥ p j t) a.1 * c a.2 := by
    funext a
    have h := P.originalNodeArbitraryDoubleRetired_factor node member split tr π cap F raw b q y s decoded d z ψ c
      k j t (A.symm (a,records))
    dsimp only at h
    have hParent : (A.symm (a,records)).1 = a.1 := rfl
    have hPassive : (P.originalNodeParentReferenceEquiv node member split tr (A.symm (a,records)).2).2 = a.2 :=
      congrArg Prod.snd ((P.originalNodeParentReferenceEquiv node member split tr).apply_symm_apply (records,a.2))
    exact h.trans (by rw [hParent,hPassive])
  simp only [hRow,originalRetainedParentPad_weight]
  exact weightedParents_mass (fun j t => nativePlainMass (p j t)) (fun i l => refMass Ω (K i l))

/-- For a fixed complete original ciphertext history, all admissible
clear refinements and both original retirements charge at most the
arbitrary incoming clear child mass times the carried reference. -/
theorem originalNodeArbitraryFrontierCharge_total_le {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (q : Mask v) (shift : SynWord v)
    (d : OriginalDecoderPauliTape v) (records : Fin 14 → UseBankReports v) (Q : Matrix (Qubits n) (P.Ret node member) ℂ)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (c : P.Passive node member → ℂ) :
    let A := P.originalNodeRetiredParentChart node member split tr
    let K (i : Inactive v) (l : Lower v) := P.originalNodeFrontierBellOuter node member split tr records Q i l
    let Ω := liveReference (RegisterBasis v 3) (amplitudeDensity c)
    (∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b, ∑ s ∈ nativeOriginalSyndromeAccept v π,
      ∑ decoded : Fin 11 → BellLabel, ∑ z : OriginalDecoderLabelOutcomes π cap F decoded,
        let row := P.originalNodeFrontierClearBellRow node member split tr π cap F raw b q y (s+shift) decoded d z ψ c
        ∑ i : Inactive v, ∑ l : Lower v, ∑ j : Inactive v, ∑ t : Lower v,
          (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
            nativePlainMass (K i l *ᵥ (fun a =>
              P.originalNodeDoubleRetiredClearColumn node member π decoded k row j t (A.symm (a,records))))) ≤
      nativePlainMass ψ * (∑ i : Inactive v, ∑ l : Lower v, refMass Ω (K i l)) := by
  intro A K Ω
  let weight (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) (s : SynWord v)
      (decoded : Fin 11 → BellLabel) (z : OriginalDecoderLabelOutcomes π cap F decoded) :=
    ∑ j : Inactive v, ∑ t : Lower v, nativePlainMass
      (originalNodeArbitraryLocalParent split tr π cap F raw b q y (s+shift) decoded d z ψ j t)
  let charge := ∑ i : Inactive v, ∑ l : Lower v, refMass Ω (K i l)
  refine le_trans (le_of_eq (b := ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
    ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ decoded : Fin 11 → BellLabel,
      ∑ z : OriginalDecoderLabelOutcomes π cap F decoded, weight b y s decoded z * charge) ?_) ?_
  · apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro decoded _
    apply Finset.sum_congr rfl
    intro z _
    exact P.originalNodeArbitraryFrontierCharge_at node member split tr π cap F raw b q y (s+shift)
      decoded d z records Q ψ c
  simp only [← Finset.sum_mul]
  have hΩ : Ω.PosSemidef := liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star c)
  have hNonneg : 0 ≤ ∑ i : Inactive v, ∑ l : Lower v, refMass Ω (K i l) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      (Complex.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same (K i l)).trace_nonneg).1
  apply mul_le_mul_of_nonneg_right _ hNonneg
  rw [← originalNodeBareWorkingColumn_weight (v := v) ψ]
  exact originalNodeArbitraryLocalParent_totalMass_le split tr π cap F raw q shift d ψ

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


