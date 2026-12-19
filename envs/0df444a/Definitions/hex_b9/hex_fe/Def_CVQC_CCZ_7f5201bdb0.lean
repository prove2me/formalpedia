-- Prove2me | Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0
-- name    : CVQC_CCZ_7f5201bdb0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:32:25.578584+00:00
-- url     : https://prove2.me/theorems/b9fec5af-446a-5f32-ac74-f4944d0a075a
-- title:
--   CCZ Native Original Decoder Active Pads
-- statement:
--   - **CCZ Native Original Decoder Active Pads.** The terminal output chart in the original forty-two decoded data coordinates and the same unchanged external reference.
--   - **CCZ Native Original Decoder Terminal Placement.** Retained decoder chart at the literal terminal physical placement. The original eleven receivers replace exactly the consumed old data packets, and all other data packets occupy their original positions.
--   - **CCZ Native Original Node Pauli Tape.** The original terminal data keys of the fourteen uses, moved into the actual row-major outer syndrome chart.
--   - **CCZ Native Original Decoder Active External.** Selecting an outer retired basis row commutes with any operator on the untouched factor.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderActivePads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderActivePads.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderTerminalPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderTerminalPlacement.lean), [Lem_QSampVerif_CCZNativeOriginalNodePauliTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePauliTape.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderActiveExternal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderActiveExternal.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderActivePads.lean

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
import Definitions.hex_6f.hex_ee.Def_CVQC_CCZ_3a60d11e9a
import Definitions.hex_fe.hex_71.Def_CVQC_CCZ_ac59585a1c
import Definitions.hex_ad.hex_67.Def_CVQC_TargetCircuit_5e4c13b5b8
import Definitions.hex_17.hex_3f.Def_CVQC_CCZ_da06bf9690
import Definitions.hex_69.hex_a7.Def_CVQC_CCZ_81df84e946
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_13.hex_d2.Def_CVQC_CCZ_f83893c53d
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActivePads


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection CCZGlobalPreparationLayout Distillation
open scoped Classical Matrix Kronecker

private noncomputable def cvqcPrivate1_originalDecoderWorkingSlots : OriginalDecoderRetainedPacket ≃ Fin 42 :=
  (Equiv.sumComm _ _).trans (selectedBankSplit originalDecoderDataSlots)

/-- The terminal output chart in the original forty-two decoded
data coordinates and the same unchanged external reference. -/
noncomputable def originalDecoderWorkingOutputEquiv (v : ℕ) (Ref : Type*) :
    OriginalDecoderPadReference v Ref ≃ RegisterBasis v 42 × Ref :=
  (originalDecoderRetainedReportEquiv v Ref).trans
    ((Equiv.arrowCongr cvqcPrivate1_originalDecoderWorkingSlots (Equiv.refl (Report v))).prodCongr (Equiv.refl Ref))

theorem originalDecoderWorkingOutputEquiv_apply {v : ℕ} {Ref : Type*} (x : OriginalDecoderPadReference v Ref) :
    originalDecoderWorkingOutputEquiv v Ref x = (originalDecoderWorkingOutput x,x.2.2) := by
  refine Prod.ext ?_ ?_
  · funext j
    obtain ⟨j,rfl⟩ := cvqcPrivate1_originalDecoderWorkingSlots.surjective j
    change (originalDecoderRetainedReportEquiv v Ref x).1
      (cvqcPrivate1_originalDecoderWorkingSlots.symm (cvqcPrivate1_originalDecoderWorkingSlots j)) = _
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl t => exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
    | inr t => exact (selectedRegister_symm_used originalDecoderDataSlots _ _ t).symm
  · rfl

/-- Transfer the decoded logical byproducts to their original
receiver pads before splitting the final active triple. -/
noncomputable def originalDecoderFinalOutsidePads {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) : OriginalDecoderOutsidePads v :=
  (o.1,fun j => absorbLogicalFrame π (o.2 j) (b j).1 (b j).2)

/-- The exact original terminal slots of the first magic triple. A
data slot consumed by a Bell read is replaced by its original receiver. -/
noncomputable def originalDecoderActiveSlot : Fin 3 ↪ OriginalDecoderRetainedPacket :=
  firstCandidateAddress.trans cvqcPrivate1_originalDecoderWorkingSlots.symm.toEmbedding

abbrev OriginalDecoderInactiveSlot :=
  {j : OriginalDecoderRetainedPacket // j ∉ Set.range originalDecoderActiveSlot}

private noncomputable def cvqcPrivate1_originalDecoderRetainedSlots :
    OriginalDecoderInactiveSlot ⊕ Fin 3 ≃ OriginalDecoderRetainedPacket :=
  (Equiv.sumComm _ _).trans
    (((Equiv.ofInjective originalDecoderActiveSlot originalDecoderActiveSlot.injective).sumCongr
      (Equiv.refl _)).trans (Equiv.sumCompl (Set.range originalDecoderActiveSlot)))

private theorem cvqcPrivate1_originalDecoderRetainedSlots_active (j : Fin 3) :
    cvqcPrivate1_originalDecoderRetainedSlots (.inr j) = originalDecoderActiveSlot j := rfl

private noncomputable def cvqcPrivate1_originalDecoderSplitSlots (A : Type*) :
    (OriginalDecoderRetainedPacket → A) ≃ (OriginalDecoderInactiveSlot → A) × (Fin 3 → A) :=
  (Equiv.arrowCongr cvqcPrivate1_originalDecoderRetainedSlots.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- The exact independent retired pad variables and the original live
pad on the first selected magic triple. -/
noncomputable def originalDecoderActivePadTape (v : ℕ) :
    OriginalDecoderOutsidePads v ≃ (OriginalDecoderInactiveSlot → Pad (Positions v)) × RegisterKeys v 3 :=
  (originalDecoderRetainedKeyEquiv v).trans (cvqcPrivate1_originalDecoderSplitSlots (Pad (Positions v)))

/-- Rechart the actual retained decoder bank with the three first
magic packets kept as the live subsystem. -/
noncomputable def originalDecoderActiveBasis (v : ℕ) (Ref : Type*) :
    OriginalDecoderPadReference v Ref ≃ (OriginalDecoderInactiveSlot → Report v) × (RegisterBasis v 3 × Ref) :=
  (originalDecoderRetainedReportEquiv v Ref).trans
    (((cvqcPrivate1_originalDecoderSplitSlots (Report v)).prodCongr (Equiv.refl Ref)).trans (Equiv.prodAssoc _ _ _))

/-- The original retained-row chart keeps an external operator in
the reference while separating the three live magic packets. -/
theorem originalDecoderActiveBasis_externalReference {R : Type*} [DecidableEq R]
    (v : ℕ) (Ω : Matrix R R ℂ) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) _ ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    U.submatrix E.symm E.symm =
      (1 : Matrix (OriginalDecoderInactiveSlot → Report v) _ ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) := by
  intro E U
  let B := (Equiv.sumArrowEquivProdArrow OriginalDecoderOutsideData (Fin 11) (Report v)).symm.trans
    (cvqcPrivate1_originalDecoderSplitSlots (Report v))
  have hE (x : (OriginalDecoderInactiveSlot → Report v) × RegisterBasis v 3 × R) :
      E.symm x = ((B.symm (x.1,x.2.1)).1,(B.symm (x.1,x.2.1)).2,x.2.2) := rfl
  ext x y
  simp only [U,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hE,Matrix.one_apply]
  let a := B.symm (x.1,x.2.1)
  let b := B.symm (y.1,y.2.1)
  have h : (a.1 = b.1 ∧ a.2 = b.2) ↔ x.1 = y.1 ∧ x.2.1 = y.2.1 :=
    Prod.ext_iff.symm.trans (B.symm.injective.eq_iff.trans Prod.ext_iff)
  change (if a.1 = b.1 then 1 else 0) * ((if a.2 = b.2 then 1 else 0) * Ω x.2.2 y.2.2) =
    (if x.1 = y.1 then 1 else 0) * ((if x.2.1 = y.2.1 then 1 else 0) * Ω x.2.2 y.2.2)
  by_cases hxy : x.1 = y.1 ∧ x.2.1 = y.2.1
  · obtain ⟨h₁,h₂⟩ := h.mpr hxy
    simp only [hxy.1,hxy.2,h₁,h₂,if_true,one_mul]
  · have hab := fun z : a.1 = b.1 ∧ a.2 = b.2 => hxy (h.mp z)
    have h₁ : (if a.1 = b.1 then 1 else 0) * ((if a.2 = b.2 then 1 else 0) * Ω x.2.2 y.2.2) = 0 := by
      by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;> simp_all
    have h₂ : (if x.1 = y.1 then 1 else 0) * ((if x.2.1 = y.2.1 then 1 else 0) * Ω x.2.2 y.2.2) = 0 := by
      by_cases hx : x.1 = y.1 <;> by_cases hy : x.2.1 = y.2.1 <;> simp_all
    exact h₁.trans h₂.symm

private noncomputable def cvqcPrivate1_originalDecoderFinalSlotKeyEquiv {v : ℕ}
    (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel) :
    (OriginalDecoderRetainedPacket → Pad (Positions v)) ≃ (OriginalDecoderRetainedPacket → Pad (Positions v)) :=
  Equiv.piCongrRight fun j => match j with
    | .inl _ => Equiv.refl _
    | .inr i => absorbLogicalFrameEquiv π (b i).1 (b i).2

/-- Reindex the original retained keys into their final decoded book,
using an independent frame translation at each original receiver. -/
noncomputable def originalDecoderFinalActivePadTape {v : ℕ}
    (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel) :
    OriginalDecoderOutsidePads v ≃ (OriginalDecoderInactiveSlot → Pad (Positions v)) × RegisterKeys v 3 :=
  (originalDecoderRetainedKeyEquiv v).trans
    ((cvqcPrivate1_originalDecoderFinalSlotKeyEquiv π b).trans (cvqcPrivate1_originalDecoderSplitSlots _))

theorem originalDecoderActivePadTape_final {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    originalDecoderActivePadTape v (originalDecoderFinalOutsidePads π o b) =
      originalDecoderFinalActivePadTape π b o := by
  have h : originalDecoderRetainedKeyEquiv v (originalDecoderFinalOutsidePads π o b) =
      cvqcPrivate1_originalDecoderFinalSlotKeyEquiv π b (originalDecoderRetainedKeyEquiv v o) := by
    funext j
    cases j <;> rfl
  simpa only [originalDecoderActivePadTape,originalDecoderFinalActivePadTape,Equiv.trans_apply] using
    congrArg (cvqcPrivate1_originalDecoderSplitSlots (Pad (Positions v))) h

theorem originalDecoderFinalOutsidePads_keys {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    originalDecoderRetainedKeyEquiv v (originalDecoderFinalOutsidePads π o b) ∘ cvqcPrivate1_originalDecoderWorkingSlots.symm =
      originalDecoderFinalKeys π o b := by
  funext j
  obtain ⟨j,rfl⟩ := cvqcPrivate1_originalDecoderWorkingSlots.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  cases j with
  | inl t => exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
  | inr t =>
    change absorbLogicalFrame π (o.2 t) (b t).1 (b t).2 =
      originalDecoderFinalKeys π o b (decoderHData t)
    exact (selectedRegister_symm_used originalDecoderDataSlots
      (fun j => absorbLogicalFrame π (o.2 j) (b j).1 (b j).2) o.1 t).symm

private theorem cvqcPrivate1_decoderPacketPad_reindex {A B : Type*} [Fintype A] [Fintype B] {v : ℕ}
    (e : A ≃ B) (π : Equiv.Perm (Positions v)) (k : A → Pad (Positions v)) :
    (packetBankPadMatrix π k).submatrix (· ∘ e) (· ∘ e) = packetBankPadMatrix π (k ∘ e.symm) := by
  ext a b
  let target (j : B) := rawZIndex π (k (e.symm j)) (a j)
  let phase (j : B) := PauliBinary.sign ((k (e.symm j)).z ⬝ᵥ (a j+(k (e.symm j)).x))
  have hp : (b ∘ e = fun j => rawZIndex π (k j) ((a ∘ e) j)) ↔ b = target := by
    constructor
    · intro h
      funext j
      have hj := congrFun h (e.symm j)
      simpa only [Function.comp_apply,Equiv.apply_symm_apply,target] using hj
    · intro h
      funext j
      have hj := congrFun h (e j)
      simpa only [Function.comp_apply,Equiv.symm_apply_apply,target] using hj
  simp only [Matrix.submatrix_apply,packetBankPadMatrix,Matrix.of_apply,hp]
  apply congrArg (fun c => if b = target then c else 0)
  have h := e.prod_comp phase
  simpa only [Function.comp_apply,Equiv.symm_apply_apply,phase] using h

/-- After the original Bell frames are absorbed, the updated retained
pad is the original full decoded data pad in the forty-two working
coordinates. The arbitrary external operator stays fixed. -/
theorem originalDecoderFinalOutsidePads_matrix {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel)
    (T : Matrix Ref Ref ℂ) :
    let E := originalDecoderWorkingOutputEquiv v Ref
    let k := originalDecoderFinalKeys π o b
    originalDecoderRetainedPad π (originalDecoderFinalOutsidePads π o b) T =
      (packetBankPadMatrix π k ⊗ₖ T).submatrix E E := by
  intro E k
  let o' := originalDecoderFinalOutsidePads π o b
  let A := originalDecoderRetainedReportEquiv v Ref
  let S := cvqcPrivate1_originalDecoderWorkingSlots
  let W := originalDecoderRetainedKeyEquiv v o'
  have hW : W ∘ S.symm = k := originalDecoderFinalOutsidePads_keys π o b
  rw [originalDecoderRetainedPad_packetBank,← hW,← cvqcPrivate1_decoderPacketPad_reindex S π W]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  have h (x : OriginalDecoderPadReference v Ref) : (E x).1 ∘ S = (A x).1 := by
    funext j
    change (A x).1 (S.symm (S j)) = (A x).1 j
    rw [Equiv.symm_apply_apply]
  rw [h x,h y]
  rfl

theorem originalDecoderFinalActivePadTape_key {v : ℕ} (π : Equiv.Perm (Positions v))
    (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    (originalDecoderFinalActivePadTape π b o).2 = originalDecoderFinalKeys π o b ∘ firstCandidateAddress := by
  let e := cvqcPrivate1_originalDecoderWorkingSlots
  let k := cvqcPrivate1_originalDecoderFinalSlotKeyEquiv π b (originalDecoderRetainedKeyEquiv v o)
  have h (j : Fin 42) : k (e.symm j) = originalDecoderFinalKeys π o b j := by
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl t =>
      exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
    | inr t =>
      change absorbLogicalFrame π (o.2 t) (b t).1 (b t).2 =
        originalDecoderFinalKeys π o b (decoderHData t)
      exact (selectedRegister_symm_used originalDecoderDataSlots
        (fun j => absorbLogicalFrame π (o.2 j) (b j).1 (b j).2) o.1 t).symm
  exact funext (fun j => h (firstCandidateAddress j))

theorem originalDecoderActiveBasis_report {v : ℕ} {Ref : Type*} (x : OriginalDecoderPadReference v Ref) :
    (originalDecoderActiveBasis v Ref x).2.1 = originalDecoderWorkingOutput x ∘ firstCandidateAddress := by
  let e := cvqcPrivate1_originalDecoderWorkingSlots
  let k := (originalDecoderRetainedReportEquiv v Ref x).1
  have h (j : Fin 42) : k (e.symm j) = originalDecoderWorkingOutput x j := by
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl t => exact (selectedRegister_symm_unused originalDecoderDataSlots _ _ t).symm
    | inr t => exact (selectedRegister_symm_used originalDecoderDataSlots _ _ t).symm
  exact funext (fun j => h (firstCandidateAddress j))

/-- The retired physical decoder slots are exactly the other
thirty-nine coordinates in the decoded working register. -/
noncomputable def originalDecoderInactiveWorkingEquiv :
    OriginalDecoderInactiveSlot ≃ OutsideSelection firstCandidateAddress :=
  cvqcPrivate1_originalDecoderWorkingSlots.subtypeEquiv (fun j => not_congr (by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(cvqcPrivate1_originalDecoderWorkingSlots.apply_symm_apply (firstCandidateAddress i)).symm.trans
        (congrArg cvqcPrivate1_originalDecoderWorkingSlots hi)⟩
    · rintro ⟨i,hi⟩
      refine ⟨i,?_⟩
      change cvqcPrivate1_originalDecoderWorkingSlots.symm (firstCandidateAddress i) = j
      rw [hi,Equiv.symm_apply_apply]))

theorem originalDecoderActiveBasis_inactive {v : ℕ} {Ref : Type*} (x : OriginalDecoderPadReference v Ref) :
    (originalDecoderActiveBasis v Ref x).1 ∘ originalDecoderInactiveWorkingEquiv.symm =
      (selectedRegister firstCandidateAddress (Report v) (originalDecoderWorkingOutput x)).2 := by
  funext j
  obtain ⟨j,rfl⟩ := originalDecoderInactiveWorkingEquiv.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  change (originalDecoderRetainedReportEquiv v Ref x).1 j.val =
    originalDecoderWorkingOutput x (cvqcPrivate1_originalDecoderWorkingSlots j.val)
  have h := congrArg Prod.fst (originalDecoderWorkingOutputEquiv_apply x)
  have hj := congrFun h (cvqcPrivate1_originalDecoderWorkingSlots j.val)
  change (originalDecoderRetainedReportEquiv v Ref x).1
    (cvqcPrivate1_originalDecoderWorkingSlots.symm (cvqcPrivate1_originalDecoderWorkingSlots j.val)) = _ at hj
  rwa [Equiv.symm_apply_apply] at hj

/-- The original physical retained keys act separately on the carried
inactive bank and the live magic triple, with its external operator
preserved exactly. -/
theorem originalDecoderRetainedPad_activeBasis {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ) :
    let E := originalDecoderActiveBasis v Ref
    let q := originalDecoderActivePadTape v o
    (originalDecoderRetainedPad π o T).submatrix E.symm E.symm =
      packetBankPadMatrix π q.1 ⊗ₖ (packetBankPadMatrix π q.2 ⊗ₖ T) := by
  intro E q
  let F := originalDecoderRetainedReportEquiv v Ref
  let k := originalDecoderRetainedKeyEquiv v o
  let L := cvqcPrivate1_originalDecoderRetainedSlots
  rw [originalDecoderRetainedPad_packetBank]
  rw [Matrix.submatrix_submatrix]
  have hK : k ∘ L = Sum.elim q.1 q.2 := by
    funext t
    cases t <;> rfl
  have hBank := packetBankPadMatrix_relabel L π k
  rw [hK] at hBank
  have hSum := packetBankPadMatrix_sum π q.1 q.2
  dsimp only at hSum
  ext x y
  have h : F ∘ E.symm = fun x =>
      (((Equiv.sumArrowEquivProdArrow OriginalDecoderInactiveSlot (Fin 3) (Report v)).symm (x.1,x.2.1)) ∘ L.symm,x.2.2) := by
    funext z
    change F (F.symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  rw [h]
  let s := (Equiv.sumArrowEquivProdArrow OriginalDecoderInactiveSlot (Fin 3) (Report v)).symm
  have he := congrArg (fun M => M (s (x.1,x.2.1)) (s (y.1,y.2.1))) hBank
  have hs := congrArg (fun M => M (x.1,x.2.1) (y.1,y.2.1)) hSum
  change packetBankPadMatrix π k (s (x.1,x.2.1) ∘ L.symm) (s (y.1,y.2.1) ∘ L.symm) =
    packetBankPadMatrix π (Sum.elim q.1 q.2) (s (x.1,x.2.1)) (s (y.1,y.2.1)) at he
  change packetBankPadMatrix π k (s (x.1,x.2.1) ∘ L.symm) (s (y.1,y.2.1) ∘ L.symm) * T x.2.2 y.2.2 =
    packetBankPadMatrix π q.1 x.1 y.1 * (packetBankPadMatrix π q.2 x.2.1 y.2.1 * T x.2.2 y.2.2)
  rw [he]
  rw [show packetBankPadMatrix π (Sum.elim q.1 q.2) (s (x.1,x.2.1)) (s (y.1,y.2.1)) =
    packetBankPadMatrix π q.1 x.1 y.1 * packetBankPadMatrix π q.2 x.2.1 y.2.1 from hs,mul_assoc]

/-- Delete only the independent original inactive keys. The active
triple keeps exactly its original fixed pad, and the entire joint
active/external marginal is preserved through the discarded-bank twirl. -/
theorem originalDecoderInactivePads_average {v : ℕ} {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (p : RegisterKeys v 3)
    (ρ : Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ) :
    let E := originalDecoderActiveBasis v Ref
    let M := OriginalDecoderInactiveSlot → Pad (Positions v)
    let B := OriginalDecoderInactiveSlot → Report v
    let U (r : M) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,p)) (1 : Matrix Ref Ref ℂ)
    let S := (1 : Matrix B B ℂ) ⊗ₖ (packetBankPadMatrix π p ⊗ₖ (1 : Matrix Ref Ref ℂ))
    let trace := traceExtracted (ρ.submatrix E.symm E.symm)
    (Fintype.card M : ℂ)⁻¹ • (∑ r : M, U r * ρ * (U r)ᴴ) =
      (S * liveReference B trace * Sᴴ).submatrix E E := by
  intro E M B U S trace
  let A := RegisterBasis v 3 × Ref
  let R := (packetBankPadMatrix π p ⊗ₖ (1 : Matrix Ref Ref ℂ))
  let D (r : M) : Matrix (B × A) (B × A) ℂ := packetBankPadMatrix π r ⊗ₖ R
  let P (r : M) : Matrix (B × A) (B × A) ℂ := packetBankPadMatrix π r ⊗ₖ (1 : Matrix A A ℂ)
  let ρ' := ρ.submatrix E.symm E.symm
  have hU (r : M) : U r = (D r).submatrix E E := by
    have h := originalDecoderRetainedPad_activeBasis π ((originalDecoderActivePadTape v).symm (r,p)) (1 : Matrix Ref Ref ℂ)
    dsimp only at h
    rw [Equiv.apply_symm_apply] at h
    ext a b
    have he := congrArg (fun M => M (E a) (E b)) h
    change U r (E.symm (E a)) (E.symm (E b)) = (D r) (E a) (E b) at he
    simpa only [Equiv.symm_apply_apply,Matrix.submatrix_apply] using he
  simp only [hU]
  have hReindex := padConjugationAverage_reindex E (Equiv.refl M) D ρ
  dsimp only at hReindex
  refine hReindex.trans ?_
  apply congrArg (fun F : Matrix (B × A) (B × A) ℂ => F.submatrix E E)
  have hPoint (r : M) : D r = S * P r := by
    change _ = ((1 : Matrix B B ℂ) ⊗ₖ R) * (packetBankPadMatrix π r ⊗ₖ (1 : Matrix A A ℂ))
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  simp only [hPoint,Matrix.conjTranspose_mul]
  have hAverage : (Fintype.card M : ℂ)⁻¹ • ∑ r : M, P r * ρ' * (P r)ᴴ = liveReference B trace :=
    packetBankPadMatrix_indexed_average π ρ'
  conv_rhs => rw [← hAverage]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderTerminalPlacement


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical Matrix

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem cvqcPrivate2_decoderFinalPacket_receiver (g : Fin 11) :
    node.decoderWorkingPackets member 11 (decoderHData g) = .inr (node,CCZNodeAuxPacket.decoderH g 1) := by
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 11
    (finProdFinEquiv.symm (finProdFinEquiv (decoderHadamardWire g)))) = _
  rw [Equiv.symm_apply_apply]
  unfold CCZNodeAuxPacket.decoderPacketAfter
  have hi : decoderHadamards.idxOf (decoderHadamardWire g) = g.val :=
    decoderHadamards_nodup.idxOf_getElem g.val g.isLt
  have h : decoderHadamards.idxOf (decoderHadamardWire g) < (11 : Fin 12).val := hi ▸ g.isLt
  rw [dif_pos h]
  exact congrArg (fun j : Fin 11 => Sum.inr (node,CCZNodeAuxPacket.decoderH j 1)) (Fin.ext hi)

private theorem cvqcPrivate2_decoderFinalPacket_existing (j : OriginalDecoderOutsideData) :
    node.decoderWorkingPackets member 11 j.val = node.decoderWorkingPackets member 0 j.val := by
  let slot : Fin 3 × Fin 14 := finProdFinEquiv.symm j.val
  have hNo : ¬ decoderHadamards.idxOf slot < (11 : Fin 12).val := by
    intro h
    let g : Fin 11 := ⟨decoderHadamards.idxOf slot,h⟩
    have hg : decoderHadamardWire g = slot := List.getElem_idxOf (show decoderHadamards.idxOf slot < decoderHadamards.length from h)
    apply j.2
    let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
    have hSlot : E slot = j.val := by
      change E (E.symm j.val) = j.val
      exact E.apply_symm_apply j.val
    exact ⟨g,(congrArg E hg).trans hSlot⟩
  change Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 11 slot) =
    Sum.inr (node,CCZNodeAuxPacket.decoderPacketAfter (member node) 0 slot)
  rw [CCZNodeAuxPacket.decoderPacketAfter_zero]
  unfold CCZNodeAuxPacket.decoderPacketAfter
  rw [dif_neg hNo]

/-- Retained decoder chart at the literal terminal physical placement.
The original eleven receivers replace exactly the consumed old data
packets, and all other data packets occupy their original positions. -/
theorem originalDecoderWorkingOutput_physical (z : Qubits ambient) :
    let S := P.syndromePlace node member
    let a (j : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 j)
    let r := (ambientPacketBasis S z).2
    let x := P.originalDecoderFullInputBasis node member (a,r)
    originalDecoderWorkingOutput x.2 = P.decoderWorkingReport node member 11 z := by
  intro S a r x
  funext j
  by_cases h : j ∈ Set.range originalDecoderDataSlots
  · obtain ⟨g,rfl⟩ := h
    have hA : originalDecoderWorkingOutput x.2 (decoderHData g) = x.2.2.1 g :=
      selectedRegister_symm_used originalDecoderDataSlots _ _ g
    change originalDecoderWorkingOutput x.2 (decoderHData g) = P.decoderPacketReport z (node.decoderWorkingPackets member 11 (decoderHData g))
    rw [hA,cvqcPrivate2_decoderFinalPacket_receiver node member g]
    funext u
    have hP := P.originalDecoderRetainedBasis_secondFresh node member (P.originalDecoderSyndromeBasis node member (a,r)).2 g u
    change x.2.2.1 g u = packetBit (r (P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv u)).val) at hP
    rw [hP]
    let w := (P.originalDecoderSecondFreshPlace node member (g,finProdFinEquiv u)).val
    change packetBit ((ambientPacketBasis S z).2 w) = packetBit (z w.val)
    exact congrArg packetBit (ambientPacketBasis_unused S z w)
  · let w : OriginalDecoderOutsideData := ⟨j,h⟩
    have hA : originalDecoderWorkingOutput x.2 j = x.2.1 w :=
      selectedRegister_symm_unused originalDecoderDataSlots _ _ w
    change originalDecoderWorkingOutput x.2 j = P.decoderPacketReport z (node.decoderWorkingPackets member 11 w.val)
    rw [hA,cvqcPrivate2_decoderFinalPacket_existing node member w]
    rfl

/-- The three terminal magic packets in the original clean decoder row
are exactly the public members retained as inputs by the parent node. -/
theorem originalDecoderWorkingOutput_retained (z : Qubits ambient) (j : Fin 3) :
    let S := P.syndromePlace node member
    let a (i : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 i)
    let x := P.originalDecoderFullInputBasis node member (a,(ambientPacketBasis S z).2)
    originalDecoderWorkingOutput x.2 (firstCandidateAddress j) =
      P.decoderPacketReport z (node.retainedPacket member j) := by
  intro S a x
  have h := P.originalDecoderWorkingOutput_physical node member z
  dsimp only at h
  change originalDecoderWorkingOutput x.2 = _ at h
  rw [h]
  change P.decoderPacketReport z (node.decoderWorkingPackets member 11 (firstCandidateAddress j)) = _
  rw [node.decoderWorkingPackets_terminal]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodePauliTape


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate3_UseKeys (v : ℕ) := Fin 14 → OriginalUsePads v
private abbrev cvqcPrivate3_UseTape (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate3_UseLive (v : ℕ) := Fin 14 → Fin 3 → Report v × Report v
private abbrev cvqcPrivate3_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev cvqcPrivate3_SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev cvqcPrivate3_SynTape (v : ℕ) := NativeMeasuredWord (36*(3*7^v)) × NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate3_BellTape (v : ℕ) := FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11
private abbrev cvqcPrivate3_HKeys (v : ℕ) := CCZGlobalPreparationLayout.DecoderPairKeys v

/-- The original terminal data keys of the fourteen uses, moved into
the actual row-major outer syndrome chart. -/
def originalUseLiveSyndromeKeyEquiv (v : ℕ) : cvqcPrivate3_UseLive v ≃ RegisterKeys v 42 :=
  let E : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr E (padComponents (Positions v)))

theorem originalUseLiveSyndromeKeyEquiv_apply {v : ℕ} (p : cvqcPrivate3_UseLive v) :
    originalUseLiveSyndromeKeyEquiv v p = nativeUseLayerSyndromeKeys v p := by
  funext j
  let e : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective j
  change originalUseLiveSyndromeKeyEquiv v p (transversalAddress i r) = nativeUseLayerSyndromeKeys v p (transversalAddress i r)
  rw [nativeUseLayerSyndromeKeys_coordinate]
  change padComponents (Positions v) (p (e.symm (e (i,r))).1 (e.symm (e (i,r))).2) = _
  rw [Equiv.symm_apply_apply]

/-- The original surviving use pads and independently supplied check
pad keys are jointly the original input keys of the syndrome round. -/
def nodeSyndromeInputKeyEquiv (v : ℕ) : cvqcPrivate3_UseLive v × cvqcPrivate3_SynKeys v ≃ RegisterKeys v 78 :=
  ((originalUseLiveSyndromeKeyEquiv v).prodCongr (Equiv.prodComm _ _)).trans (syndromeRegisterBasis (Pad (Positions v))).symm

theorem nodeSyndromeInputKeyEquiv_apply {v : ℕ} (l : cvqcPrivate3_UseLive v) (p : cvqcPrivate3_SynKeys v) :
    nodeSyndromeInputKeyEquiv v (l,p) = interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v l) p := by
  change (syndromeRegisterBasis (Pad (Positions v))).symm (originalUseLiveSyndromeKeyEquiv v l,p.2,p.1) =
    (syndromeRegisterBasis (Pad (Positions v))).symm (nativeUseLayerSyndromeKeys v l,p.2,p.1)
  rw [originalUseLiveSyndromeKeyEquiv_apply]

/-- A single exact key disintegration across the original 140 use
reads, the physical syndrome read and the eleven decoder reads. The
lower bank and all original surviving decoder keys are retained. -/
noncomputable def originalNodePauliTapeEquiv {v : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) :
    cvqcPrivate3_UseKeys v × (cvqcPrivate3_SynKeys v × cvqcPrivate3_HKeys v) ≃
      cvqcPrivate3_UseTape v × (cvqcPrivate3_SynTape v × (cvqcPrivate3_BellTape v × (cvqcPrivate3_Lower v × OriginalDecoderOutsidePads v))) :=
  let E := nativeCCZOriginalLayerTapeEquiv π split tr b
  let W := nodeSyndromeInputKeyEquiv v
  let S := nativeOriginalSyndromePadTape v
  let B := originalDecoderInputPadTape v
  let a : (cvqcPrivate3_UseTape v × (cvqcPrivate3_UseLive v × cvqcPrivate3_Lower v)) × (cvqcPrivate3_SynKeys v × cvqcPrivate3_HKeys v) ≃
      cvqcPrivate3_UseTape v × ((cvqcPrivate3_UseLive v × cvqcPrivate3_SynKeys v) × (cvqcPrivate3_HKeys v × cvqcPrivate3_Lower v)) :=
    ⟨fun x => (x.1.1,((x.1.2.1,x.2.1),(x.2.2,x.1.2.2))),
      fun x => ((x.1,(x.2.1.1,x.2.2.2)),(x.2.1.2,x.2.2.1)),fun _ => rfl,fun _ => rfl⟩
  let c : (cvqcPrivate3_SynTape v × RegisterKeys v 42) × (cvqcPrivate3_HKeys v × cvqcPrivate3_Lower v) ≃
      cvqcPrivate3_SynTape v × ((RegisterKeys v 42 × cvqcPrivate3_HKeys v) × cvqcPrivate3_Lower v) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _).symm)
  let d : (cvqcPrivate3_BellTape v × OriginalDecoderOutsidePads v) × cvqcPrivate3_Lower v ≃
      cvqcPrivate3_BellTape v × (cvqcPrivate3_Lower v × OriginalDecoderOutsidePads v) :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))
  (E.prodCongr (Equiv.refl _)).trans
    (a.trans ((Equiv.refl _).prodCongr (((W.trans S).prodCongr (Equiv.refl _)).trans
      (c.trans ((Equiv.refl _).prodCongr ((B.prodCongr (Equiv.refl _)).trans d))))))

attribute [local irreducible] nativeOriginalSyndromePadTape originalDecoderInputPadTape nativeCCZOriginalLayerTapeEquiv

/-- Every component of the joint tape is the actual chronological
native use, syndrome, or decoder key table, with no resampling. -/
theorem originalNodePauliTapeEquiv_apply {v : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (p : cvqcPrivate3_UseKeys v) (s : cvqcPrivate3_SynKeys v) (h : cvqcPrivate3_HKeys v) :
    let u := nativeCCZOriginalLayerTapeEquiv π split tr b p
    let k := runSyndromeKeys (interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) s)
    let d := originalDecoderInputPadTape v (syndromeDataKeys k,h)
    originalNodePauliTapeEquiv π split tr b (p,s,h) =
      (u.1,nativeOriginalSyndromeMaskEquiv v (syndromeReportKeys k),d.1,u.2.2,d.2) := by
  intro u k d
  unfold originalNodePauliTapeEquiv
  change (u.1,(nativeOriginalSyndromePadTape v (nodeSyndromeInputKeyEquiv v (u.2.1,s))).1,
    (originalDecoderInputPadTape v ((nativeOriginalSyndromePadTape v (nodeSyndromeInputKeyEquiv v (u.2.1,s))).2,h)).1,
    u.2.2,(originalDecoderInputPadTape v ((nativeOriginalSyndromePadTape v (nodeSyndromeInputKeyEquiv v (u.2.1,s))).2,h)).2) = _
  rw [nodeSyndromeInputKeyEquiv_apply,nativeOriginalSyndromePadTape_apply]

attribute [local semireducible] nativeCCZOriginalLayerTapeEquiv

namespace CCZGlobalPreparationLayout

variable {v depth : ℕ}

/-- When the pad tape is filled from the actual original node roster,
the syndrome input is precisely the production verifier's node key
table after the chosen fourteen original invocations. -/
theorem originalNodePauliTape_syndromeKeys (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : Fin 14 → UseDecodedRecord) (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) :
    let p := originalNodeUsePads node member tr K child
    let u := nativeCCZOriginalLayerTapeEquiv π split tr b p
    interleaveSyndromeKeys (nativeUseLayerSyndromeKeys v u.2.1) (originalNodeCheckKeys K) =
      originalNodeSyndromeKeys node member split tr π K child b := by
  intro p u
  unfold originalNodeSyndromeKeys
  congr 1
  funext j
  let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  obtain ⟨⟨r,i⟩,rfl⟩ := E.surjective j
  have hu : u.2.1 = (originalUseSuffixPadEquiv split tr π b p).1 := rfl
  change nativeUseLayerSyndromeKeys v u.2.1 (transversalAddress i r) =
    nativeUseBoundaryWorkingKeys split tr π (p (E.symm (E (r,i))).2) (b (E.symm (E (r,i))).2)
      10 (E.symm (E (r,i))).1
  rw [Equiv.symm_apply_apply,nativeUseLayerSyndromeKeys_coordinate,hu,originalUseSuffixPadEquiv_retained_key]
  unfold nativeUseBoundaryWorkingKeys
  rw [nativeUseBoundaryKeys_last]
  have h : Fin.ofNat 6 r.val = r.castAdd 3 := Fin.ext (Nat.mod_eq_of_lt (by omega))
  rw [h]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderActiveExternal


set_option autoImplicit false
set_option maxHeartbeats 875000
set_option maxRecDepth 4400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms CCZInjection
open scoped Classical Matrix Kronecker

/-- Selecting an outer retired basis row commutes with any operator
on the untouched factor. -/
theorem discardedResourceResidual_rightReference {A R B : Type*}
    [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (G : Matrix B (A × R) ℂ) (a : A) (Ω : Matrix R R ℂ) :
    discardedResourceResidual (G * ((1 : Matrix A A ℂ) ⊗ₖ Ω)) a =
      discardedResourceResidual G a * Ω := by
  let I : Matrix (A × R) R ℂ := discardedBasisInclusion a
  let V := (1 : Matrix A A ℂ) ⊗ₖ Ω
  have hI : V * I = I * Ω := by
    ext ⟨b,r⟩ s
    calc
      _ = V (b,r) (a,s) := by
        rw [Matrix.mul_apply,Finset.sum_eq_single (a,s)]
        · simp [I,discardedBasisInclusion]
        · intro x _ hx
          have hx' : ¬ (x.1 = a ∧ x.2 = s) := fun h => hx (Prod.ext h.1 h.2)
          simp only [I,discardedBasisInclusion,Matrix.of_apply,if_neg hx',mul_zero]
        · simp
      _ = _ := by
        rw [Matrix.mul_apply,Finset.sum_eq_single r]
        · by_cases h : b = a <;> simp [V,I,discardedBasisInclusion,h]
        · intro t _ ht
          simp [I,discardedBasisInclusion,Ne.symm ht]
        · simp
  unfold discardedResourceResidual
  change _ • ((G * V) * I) = (_ • (G * I)) * Ω
  rw [Matrix.mul_assoc G V,hI,← Matrix.mul_assoc G I,Matrix.smul_mul]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

/-- A carried outside operator remains on the same physical external
coordinates after the original inactive decoder report is selected. -/
theorem originalDecoderActiveResidual_rightReference {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ)
    (r : OriginalDecoderInactiveSlot → Report v) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) _ ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ Ω)
    discardedResourceResidual ((G*U).submatrix id E.symm) r =
      discardedResourceResidual (G.submatrix id E.symm) r *
        ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) := by
  intro E U
  have hU := originalDecoderActiveBasis_externalReference v Ω
  dsimp only at hU
  have hMul : (G * U).submatrix id E.symm = (G.submatrix id E.symm) * (U.submatrix E.symm E.symm) :=
    (Matrix.submatrix_mul_equiv G U id E.symm E.symm).symm
  rw [hMul,hU]
  exact discardedResourceResidual_rightReference (G.submatrix id E.symm) r _

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOuterEnsemble


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate5_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

private theorem cvqcPrivate5_liveReference_conjugate {A R : Type*}
    [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (W : Matrix R R ℂ) (ρ : Matrix R R ℂ) :
    (1 ⊗ₖ W : Matrix (A × R) (A × R) ℂ) * liveReference A ρ * (1 ⊗ₖ W)ᴴ =
      liveReference A (W * ρ * Wᴴ) := by
  unfold liveReference
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

private theorem cvqcPrivate5_outerConjugation_reindex {A R O : Type*} [Fintype A] [Fintype R]
    (E : A ≃ R) (G : Matrix O A ℂ) (Y : Matrix R R ℂ) :
    G * Y.submatrix E E * Gᴴ = (G.submatrix id E.symm) * Y * (G.submatrix id E.symm)ᴴ := by
  let K := G.submatrix id E.symm
  let e := Equiv.refl O
  have hK : G = K.submatrix e E := by
    ext i j
    change G i j = G i (E.symm (E j))
    rw [Equiv.symm_apply_apply]
  have hAdj : Gᴴ = Kᴴ.submatrix E e :=
    (congrArg Matrix.conjTranspose hK).trans (Matrix.conjTranspose_submatrix _ _ _)
  calc
    _ = K.submatrix e E * Y.submatrix E E * Kᴴ.submatrix E e :=
      congrArg₂ (fun S T => S * Y.submatrix E E * T) hK hAdj
    _ = _ := by
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
      exact Matrix.submatrix_id_id _

/-- Removing only the original inactive keys in the original terminal
decoder gives a physical outer ensemble indexed by the discarded
ciphertext words and preserves the joint live and external marginal. -/
theorem originalDecoderInactivePads_outerEnsemble {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3)
    (ρ : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderActiveBasis v R
    let M := OriginalDecoderInactiveSlot → Pad (Positions v)
    let U (r : M) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,k)) (1 : Matrix R R ℂ)
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let σ := P * traceExtracted (ρ.submatrix E.symm E.symm) * Pᴴ
    let H (a : cvqcPrivate5_Inactive v) := discardedResourceResidual (G.submatrix id E.symm) a
    (Fintype.card M : ℂ)⁻¹ • (∑ r : M, G * (U r * ρ * (U r)ᴴ) * Gᴴ) =
      ∑ a : cvqcPrivate5_Inactive v, H a * σ * (H a)ᴴ := by
  intro E M U P σ H
  let K := G.submatrix id E.symm
  let B := cvqcPrivate5_Inactive v
  let X r := U r * ρ * (U r)ᴴ
  have hAvg : (Fintype.card M : ℂ)⁻¹ • (∑ r : M, X r) = (liveReference B σ).submatrix E E := by
    refine (originalDecoderInactivePads_average π k ρ).trans ?_
    exact congrArg (fun T => T.submatrix E E)
      (cvqcPrivate5_liveReference_conjugate (A := B) P (traceExtracted (ρ.submatrix E.symm E.symm)))
  change (Fintype.card M : ℂ)⁻¹ • (∑ r : M, G * X r * Gᴴ) = _
  calc
    _ = G * ((Fintype.card M : ℂ)⁻¹ • (∑ r : M, X r)) * Gᴴ := by
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    _ = K * liveReference B σ * Kᴴ := by rw [hAvg,cvqcPrivate5_outerConjugation_reindex]
    _ = _ := by
      have h := discardedResourceResidual_reconstruct K σ
      simp only [Complex.ofReal_natCast] at h
      exact h.symm

/-- Moving the discarded decoder slots to the ciphertext index spends
exactly the original inactive-uniform and live-joint reference mass. -/
theorem originalDecoderInactiveOuter_reference {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) (Ω : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ) :
    let E := originalDecoderActiveBasis v R
    let B := cvqcPrivate5_Inactive v
    let H (a : B) := discardedResourceResidual (G.submatrix id E.symm) a
    (∑ a : B, refMass Ω (H a)) = refMass ((liveReference B Ω).submatrix E E) G := by
  intro E B H
  have hOut : (∑ a : B, H a * Ω * (H a)ᴴ) = G * (liveReference B Ω).submatrix E E * Gᴴ := by
    rw [cvqcPrivate5_outerConjugation_reindex]
    have h := discardedResourceResidual_reconstruct (G.submatrix id E.symm) Ω
    simp only [Complex.ofReal_natCast] at h
    exact h
  simpa only [refMass,← Complex.re_sum,← Matrix.trace_sum] using congrArg (fun X => X.trace.re) hOut

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The live side of the retired-key ensemble is exactly the public
physical magic triple used by the next original node. -/
theorem originalDecoderActiveBasis_retainedPhysical (z : Qubits ambient) :
    let S := L.syndromePlace node member
    let a (i : Fin 42) := L.decoderPacketReport z (node.decoderWorkingPackets member 0 i)
    let x := L.originalDecoderFullInputBasis node member (a,(ambientPacketBasis S z).2)
    (originalDecoderActiveBasis v _ x.2).2.1 =
      fun j => L.decoderPacketReport z (node.retainedPacket member j) := by
  intro S a x
  exact (originalDecoderActiveBasis_report x.2).trans
    (funext (L.originalDecoderWorkingOutput_retained node member z))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end


