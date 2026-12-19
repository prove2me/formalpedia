-- Prove2me | Definitions.hex_fb.hex_45.Def_CVQC_CCZ_270b2e02ec
-- name    : CVQC_CCZ_270b2e02ec
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:23:19.427418+00:00
-- url     : https://prove2.me/theorems/fb451d55-0195-5126-b034-ec2f2cc6dee9
-- title:
--   CCZ Native Original Decoder Pads
-- statement:
--   - **CCZ Native Original Decoder Pads.** The original packet pads of the still-unread decoder Bell pairs, tensored with the fixed operator on all outside physical wires.
--   - **CCZ Native Original Decoder Key Tape.** Data packets consumed by the eleven original decoder H commands, in the original chronological order.
--   - **CCZ Native Original Decoder Literal.** The strict original two-packet Bell record from the clipped complete prover reply.
--   - **CCZ Native Original Syndrome Decoder Chart.** The first endpoint of each original decoder Bell resource is on its own untouched physical wire after the syndrome has been read.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPads.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderLiteral](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderLiteral.lean), [Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderChart.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderRetainedChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRetainedChart.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderFinalKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderFinalKeys.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPads.lean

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

import Definitions.hex_b3.hex_42.Def_CVQC_CCZ_c17d5a9439
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
import Definitions.hex_cc.hex_15.Def_CVQC_CCZ_0743e9eead
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_fa.hex_0c.Def_CVQC_CCZ_12d64a49da
import Definitions.hex_5d.hex_07.Def_CVQC_CCZ_753bf59572


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPads


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection PauliBinary Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate1_PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

private def cvqcPrivate1_decoderRemainingSplit (k : ℕ) (hk : k < 11) : Unit ⊕ OriginalDecoderRemaining (k+1) ≃ OriginalDecoderRemaining k where
  toFun := Sum.elim (fun _ => ⟨⟨k,hk⟩,le_rfl⟩) (decoderRemainingTail k)
  invFun g := if h : g.1.val = k then .inl () else .inr ⟨g.1,by have := g.2; omega⟩
  left_inv w := by
    rcases w with ⟨⟩ | g
    · exact dif_pos rfl
    · have hg : g.1.val ≠ k := by have hh := g.2; omega
      exact dif_neg hg
  right_inv g := by
    by_cases h : g.1.val = k
    · dsimp only
      rw [dif_pos h]
      exact Subtype.ext (Fin.ext h.symm)
    · dsimp only
      rw [dif_neg h]
      rfl

private theorem cvqcPrivate1_decoderRemaining_prod (k : ℕ) (hk : k < 11) (f : OriginalDecoderRemaining k → ℂ) :
    (∏ g, f g) = f ⟨⟨k,hk⟩,le_rfl⟩ * ∏ g, f (decoderRemainingTail k g) := by
  rw [← (cvqcPrivate1_decoderRemainingSplit k hk).prod_comp f,Fintype.prod_sum_type]
  simp only [cvqcPrivate1_decoderRemainingSplit,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr,Fintype.prod_unique]

def pairPhase {v : ℕ} (p : cvqcPrivate1_PairPad v) (raw : BellRecord v) : ℂ :=
  sign (p.1.z ⬝ᵥ (raw.1+p.1.x) + p.2.z ⬝ᵥ (raw.2+p.2.x))

def pairPullback {v : ℕ} (π : Equiv.Perm (Positions v)) (p : cvqcPrivate1_PairPad v) (raw : BellRecord v) : BellRecord v :=
  (rawZIndex π p.1 raw.1,rawZIndex π p.2 raw.2)

/-- The original packet pads of the still-unread decoder Bell pairs,
tensored with the fixed operator on all outside physical wires. -/
noncomputable def originalDecoderPadMatrix {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (p : Fin 11 → cvqcPrivate1_PairPad v) (T : Matrix Ref Ref ℂ) (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
  Matrix.of fun x y => if y.1 = fun g => pairPullback π (p g.1) (x.1 g) then
    (∏ g, pairPhase (p g.1) (x.1 g)) * T x.2 y.2 else 0

theorem originalDecoderPadMatrix_apply {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → cvqcPrivate1_PairPad v) (T : Matrix Ref Ref ℂ)
    (k : ℕ) (ξ : OriginalDecoderBasis v Ref k → ℂ) (a : OriginalDecoderBasis v Ref k) :
    (originalDecoderPadMatrix π p T k *ᵥ ξ) a = (∏ g, pairPhase (p g.1) (a.1 g)) *
      (T *ᵥ fun r => ξ ((fun g => pairPullback π (p g.1) (a.1 g)),r)) a.2 := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [originalDecoderPadMatrix,Matrix.of_apply]
  rw [Finset.sum_eq_single (fun g => pairPullback π (p g.1) (a.1 g))]
  · simp only [if_true,mul_assoc,← Finset.mul_sum]
  · intro x _ h
    simp only [h,if_false,zero_mul,Finset.sum_const_zero]
  · simp

theorem originalDecoderPad_route {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → cvqcPrivate1_PairPad v) (T : Matrix Ref Ref ℂ)
    (k : ℕ) (hk : k < 11) (ξ : OriginalDecoderBasis v Ref k → ℂ) (w : Fin 1 → BellRecord v)
    (a : OriginalDecoderBasis v Ref (k+1)) :
    let P := originalDecoderSplitMatrix v Ref k hk
    let Q := originalDecoderPadMatrix π p T
    (P *ᵥ (Q k *ᵥ ξ)) (w,a) = encryptBellPackets v 1 π (fun _ => (p ⟨k,hk⟩).1) (fun _ => (p ⟨k,hk⟩).2)
      (fun x => Q (k+1) *ᵥ (fun y => (P *ᵥ ξ) (x,y))) w a := by
  intro P Q
  let E := originalDecoderBasisSplit v Ref k hk
  let x := E.symm (w,a)
  have hAt : E x = (w,a) := E.apply_symm_apply _
  have hHead : x.1 ⟨⟨k,hk⟩,le_rfl⟩ = w 0 := congrArg (fun u => u.1 0) hAt
  have hTail (g : OriginalDecoderRemaining (k+1)) : x.1 (decoderRemainingTail k g) = a.1 g :=
    congrArg (fun u => u.2.1 g) hAt
  have hRef : x.2 = a.2 := congrArg (fun u => u.2.2) hAt
  have hKeys (r : Ref) :
      ((fun g => pairPullback π (p g.1) (x.1 g)),r) = E.symm
        ((fun i => pairPullback π (p ⟨k,hk⟩) (w i)),((fun g => pairPullback π (p g.1) (a.1 g)),r)) := by
    apply E.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · funext i
      change pairPullback π (p ⟨k,hk⟩) (x.1 ⟨⟨k,hk⟩,le_rfl⟩) = pairPullback π (p ⟨k,hk⟩) (w i)
      rw [hHead,Subsingleton.elim i 0]
    · apply Prod.ext
      · funext g
        change pairPullback π (p g.1) (x.1 (decoderRemainingTail k g)) = pairPullback π (p g.1) (a.1 g)
        rw [hTail]
      · rfl
  rw [originalDecoderSplitMatrix_apply,originalDecoderPadMatrix_apply,encryptBellPackets,Fin.prod_univ_one]
  change _ = pairPhase (p ⟨k,hk⟩) (w 0) *
    ((originalDecoderPadMatrix π p T (k+1)) *ᵥ (fun y => (P *ᵥ ξ) ((fun i => pairPullback π (p ⟨k,hk⟩) (w i)),y))) a
  rw [originalDecoderPadMatrix_apply]
  let shifted := fun i => pairPullback π (p ⟨k,hk⟩) (w i)
  let rest := fun g : OriginalDecoderRemaining (k+1) => pairPullback π (p g.1) (a.1 g)
  change _ = pairPhase (p ⟨k,hk⟩) (w 0) * ((∏ g, pairPhase (p g.1) (a.1 g)) *
    (T *ᵥ fun r => (P *ᵥ ξ) (shifted,(rest,r))) a.2)
  have hSplit : (fun r : Ref => (P *ᵥ ξ) (shifted,(rest,r))) = fun r => ξ (E.symm (shifted,(rest,r))) :=
    funext fun r => originalDecoderSplitMatrix_apply k hk ξ (shifted,(rest,r))
  rw [hSplit]
  change (∏ g, pairPhase (p g.1) (x.1 g)) *
      (T *ᵥ fun r => ξ ((fun g => pairPullback π (p g.1) (x.1 g)),r)) x.2 = _
  rw [cvqcPrivate1_decoderRemaining_prod k hk,hHead,hRef]
  simp only [hTail,hKeys,← mul_assoc]
  rfl

/-- The original independent Bell pads become the native measured word
mask at each actual decoder cut, leaving the same outside operator. -/
theorem originalDecoderPrepareAt_padTransport {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → cvqcPrivate1_PairPad v) (T : Matrix Ref Ref ℂ)
    (k : ℕ) (hk : k < 11) :
    let pair := p ⟨k,hk⟩
    let z := physicalBellWordPad v 1 (fun _ => pair.1) (fun _ => pair.2)
    let after := (cnotPadUpdate pair.1 pair.2).1
    let Q := originalDecoderPadMatrix π p T
    let W := originalDecoderPrepareAt v Ref (Equiv.refl _) k
    let U := originalDecoderPrepareAt v Ref π k
    W * Q k = sign (after.x ⬝ᵥ after.z) • ((wordPadMatrix z ⊗ₖ Q (k+1)) * U) := by
  intro pair z after Q W U
  change originalDecoderPrepareAt v Ref (Equiv.refl _) k * Q k =
    sign (after.x ⬝ᵥ after.z) • ((wordPadMatrix z ⊗ₖ Q (k+1)) * originalDecoderPrepareAt v Ref π k)
  rw [originalDecoderPrepareAt,dif_pos hk,originalDecoderPrepareAt,dif_pos hk]
  have h := nativeBell_clearPadMatrix_transport v 1 π (fun _ => pair.1) (fun _ => pair.2)
    (originalDecoderSplitMatrix v Ref k hk) (Q k) (Q (k+1)) (originalDecoderPad_route π p T k hk)
  simpa only [Fin.sum_univ_one] using h

private def cvqcPrivate1_originalDecoderSinglePadEquiv (v : ℕ) : cvqcPrivate1_PairPad v ≃ cvqcPrivate1_Word v × cvqcPrivate1_Word v :=
  (((Equiv.funUnique (Fin 1) (Pad (Positions v))).symm).prodCongr
    ((Equiv.funUnique (Fin 1) (Pad (Positions v))).symm)).trans (physicalBellPadEquiv v 1)

private theorem cvqcPrivate1_originalDecoderSinglePadEquiv_apply {v : ℕ} (p : cvqcPrivate1_PairPad v) :
    cvqcPrivate1_originalDecoderSinglePadEquiv v p = physicalBellWordPad v 1 (fun _ => p.1) (fun _ => p.2) := by
  unfold cvqcPrivate1_originalDecoderSinglePadEquiv
  exact physicalBellPadEquiv_apply v 1 (fun _ => p.1) (fun _ => p.2)

/-- Uniform independent original Bell pair pads in the exact decoder
chronology, with no extra randomization of the remaining reference. -/
def originalDecoderPadTape (v : ℕ) : (Fin 11 → cvqcPrivate1_PairPad v) ≃ FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11 :=
  (Equiv.piCongrRight fun _ : Fin 11 => cvqcPrivate1_originalDecoderSinglePadEquiv v).trans
    (futureUseMasksEquiv (fun _ => 1*(3*7^v+3*7^v)) 0 11)

theorem originalDecoderPadTape_table {v : ℕ} (p : Fin 11 → cvqcPrivate1_PairPad v) :
    originalDecoderPadTape v p = futureUseMasksEquiv (fun _ => 1*(3*7^v+3*7^v)) 0 11
      (fun k => physicalBellWordPad v 1 (fun _ => (p k).1) (fun _ => (p k).2)) := by
  unfold originalDecoderPadTape
  rw [Equiv.trans_apply]
  apply congrArg (futureUseMasksEquiv (fun _ => 1*(3*7^v+3*7^v)) 0 11)
  funext k
  exact cvqcPrivate1_originalDecoderSinglePadEquiv_apply (p k)

/-- Exact original pad transport across all eleven decoder Bell cuts. -/
theorem originalDecoder_completePadTransport {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → cvqcPrivate1_PairPad v) (T : Matrix Ref Ref ℂ) :
    let m : ℕ → ℕ := fun _ => 1*(3*7^v+3*7^v)
    let B := OriginalDecoderBasis v Ref
    let Q := originalDecoderPadMatrix π p T
    let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
    let U := originalDecoderPrepareAt v Ref π
    loadedPadTransportAlong m B W U Q Q 0 11 (originalDecoderPadTape v p) := by
  intro m B Q W U
  rw [originalDecoderPadTape_table]
  apply loadedPadTransportAlong_table_dep m W U Q
  intro k
  let phase := (cnotPadUpdate (p k).1 (p k).2).1.x ⬝ᵥ (cnotPadUpdate (p k).1 (p k).2).1.z
  let z := physicalBellWordPad v 1 (fun _ => (p k).1) (fun _ => (p k).2)
  let cut (clock : ℕ) := W clock * Q clock = sign phase • ((wordPadMatrix z ⊗ₖ Q (clock+1)) * U clock)
  refine ⟨phase,?_⟩
  change cut (0+k.val)
  rw [Nat.zero_add]
  exact originalDecoderPrepareAt_padTransport π p T k.val k.isLt

theorem originalDecoderPadMatrix_terminal {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p : Fin 11 → cvqcPrivate1_PairPad v) (T : Matrix Ref Ref ℂ) :
    originalDecoderPadMatrix π p T 11 = T.submatrix (originalDecoderFinalBasis v Ref) (originalDecoderFinalBasis v Ref) := by
  let _ : IsEmpty (OriginalDecoderRemaining 11) := ⟨fun g => (Nat.not_le_of_lt g.1.isLt g.2).elim⟩
  ext a b
  have h : b.1 = fun g => pairPullback π (p g.1) (a.1 g) := Subsingleton.elim ..
  simp only [originalDecoderPadMatrix,Matrix.of_apply,h,if_true,Fintype.prod_empty,one_mul,Matrix.submatrix_apply]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderKeyTape


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical

/-- Data packets consumed by the eleven original decoder H commands,
in the original chronological order. -/
def originalDecoderDataSlots : Fin 11 ↪ Fin 42 :=
  ⟨decoderHData,fun _ _ h => decoderHadamardWire.injective (finProdFinEquiv.injective h)⟩

abbrev OriginalDecoderOutsideData := {j : Fin 42 // j ∉ Set.range originalDecoderDataSlots}

abbrev OriginalDecoderOutsidePads (v : ℕ) :=
  (OriginalDecoderOutsideData → Pad (Positions v)) × (Fin 11 → Pad (Positions v))

private noncomputable def cvqcPrivate2_originalDecoderInverseCNOTKeys (v : ℕ) : RegisterKeys v 42 ≃ RegisterKeys v 42 :=
  addressedCnotKeysEquiv id (threeBlockCNOTWord outerDecoderGates)

private theorem cvqcPrivate2_originalDecoderInverseCNOTKeys_apply {v : ℕ} (k : RegisterKeys v 42) :
    cvqcPrivate2_originalDecoderInverseCNOTKeys v k = runThreeBlockCnotKeys outerDecoderGates k := by
  rw [runThreeBlockCnotKeys_eq_word]
  exact addressedCnotKeysEquiv_apply id (threeBlockCNOTWord outerDecoderGates) k

attribute [local irreducible] cvqcPrivate2_originalDecoderInverseCNOTKeys

private noncomputable def cvqcPrivate2_decoderUpdatedPadSplit (v : ℕ) : (RegisterKeys v 42 × DecoderPairKeys v) ≃
    (Fin 11 → Pad (Positions v) × Pad (Positions v)) × OriginalDecoderOutsidePads v :=
  let B := Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Pad (Positions v)) (fun _ => Pad (Positions v))
  let splitData := selectedRegister originalDecoderDataSlots (Pad (Positions v))
  let combine : (((Fin 11 → Pad (Positions v)) × (OriginalDecoderOutsideData → Pad (Positions v))) ×
      ((Fin 11 → Pad (Positions v)) × (Fin 11 → Pad (Positions v)))) ≃
      (((Fin 11 → Pad (Positions v)) × (Fin 11 → Pad (Positions v))) × OriginalDecoderOutsidePads v) :=
    ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun y => ((y.1.1,y.2.1),(y.1.2,y.2.2)),fun _ => rfl,fun _ => rfl⟩
  (splitData.prodCongr B).trans (combine.trans (B.symm.prodCongr (Equiv.refl _)))

private theorem cvqcPrivate2_decoderUpdatedPadSplit_apply {v : ℕ} (d : RegisterKeys v 42) (p : DecoderPairKeys v) :
    cvqcPrivate2_decoderUpdatedPadSplit v (d,p) = (fun g => (d (decoderHData g),(p g).1),fun j => d j.val,fun g => (p g).2) := rfl

/-- The actual independent data and H-pair pads before the inverse
CNOT decoder are exactly its eleven Bell input pads and the remaining
data/fresh-recipient pads, by the original CNOT update. -/
noncomputable def originalDecoderSplitInputPads (v : ℕ) : (RegisterKeys v 42 × DecoderPairKeys v) ≃
    (Fin 11 → Pad (Positions v) × Pad (Positions v)) × OriginalDecoderOutsidePads v :=
  ((cvqcPrivate2_originalDecoderInverseCNOTKeys v).prodCongr (Equiv.refl _)).trans (cvqcPrivate2_decoderUpdatedPadSplit v)

theorem originalDecoderSplitInputPads_apply {v : ℕ} (k : RegisterKeys v 42) (p : DecoderPairKeys v) :
    let d := runThreeBlockCnotKeys outerDecoderGates k
    originalDecoderSplitInputPads v (k,p) = (fun g => (d (decoderHData g),(p g).1),fun j => d j.val,fun g => (p g).2) := by
  intro d
  change cvqcPrivate2_decoderUpdatedPadSplit v (cvqcPrivate2_originalDecoderInverseCNOTKeys v k,p) = _
  rw [cvqcPrivate2_originalDecoderInverseCNOTKeys_apply]
  exact cvqcPrivate2_decoderUpdatedPadSplit_apply d p

/-- The exact uniform input-key tape of the original decoder, after
regrouping each Bell pair into its physical word mask. -/
noncomputable def originalDecoderInputPadTape (v : ℕ) : (RegisterKeys v 42 × DecoderPairKeys v) ≃
    FutureUseMasks (fun _ => 1*(3*7^v+3*7^v)) 0 11 × OriginalDecoderOutsidePads v :=
  (originalDecoderSplitInputPads v).trans ((originalDecoderPadTape v).prodCongr (Equiv.refl _))

theorem originalDecoderInputPadTape_apply {v : ℕ} (k : RegisterKeys v 42) (p : DecoderPairKeys v) :
    let d := runThreeBlockCnotKeys outerDecoderGates k
    originalDecoderInputPadTape v (k,p) =
      (originalDecoderPadTape v (fun g => (d (decoderHData g),(p g).1)),fun j => d j.val,fun g => (p g).2) := by
  intro d
  unfold originalDecoderInputPadTape
  rw [Equiv.trans_apply,originalDecoderSplitInputPads_apply]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLiteral


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection PauliBinary Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate3_PairPad (v : ℕ) := Pad (Positions v) × Pad (Positions v)
private abbrev cvqcPrivate3_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate3_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate3_BellWidth v)

/-- The strict original two-packet Bell record from the clipped complete
prover reply. -/
def originalDecoderClippedBell (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : BellRecord v :=
  nativeSingleBellRawEquiv v (fun i => ((List.ofFn raw).take cap).getD i.val false)

/-- The associated original physical measured word, with every
uninspected reply bit remaining in the native ciphertext response. -/
def originalDecoderBellSelector (v cap : ℕ) {reports : ℕ} (raw : Qubits reports) : cvqcPrivate3_Word v :=
  packBellWords v 1 (fun _ => originalDecoderClippedBell v cap raw)

/-- The guard for the exact successful mathematical refinements of
the original eleven Bell commands. Short original replies fail. -/
noncomputable def originalDecoderLiteralReadPath {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) : NativePacketReadPath ambient (fun _ => cvqcPrivate3_BellWidth v) :=
  F.readPath (fun _ => originalDecoderBellSelector v cap) (fun k =>
    if h : k < 11 then
      if 2*(3*7^v) ≤ ((List.ofFn (F.raw k)).take cap).length then strictBellWords v 1 π (fun _ => decoded ⟨k,h⟩) else ∅
    else ∅)

private theorem cvqcPrivate3_originalDecoderBellGuard {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (p : Fin 11 → cvqcPrivate3_PairPad v) (i : Fin 11) :
    let path := originalDecoderLiteralReadPath cap F π decoded
    let z := physicalBellWordPad v 1 (fun _ => (p i).1) (fun _ => (p i).2)
    path.select i (path.raw i)+z.1 ∈ path.accept i ↔
      2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length ∧
        decodeBell v π (p i).1 (p i).2 (originalDecoderClippedBell v cap (F.raw i)) = some (decoded i) := by
  intro path z
  let raw := (List.ofFn (F.raw i)).take cap
  change originalDecoderBellSelector v cap (F.raw i)+z.1 ∈
    (if h : i.val < 11 then if 2*(3*7^v) ≤ raw.length then strictBellWords v 1 π (fun _ => decoded ⟨i.val,h⟩) else ∅ else ∅) ↔ _
  rw [dif_pos i.isLt]
  by_cases hWidth : 2*(3*7^v) ≤ raw.length
  · rw [if_pos hWidth]
    simp only [show 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length from hWidth,true_and]
    unfold originalDecoderBellSelector
    rw [physicalBellWordPad_accept,decodeBellPairs_eq_some]
    exact ⟨fun h => h 0,fun h _ => h⟩
  · rw [if_neg hWidth]
    simp only [Finset.notMem_empty,show ¬ 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length from hWidth,false_and]

theorem originalDecoderLiteralReadPath_passes {v ambient : ℕ} (cap : ℕ) (F : NativePacketPathFields ambient)
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (p : Fin 11 → cvqcPrivate3_PairPad v) :
    (originalDecoderLiteralReadPath cap F π decoded).passes 0 11 (originalDecoderPadTape v p) ↔
      ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length ∧
        decodeBell v π (p i).1 (p i).2 (originalDecoderClippedBell v cap (F.raw i)) = some (decoded i) := by
  rw [originalDecoderPadTape_table,NativePacketReadPath.passes_table]
  apply forall_congr'
  intro i
  let path := originalDecoderLiteralReadPath cap F π decoded
  let z := physicalBellWordPad v 1 (fun _ => (p i).1) (fun _ => (p i).2)
  let test (k : ℕ) := path.select k (path.raw k)+z.1 ∈ path.accept k
  change test (0+i.val) ↔ _
  rw [Nat.zero_add]
  exact cvqcPrivate3_originalDecoderBellGuard cap F π decoded p i

/-- The complete original physical arbitrary-prover density through
the eleven original decoder replies. The same outside operator is
carried through the native Bell word average to the retained chart. -/
theorem originalDecoderLiteralLayer_density {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (T : Matrix Ref Ref ℂ)
    (G : Matrix (Qubits ambient) (OriginalDecoderBasis v Ref 0) ℂ) (ψ : OriginalDecoderBasis v Ref 0 → ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate3_BellWidth v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let W := originalDecoderPrepareAt v Ref (Equiv.refl _)
    let U := originalDecoderPrepareAt v Ref π
    let E := originalDecoderPadTape v
    let P (p : Fin 11 → cvqcPrivate3_PairPad v) := originalDecoderPadMatrix π p T
    let terminal := P (fun _ => (⟨0,0⟩,⟨0,0⟩))
    (Fintype.card (FutureUseMasks m 0 11) : ℂ)⁻¹ • (∑ q : FutureUseMasks m 0 11,
      nativePacketPhysicalSuffix m path.step path.msg path.raw path.select path.accept 0 11 q
        (amplitudeDensity (G *ᵥ (P (E.symm q) 0 *ᵥ ψ)))) =
      nativePacketDirectTwirledSuffix m path.step path.msg path.raw path.select path.accept
        U (fun k => (W k)ᴴ) terminal 0 11 G ψ := by
  intro m path W U E P terminal
  apply path.physicalSuffix_directOriginalPads W U terminal 0 11 (fun q => P (E.symm q))
  · intro k _ h
    exact originalDecoderPrepareAt_isometry v Ref (Equiv.refl _) k h
  · intro q
    let p := E.symm q
    have hp := originalDecoder_completePadTransport π p T
    change loadedPadTransportAlong m (OriginalDecoderBasis v Ref) W U (P p) (P p) 0 11 (E p) at hp
    rw [show E p = q from E.apply_symm_apply q] at hp
    exact loadedPadTransportAlong_terminal_congr W U (P p) (P p) terminal 0 11 q
      ((originalDecoderPadMatrix_terminal π p T).trans (originalDecoderPadMatrix_terminal π _ T).symm) hp

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSyndromeDecoderChart


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary CCZInjection
open scoped Classical

abbrev RelativePacketReference {roles width : ℕ} {A : Type*} (place : Fin roles × Fin width ↪ A) :=
  {j : A // j ∉ Set.range place} → Bool

noncomputable def relativePacketBasis {v roles : ℕ} {A : Type*}
    (place : Fin roles × Fin (3*7^v) ↪ A) : (A → Bool) ≃ RegisterBasis v roles × RelativePacketReference place :=
  let routing := ((Equiv.ofInjective place place.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let chart := ((Equiv.arrowCongr routing.symm (Equiv.refl Bool))).trans (Equiv.sumArrowEquivProdArrow _ _ Bool)
  let index : Fin (3*7^v) ≃ Positions v := finProdFinEquiv.symm
  let packet := (Equiv.curry (Fin roles) (Fin (3*7^v)) Bool).trans
    (Equiv.piCongrRight fun _ : Fin roles => (bitsEquiv (3*7^v)).symm.trans (Equiv.arrowCongr index (Equiv.refl (ZMod 2))))
  chart.trans (packet.prodCongr (Equiv.refl _))

theorem relativePacketBasis_placed {v roles : ℕ} {A : Type*}
    (place : Fin roles × Fin (3*7^v) ↪ A) (r : A → Bool) (i : Fin roles) (u : Positions v) :
    (relativePacketBasis place r).1 i u = packetBit (r (place (i,finProdFinEquiv u))) := rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The first endpoint of each original decoder Bell resource is on its
own untouched physical wire after the syndrome has been read. -/
noncomputable def originalDecoderFirstFreshPlace :
    Fin 11 × Fin (3*7^v) ↪ {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)} where
  toFun x := ⟨P.place (.inr (node,CCZNodeAuxPacket.decoderH x.1 0),x.2),by
    let u : Positions v := finProdFinEquiv.symm x.2
    rw [show x.2 = finProdFinEquiv u from (finProdFinEquiv.apply_symm_apply x.2).symm]
    exact P.decoderResource_outsideSyndrome node member x.1 0 u⟩
  inj' := by
    intro x y h
    have he := P.place.injective (congrArg Subtype.val h)
    have hp := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
    have hh := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))
    have ha := Sum.inr.inj (CCZNodeAuxPacket.hadamardRoster.injective (congrArg Prod.fst hh))
    exact Prod.ext ha (congrArg (fun t : CCZTreePacket depth × Fin (3*7^v) => t.2) he)

abbrev OriginalDecoderSyndromeReference :=
  (OriginalDecoderOutsideData → Report v) × RelativePacketReference (P.originalDecoderFirstFreshPlace node member)

/-- The literal syndrome residual is exactly the decoder input pair
chart, with the consumed data packets and original fresh first
endpoints in their scheduled pairs. All other wires remain reference. -/
noncomputable def originalDecoderSyndromeBasis :
    RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member) ≃
      OriginalDecoderBasis v (P.OriginalDecoderSyndromeReference node member) 0 :=
  let R := RelativePacketReference (P.originalDecoderFirstFreshPlace node member)
  let D := OriginalDecoderOutsideData → Report v
  let zero : OriginalDecoderRemaining 0 ≃ Fin 11 := ⟨Subtype.val,fun i => ⟨i,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  let shuffle : (((Fin 11 → Report v) × D) × ((Fin 11 → Report v) × R)) ≃
      (((Fin 11 → Report v) × (Fin 11 → Report v)) × (D × R)) :=
    ⟨fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun x => ((x.1.1,x.2.1),(x.1.2,x.2.2)),fun _ => rfl,fun _ => rfl⟩
  let pair := (Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Report v) (fun _ => Report v)).symm
  ((selectedRegister originalDecoderDataSlots (Report v)).prodCongr (relativePacketBasis (P.originalDecoderFirstFreshPlace node member))).trans
    (shuffle.trans ((pair.trans (Equiv.arrowCongr zero.symm (Equiv.refl _))).prodCongr (Equiv.refl _)))

theorem originalDecoderSyndromeBasis_selectedPair
    (a : RegisterBasis v 42) (r : AmbientPacketReference (P.syndromePlace node member)) (g : Fin 11) (u : Positions v) :
    let x := P.originalDecoderSyndromeBasis node member (a,r)
    (x.1 ⟨g,Nat.zero_le _⟩).1 = a (decoderHData g) ∧
    (x.1 ⟨g,Nat.zero_le _⟩).2 u = packetBit (r ((P.originalDecoderFirstFreshPlace node member) (g,finProdFinEquiv u))) := by
  intro x
  exact ⟨rfl,relativePacketBasis_placed (P.originalDecoderFirstFreshPlace node member) r g u⟩

end CCZGlobalPreparationLayout

/-- Move the exact original live syndrome pads through the inverse
CNOT decoder before revealing any original Bell report. -/
theorem originalDecoderInverseCNOT_applyRegisterPads {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v 42) (φ : RegisterBasis v 42 → Ref → ℂ) :
    runThreeBlockCnot outerDecoderGates (applyRegisterPads π keys φ) =
      applyRegisterPads π (runThreeBlockCnotKeys outerDecoderGates keys) (runThreeBlockCnot outerDecoderGates φ) := by
  rw [runThreeBlockCnot_eq_word,runThreeBlockCnot_eq_word,runThreeBlockCnotKeys_eq_word]
  exact addressedCipher_applyPads id (threeBlockCNOTWord outerDecoderGates) π keys φ

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedChart


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 9500

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection
open scoped Classical

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate5_SyndromeOutside := {j : Fin ambient // j ∉ Set.range (P.syndromePlace node member)}

private noncomputable def cvqcPrivate5_decoderSecondFreshWire (x : Fin 11 × Fin (3*7^v)) : P.cvqcPrivate5_SyndromeOutside node member :=
  ⟨P.place (.inr (node,CCZNodeAuxPacket.decoderH x.1 1),x.2),by
    let u : Positions v := finProdFinEquiv.symm x.2
    rw [show x.2 = finProdFinEquiv u from (finProdFinEquiv.apply_symm_apply x.2).symm]
    exact P.decoderResource_outsideSyndrome node member x.1 1 u⟩

private theorem cvqcPrivate5_decoderSecondFreshWire_injective : Function.Injective (P.cvqcPrivate5_decoderSecondFreshWire node member) := by
  intro x y h
  have he := P.place.injective (congrArg Subtype.val h)
  have hp := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
  have hh := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))
  have ha := Sum.inr.inj (CCZNodeAuxPacket.hadamardRoster.injective (congrArg Prod.fst hh))
  exact Prod.ext ha (congrArg (fun t : CCZTreePacket depth × Fin (3*7^v) => t.2) he)

private theorem cvqcPrivate5_decoderSecondFreshWire_outsideFirst (x : Fin 11 × Fin (3*7^v)) :
    P.cvqcPrivate5_decoderSecondFreshWire node member x ∉ Set.range (P.originalDecoderFirstFreshPlace node member) := by
  rintro ⟨y,h⟩
  have he := P.place.injective (congrArg Subtype.val h)
  have hp := congrArg Prod.snd (Sum.inr.inj (congrArg Prod.fst he))
  have hh := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj hp)))
  have hf := congrArg Prod.snd hh
  exact (by decide : (0 : Fin 2) ≠ 1) hf

/-- The eleven original fresh recipients occur outside every already
consumed syndrome wire and every measured decoder resource endpoint. -/
noncomputable def originalDecoderSecondFreshPlace : Fin 11 × Fin (3*7^v) ↪
    {j : P.cvqcPrivate5_SyndromeOutside node member // j ∉ Set.range (P.originalDecoderFirstFreshPlace node member)} where
  toFun x := ⟨P.cvqcPrivate5_decoderSecondFreshWire node member x,P.cvqcPrivate5_decoderSecondFreshWire_outsideFirst node member x⟩
  inj' _ _ h := P.cvqcPrivate5_decoderSecondFreshWire_injective node member (congrArg Subtype.val h)

abbrev OriginalDecoderExternalReference :=
  RelativePacketReference (P.originalDecoderSecondFreshPlace node member)

abbrev OriginalDecoderRetainedBasis :=
  (OriginalDecoderOutsideData → Report v) ×
    ((Fin 11 → Report v) × P.OriginalDecoderExternalReference node member)

/-- Identify the actual remaining decoder chart with original unmeasured
data packets, all eleven original recipients and untouched external wires. -/
noncomputable def originalDecoderRetainedBasis :
    P.OriginalDecoderSyndromeReference node member ≃ P.OriginalDecoderRetainedBasis node member :=
  (Equiv.refl _).prodCongr (relativePacketBasis (P.originalDecoderSecondFreshPlace node member))

theorem originalDecoderRetainedBasis_secondFresh
    (r : P.OriginalDecoderSyndromeReference node member) (j : Fin 11) (u : Positions v) :
    (P.originalDecoderRetainedBasis node member r).2.1 j u =
      packetBit (r.2 (P.originalDecoderSecondFreshPlace node member (j,finProdFinEquiv u))) :=
  relativePacketBasis_placed (P.originalDecoderSecondFreshPlace node member) r.2 j u

/-- Decoder input chart with the complete selected Bell table and the
exact remaining original data, recipient and external coordinates. -/
noncomputable def originalDecoderFullInputBasis :
    RegisterBasis v 42 × AmbientPacketReference (P.syndromePlace node member) ≃
      OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0 :=
  (P.originalDecoderSyndromeBasis node member).trans
    ((Equiv.refl _).prodCongr (P.originalDecoderRetainedBasis node member))

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRetainedPads


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate6_Data (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate6_Fresh (v : ℕ) := Fin 11 → Report v

abbrev OriginalDecoderPadReference (v : ℕ) (Ref : Type*) := cvqcPrivate6_Data v × (cvqcPrivate6_Fresh v × Ref)

private noncomputable def cvqcPrivate6_registerPadPhase {ι : Type*} [Fintype ι] {v : ℕ}
    (p : ι → Pad (Positions v)) (a : ι → Report v) : ℂ :=
  ∏ i, sign ((p i).z ⬝ᵥ (a i + (p i).x))

private def cvqcPrivate6_registerPadPull {ι : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : ι → Pad (Positions v)) (a : ι → Report v) : ι → Report v :=
  fun i => rawZIndex π (p i) (a i)

/-- The original pads on every unmeasured data packet and every
unmeasured Hadamard recipient at the end of the decoder. The same
arbitrary external operator is carried through the complete read. -/
noncomputable def originalDecoderRetainedPad {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ) :
    Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ :=
  Matrix.of fun a b =>
    if b.1 = cvqcPrivate6_registerPadPull π o.1 a.1 ∧ b.2.1 = cvqcPrivate6_registerPadPull π o.2 a.2.1 then
      (cvqcPrivate6_registerPadPhase o.1 a.1 * cvqcPrivate6_registerPadPhase o.2 a.2.1) * T a.2.2 b.2.2 else 0

theorem originalDecoderRetainedPad_apply {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ)
    (ξ : OriginalDecoderPadReference v Ref → ℂ) (a : OriginalDecoderPadReference v Ref) :
    (originalDecoderRetainedPad π o T *ᵥ ξ) a =
      (cvqcPrivate6_registerPadPhase o.1 a.1 * cvqcPrivate6_registerPadPhase o.2 a.2.1) *
        (T *ᵥ fun r => ξ (cvqcPrivate6_registerPadPull π o.1 a.1,cvqcPrivate6_registerPadPull π o.2 a.2.1,r)) a.2.2 := by
  unfold Matrix.mulVec dotProduct
  rw [Fintype.sum_prod_type]
  simp only [originalDecoderRetainedPad,Matrix.of_apply]
  rw [Finset.sum_eq_single (cvqcPrivate6_registerPadPull π o.1 a.1)]
  · simp only [true_and]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (cvqcPrivate6_registerPadPull π o.2 a.2.1)]
    · simp only [if_true,mul_assoc,← Finset.mul_sum]
    · intro j _ h
      simp only [h,if_false,zero_mul,Finset.sum_const_zero]
    · simp
  · intro i _ h
    simp only [h,false_and,if_false,zero_mul,Finset.sum_const_zero]
  · simp

private noncomputable def cvqcPrivate6_decoderDataJoin {v : ℕ} (a : Fin 11 → Report v) (r : cvqcPrivate6_Data v) : RegisterBasis v 42 :=
  (selectedRegister originalDecoderDataSlots (Report v)).symm (a,r)

/-- At the original decoder boundary, regroup the data and the
original fresh Bell pairs into measured input pairs and retained data. -/
noncomputable def originalDecoderPackedInput {v : ℕ} {Ref : Type*}
    (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → Ref → ℂ)
    (x : OriginalDecoderBasis v (OriginalDecoderPadReference v Ref) 0) : ℂ :=
  let a := fun i : Fin 11 => x.1 ⟨i,Nat.zero_le _⟩
  φ (cvqcPrivate6_decoderDataJoin (fun j => (a j).1) x.2.1) (fun j => ((a j).2,x.2.2.1 j)) x.2.2.2

private theorem cvqcPrivate6_decoderDataJoin_padPull {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (a : Fin 11 → Report v) (r : cvqcPrivate6_Data v) :
    cvqcPrivate6_registerPadPull π k (cvqcPrivate6_decoderDataJoin a r) =
      cvqcPrivate6_decoderDataJoin (cvqcPrivate6_registerPadPull π (k ∘ originalDecoderDataSlots) a)
        (cvqcPrivate6_registerPadPull π (k ∘ Subtype.val) r) := by
  apply (selectedRegister originalDecoderDataSlots (Report v)).injective
  unfold cvqcPrivate6_decoderDataJoin
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    rw [selectedRegister_apply_used]
    change rawZIndex π (k (originalDecoderDataSlots j))
      ((selectedRegister originalDecoderDataSlots (Report v)).symm (a,r) (originalDecoderDataSlots j)) = _
    rw [selectedRegister_symm_used]
    rfl
  · funext i
    rw [selectedRegister_apply_unused]
    change rawZIndex π (k i.val) ((selectedRegister originalDecoderDataSlots (Report v)).symm (a,r) i.val) = _
    rw [selectedRegister_symm_unused]
    rfl

private theorem cvqcPrivate6_decoderDataJoin_padPhase {v : ℕ} (k : RegisterKeys v 42)
    (a : Fin 11 → Report v) (r : cvqcPrivate6_Data v) :
    cvqcPrivate6_registerPadPhase k (cvqcPrivate6_decoderDataJoin a r) =
      cvqcPrivate6_registerPadPhase (k ∘ originalDecoderDataSlots) a * cvqcPrivate6_registerPadPhase (k ∘ Subtype.val) r := by
  let E : Fin 11 ⊕ OriginalDecoderOutsideData ≃ Fin 42 :=
    ((Equiv.ofInjective originalDecoderDataSlots originalDecoderDataSlots.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl _)
  let f (i : Fin 42) := sign ((k i).z ⬝ᵥ (cvqcPrivate6_decoderDataJoin a r i+(k i).x))
  change (∏ i, f i) = _
  rw [← E.prod_comp f,Fintype.prod_sum_type]
  have hLeft (j : Fin 11) : f (E (.inl j)) = sign ((k (originalDecoderDataSlots j)).z ⬝ᵥ (a j+(k (originalDecoderDataSlots j)).x)) := by
    change sign ((k (originalDecoderDataSlots j)).z ⬝ᵥ (cvqcPrivate6_decoderDataJoin a r (originalDecoderDataSlots j)+(k (originalDecoderDataSlots j)).x)) = _
    rw [cvqcPrivate6_decoderDataJoin,selectedRegister_symm_used]
  have hRight (j : OriginalDecoderOutsideData) : f (E (.inr j)) = sign ((k j.val).z ⬝ᵥ (r j+(k j.val).x)) := by
    change sign ((k j.val).z ⬝ᵥ (cvqcPrivate6_decoderDataJoin a r j.val+(k j.val).x)) = _
    rw [cvqcPrivate6_decoderDataJoin,selectedRegister_symm_unused]
  simp only [hLeft,hRight,cvqcPrivate6_registerPadPhase,Function.comp_apply]

/-- Factoring the already propagated original key book on the packed
decoder input yields exactly its measured Bell pads and the separate
unmeasured data/recipient pad. Arbitrary joint amplitudes are retained. -/
theorem originalDecoderPackedInput_applyPads {v : ℕ} {Ref : Type*} [Fintype Ref]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 42) (p : DecoderPairKeys v)
    (T : Matrix Ref Ref ℂ) (φ : RegisterBasis v 42 → (Fin 11 → BellRecord v) → Ref → ℂ) :
    let measured j := (k (decoderHData j),(p j).1)
    let retained : OriginalDecoderOutsidePads v := (fun i => k i.val,fun j => (p j).2)
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) :=
      applyRegisterPads π k (fun d => encryptBellPackets v 11 π (fun j => (p j).1) (fun j => (p j).2)
        (fun l => T *ᵥ φ d l) b) a r
    originalDecoderPackedInput actual =
      originalDecoderPadMatrix π measured (originalDecoderRetainedPad π retained T) 0 *ᵥ originalDecoderPackedInput φ := by
  intro measured retained actual
  funext x
  rw [originalDecoderPadMatrix_apply]
  let a (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  let b (j : Fin 11) := ((a j).2,x.2.2.1 j)
  let d := cvqcPrivate6_decoderDataJoin (fun j => (a j).1) x.2.1
  let c : OriginalDecoderRemaining 0 ≃ Fin 11 :=
    ⟨Subtype.val,fun j => ⟨j,Nat.zero_le _⟩,fun _ => rfl,fun _ => rfl⟩
  rw [originalDecoderRetainedPad_apply]
  have hPhase :
      (∏ g : OriginalDecoderRemaining 0, pairPhase (measured g.1) (x.1 g)) =
      cvqcPrivate6_registerPadPhase (k ∘ originalDecoderDataSlots) (fun j => (a j).1) *
      cvqcPrivate6_registerPadPhase (fun j => (p j).1) (fun j => (a j).2) := by
    rw [← c.symm.prod_comp (fun g => pairPhase (measured g.1) (x.1 g))]
    simp only [pairPhase,sign_add,Finset.prod_mul_distrib,cvqcPrivate6_registerPadPhase]
    rfl
  have hFresh :
      (∏ j : Fin 11, sign ((p j).1.z ⬝ᵥ ((b j).1+(p j).1.x) +(p j).2.z ⬝ᵥ ((b j).2+(p j).2.x))) =
      cvqcPrivate6_registerPadPhase (fun j => (p j).1) (fun j => (a j).2) *
      cvqcPrivate6_registerPadPhase (fun j => (p j).2) x.2.2.1 := by
    simp only [sign_add,Finset.prod_mul_distrib,cvqcPrivate6_registerPadPhase,b]
  change actual d b x.2.2.2 = _
  unfold actual
  rw [registerPads_explicit,encryptBellPackets,hPhase,hFresh]
  have hData := cvqcPrivate6_decoderDataJoin_padPull π k (fun j => (a j).1) x.2.1
  have hdPhase := cvqcPrivate6_decoderDataJoin_padPhase k (fun j => (a j).1) x.2.1
  change cvqcPrivate6_registerPadPhase k d * _ = _
  rw [show cvqcPrivate6_registerPadPhase k d = _ from hdPhase]
  change _ * (_ * (T *ᵥ φ (cvqcPrivate6_registerPadPull π k d) _) x.2.2.2) = _
  rw [hData]
  unfold originalDecoderPackedInput
  let A := cvqcPrivate6_registerPadPhase (k ∘ originalDecoderDataSlots) (fun j => (a j).1)
  let D := cvqcPrivate6_registerPadPhase (k ∘ Subtype.val) x.2.1
  let B := cvqcPrivate6_registerPadPhase (fun j => (p j).1) (fun j => (a j).2)
  let E := cvqcPrivate6_registerPadPhase (fun j => (p j).2) x.2.2.1
  let input := cvqcPrivate6_decoderDataJoin (cvqcPrivate6_registerPadPull π (k ∘ originalDecoderDataSlots) (fun j => (a j).1))
    (cvqcPrivate6_registerPadPull π (k ∘ Subtype.val) x.2.1)
  let z := (T *ᵥ φ input (fun j => (rawZIndex π (p j).1 (b j).1,rawZIndex π (p j).2 (b j).2))) x.2.2.2
  change (A*D)*(B*E*z) = (A*B)*(D*E*z)
  ring

/-- A physical Pauli on only the old data packets still present
after the original decoder. Fresh receivers and the outside reference
are fixed, including their entanglement with the old data. -/
noncomputable def originalDecoderRetainedPauli {v : ℕ} {Ref : Type*} [DecidableEq Ref]
    (d : OriginalDecoderOutsideData → Pad (Positions v)) :
    Matrix (OriginalDecoderPadReference v Ref) (OriginalDecoderPadReference v Ref) ℂ :=
  originalDecoderRetainedPad (Equiv.refl _) (d,fun _ => ⟨0,0⟩) (1 : Matrix Ref Ref ℂ)

theorem originalDecoderRetainedPauli_apply {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (d : OriginalDecoderOutsideData → Pad (Positions v)) (ξ : OriginalDecoderPadReference v Ref → ℂ)
    (x : OriginalDecoderPadReference v Ref) :
    (originalDecoderRetainedPauli d *ᵥ ξ) x =
      cvqcPrivate6_registerPadPhase d x.1 * ξ (cvqcPrivate6_registerPadPull (Equiv.refl _) d x.1,x.2) := by
  unfold originalDecoderRetainedPauli
  rw [originalDecoderRetainedPad_apply,Matrix.one_mulVec]
  have h : cvqcPrivate6_registerPadPull (Equiv.refl _) (fun _ : Fin 11 => ⟨0,0⟩) x.2.1 = x.2.1 := by
    funext i
    simp only [cvqcPrivate6_registerPadPull,rawZIndex,add_zero,Equiv.coe_refl,Function.comp_id]
  rw [h]
  simp only [cvqcPrivate6_registerPadPhase,zero_dotProduct,sign_zero,Finset.prod_const_one,mul_one,add_zero]

/-- Move the retained clear fault across the original retained pad.
The output fault depends on the original physical Pauli table alone.
The only key dependence is a scalar phase that cancels in the density. -/
theorem originalDecoderRetainedPad_commutePauli {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (T : Matrix Ref Ref ℂ)
    (d : OriginalDecoderOutsideData → Pad (Positions v)) :
    let clear i : Pad (Positions v) := ⟨(d i).x ∘ π,(d i).z ∘ π⟩
    let Q := originalDecoderRetainedPad π o T
    let s := ∏ i, sign ((d i).z ⬝ᵥ (o.1 i).x+(o.1 i).z ⬝ᵥ (d i).x)
    Q * originalDecoderRetainedPauli clear = s • (originalDecoderRetainedPauli d * Q) := by
  intro clear Q s
  apply Matrix.mulVec_injective
  funext ξ x
  rw [Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  unfold Q
  rw [originalDecoderRetainedPad_apply,originalDecoderRetainedPauli_apply,originalDecoderRetainedPad_apply]
  let A := cvqcPrivate6_registerPadPull π o.1 x.1
  let B := cvqcPrivate6_registerPadPull π o.2 x.2.1
  let D := cvqcPrivate6_registerPadPull (Equiv.refl _) d x.1
  have hIndex : cvqcPrivate6_registerPadPull (Equiv.refl _) clear A = cvqcPrivate6_registerPadPull π o.1 D := by
    funext i j
    simp only [cvqcPrivate6_registerPadPull,A,D,rawZIndex,Equiv.coe_refl,Function.comp_id,Function.comp_apply,Pi.add_apply,clear,id_eq]
    abel
  have hC (i : OriginalDecoderOutsideData) : unpermutePhysicalPad π (clear i) = d i := by
    unfold unpermutePhysicalPad clear
    simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  have hPhase : cvqcPrivate6_registerPadPhase o.1 x.1 * cvqcPrivate6_registerPadPhase clear A =
      s * (cvqcPrivate6_registerPadPhase d x.1 * cvqcPrivate6_registerPadPhase o.1 D) := by
    unfold cvqcPrivate6_registerPadPhase s
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have h := each_pad_commute π (o.1 i) (clear i) (x.1 i)
    dsimp only at h
    rw [hC i] at h
    exact h
  have hOuter : (fun z => (originalDecoderRetainedPauli clear *ᵥ ξ) (A,B,z)) =
      cvqcPrivate6_registerPadPhase clear A • (fun z => ξ (cvqcPrivate6_registerPadPull π o.1 D,B,z)) := by
    funext z
    rw [originalDecoderRetainedPauli_apply]
    change cvqcPrivate6_registerPadPhase clear A * ξ (cvqcPrivate6_registerPadPull (Equiv.refl _) clear A,B,z) = _
    rw [hIndex]
    rfl
  change (cvqcPrivate6_registerPadPhase o.1 x.1*cvqcPrivate6_registerPadPhase o.2 x.2.1)*
      (T *ᵥ (fun z => (originalDecoderRetainedPauli clear *ᵥ ξ) (A,B,z))) x.2.2 =
    s * (cvqcPrivate6_registerPadPhase d x.1 * ((cvqcPrivate6_registerPadPhase o.1 D*cvqcPrivate6_registerPadPhase o.2 x.2.1)*
      (T *ᵥ fun z => ξ (cvqcPrivate6_registerPadPull π o.1 D,B,z)) x.2.2))
  rw [hOuter,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  let Y := (T *ᵥ fun z => ξ (cvqcPrivate6_registerPadPull π o.1 D,B,z)) x.2.2
  calc
    _ = (cvqcPrivate6_registerPadPhase o.1 x.1 * cvqcPrivate6_registerPadPhase clear A) * (cvqcPrivate6_registerPadPhase o.2 x.2.1 * Y) := by ring
    _ = _ := by rw [hPhase]; ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFinalKeys


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZGlobalPreparationLayout
open scoped Classical

/-- The final physical decoder key book uses the original retained
keys at unmeasured data positions, and the original receiver keys
updated by their own decoded Bell labels. -/
noncomputable def originalDecoderFinalKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (retained : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) : RegisterKeys v 42 :=
  (selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm
    (fun j => absorbLogicalFrame π (retained.2 j) (b j).1 (b j).2,retained.1)

private noncomputable def cvqcPrivate7_originalDecoderPrefixKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (b : Fin 11 → BellLabel) (n : ℕ) : RegisterKeys v 42 :=
  (selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm
    (fun j => if j.val < n then absorbLogicalFrame π (p j).2 (b j).1 (b j).2 else k (decoderHData j),
      fun i => k i.val)

private theorem cvqcPrivate7_originalDecoderPrefixKeys_step {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (b : Fin 11 → BellLabel) (j : Fin 11) :
    Function.update (cvqcPrivate7_originalDecoderPrefixKeys π k p b j.val) (decoderHData j)
      (absorbLogicalFrame π (p j).2 (b j).1 (b j).2) =
        cvqcPrivate7_originalDecoderPrefixKeys π k p b (j.val+1) := by
  let E := selectedRegister originalDecoderDataSlots (Pad (Positions v))
  let prior := cvqcPrivate7_originalDecoderPrefixKeys π k p b j.val
  let value := absorbLogicalFrame π (p j).2 (b j).1 (b j).2
  have hPrior (i : Fin 11) :
      prior (decoderHData i) = if i.val < j.val then absorbLogicalFrame π (p i).2 (b i).1 (b i).2 else k (decoderHData i) :=
    selectedRegister_symm_used originalDecoderDataSlots _ _ i
  have hOther (i : OriginalDecoderOutsideData) : prior i.val = k i.val :=
    selectedRegister_symm_unused originalDecoderDataSlots _ _ i
  apply E.injective
  change E (Function.update prior (decoderHData j) value) = E (E.symm _)
  rw [E.apply_symm_apply]
  apply Prod.ext
  · funext i
    change Function.update prior (decoderHData j) value (decoderHData i) =
      if i.val < j.val+1 then absorbLogicalFrame π (p i).2 (b i).1 (b i).2 else k (decoderHData i)
    by_cases hi : i = j
    · subst i
      rw [Function.update_self,if_pos (Nat.lt_succ_self j.val)]
    · have hNe : decoderHData i ≠ decoderHData j := fun h => hi (originalDecoderDataSlots.injective h)
      rw [Function.update_of_ne hNe,hPrior]
      have h : (i.val < j.val+1) ↔ i.val < j.val := by
        have hn : i.val ≠ j.val := fun h => hi (Fin.ext h)
        omega
      exact if_congr h.symm rfl rfl
  · funext i
    change Function.update prior (decoderHData j) value i.val = k i.val
    have hNe : i.val ≠ decoderHData j := fun h => i.2 ⟨j,h.symm⟩
    rw [Function.update_of_ne hNe,hOther]

private theorem cvqcPrivate7_decoderFramePrefix_resolved {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel)
    (h : ∀ j, decodeBell v π (k (decoderHData j)) (p j).1 (raw j) = some (b j)) (n : Fin 12) :
    ∃ c : ℂ, decoderFramePrefix π p raw k n = some (cvqcPrivate7_originalDecoderPrefixKeys π k p b n.val,c) := by
  induction n using Fin.induction with
  | zero =>
    refine ⟨1,?_⟩
    change some (k,1) = some (cvqcPrivate7_originalDecoderPrefixKeys π k p b 0,1)
    unfold cvqcPrivate7_originalDecoderPrefixKeys
    simp only [Nat.not_lt_zero,if_false]
    exact congrArg (fun k' : RegisterKeys v 42 => some (k',1))
      ((selectedRegister originalDecoderDataSlots (Pad (Positions v))).symm_apply_apply k).symm
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c * authenticatedHadamardCoeff v π (k (decoderHData j)) (p j).1 (p j).2 (raw j) (b j),?_⟩
    let prior := cvqcPrivate7_originalDecoderPrefixKeys π k p b j.val
    have hPrior : prior (decoderHData j) = k (decoderHData j) :=
      (selectedRegister_symm_used originalDecoderDataSlots _ _ j).trans (if_neg (Nat.lt_irrefl j.val))
    change ((decoderFramePrefix π p raw k j.castSucc).bind (decoderFrameStep π p raw j)) = _
    rw [hc,Option.bind_some]
    change decoderFrameStep π p raw j (prior,c) = _
    unfold decoderFrameStep
    dsimp only
    rw [hPrior,h j]
    change some (Function.update prior (decoderHData j) (absorbLogicalFrame π (p j).2 (b j).1 (b j).2),_) = _
    unfold prior
    rw [cvqcPrivate7_originalDecoderPrefixKeys_step]
    rfl

/-- With the original decoded Bell labels fixed, averaging the
consumed data and fresh-first pads leaves the same final key table. -/
theorem decoderFramePrefix_originalDecoderFinalKeys {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (b : Fin 11 → BellLabel)
    (h : decodeBellPairs v 11 π (fun j => k (decoderHData j)) (fun j => (p j).1) raw = some b) :
    ∃ c : ℂ, decoderFramePrefix π p raw k 11 =
      some (originalDecoderFinalKeys π (fun i => k i.val,fun j => (p j).2) b,c) := by
  have hLocal := (decodeBellPairs_eq_some v 11 π _ _ raw b).1 h
  obtain ⟨c,hc⟩ := cvqcPrivate7_decoderFramePrefix_resolved π k p raw b hLocal 11
  refine ⟨c,?_⟩
  rw [hc]
  congr 2
  unfold cvqcPrivate7_originalDecoderPrefixKeys originalDecoderFinalKeys
  congr 2
  funext j
  exact if_pos j.isLt

end QSampVerif.TriorthogonalCCZ

end


