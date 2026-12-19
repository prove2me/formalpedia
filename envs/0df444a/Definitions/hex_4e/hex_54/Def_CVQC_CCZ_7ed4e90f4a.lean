-- Prove2me | Definitions.hex_4e.hex_54.Def_CVQC_CCZ_7ed4e90f4a
-- name    : CVQC_CCZ_7ed4e90f4a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:45:09.407468+00:00
-- url     : https://prove2.me/theorems/4e54a559-a6db-59cc-bb1b-7c3cd32cb027
-- title:
--   CCZ Native Original First High Readout
-- statement:
--   - **CCZ Native Original First High Readout.** The actual original Bell slice is a positive physical density for every fixed native raw and Pauli record, including short replies.
--   - **CCZ Original Forest Raw Average.** The exact original predecessor with the newly disclosed member filled in. Its occupied pad coordinates are still the same uniform tape.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalFirstHighReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestRawAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestRawAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighReadout.lean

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

import Definitions.hex_24.hex_ea.Def_CVQC_CCZ_ad078a6958
import Definitions.hex_8b.hex_e0.Def_CVQC_Protocol_b3b7efe3e3
import Definitions.hex_52.hex_13.Def_CVQC_CCZ_44c0afe4f6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighReadout


set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 9600
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate1_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate1_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate1_Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate1_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The actual original Bell slice is a positive physical density for
every fixed native raw and Pauli record, including short replies. -/
theorem originalNodeFrontierBellSlice_posSemidef {n : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : cvqcPrivate1_Mask v) (y : cvqcPrivate1_Outcomes v split tr π raw b) (s : cvqcPrivate1_Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : cvqcPrivate1_Use v) (tail : cvqcPrivate1_Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external : QState ambient) :
    (P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y s
      decoded d records tail Q k ψ column done future ρ external).PosSemidef := by
  unfold originalNodeFrontierBellSlice originalNodeFrontierParentRow
  repeat' (apply Matrix.posSemidef_sum; intro _ _)
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Positive original Bell slices on the common physical ciphertext chart. -/
theorem originalNodeOutsideBellSlice_posSemidef {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : cvqcPrivate1_Mask v) (y : cvqcPrivate1_Outcomes v split tr π raw b) (s : cvqcPrivate1_Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : cvqcPrivate1_Use v) (tail : cvqcPrivate1_Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (out : QState ambient) :
    (P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y s
      decoded d records tail Q k ψ out).PosSemidef := by
  unfold originalNodeOutsideBellSlice originalNodeOutsideParentRow
  repeat' (apply Matrix.posSemidef_sum; intro _ _)
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- Keeping the genuine native verifier continuation on a first-high
slice charges no more than the exact original stopped trace. -/
theorem originalNodeFrontierBellSlice_acceptedMass_le {O : Type*} [Fintype O] [DecidableEq O]
    (prover : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (clock remain : ℕ) (prior : Transcript)
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields prover.n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (q : cvqcPrivate1_Mask v) (y : cvqcPrivate1_Outcomes v split tr π raw b) (s : cvqcPrivate1_Syn v)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : cvqcPrivate1_Use v) (tail : cvqcPrivate1_Tail v) (Q : Matrix (Qubits prover.n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (k : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external : QState ambient) :
    let X := P.originalNodeFrontierBellSlice node member gates reports hDigits hSlots split tr π cap F raw b q y s
      decoded d records tail Q k ψ column done future ρ external
    (∀ o, 0 ≤ (nativeAcceptedOutputLinear prover next output clock remain prior X o).re) ∧
    (∑ o, (nativeAcceptedOutputLinear prover next output clock remain prior X o).re) ≤ X.trace.re := by
  intro X
  have hX := P.originalNodeFrontierBellSlice_posSemidef node member gates reports hDigits hSlots split tr π cap F
    raw b q y s decoded d records tail Q k ψ column done future ρ external
  exact ⟨nativeAcceptedOutput_nonneg prover next output clock remain prior X hX,
    nativeAcceptedOutput_total_le prover next output clock remain prior X hX⟩

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestRawAverage


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 11600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate2_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate2_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate2_Pick := Fin 14 → Fin 3 → Bool

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate2_Roots R → CCZPublicMembers depth)
variable (j : cvqcPrivate2_Roots R) (node : CCZTreeNode depth)

noncomputable section

private abbrev cvqcPrivate2_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate2_clock (start : ℕ) := start+cvqcPrivate2_rank R j node*cvqcPrivate2_Rounds
private abbrev cvqcPrivate2_OldPads (lam : ℕ) (C : TargetCircuit) :=
  R.originalCCZForestSlots lam C (cvqcPrivate2_rank R j node) member → Pad (Positions v)
private abbrev cvqcPrivate2_ChoicePads (lam : ℕ) (C : TargetCircuit) (m : cvqcPrivate2_Pick) :=
  R.originalCCZForestSlots lam C (cvqcPrivate2_rank R j node) (currentMember R member j node m) → Pad (Positions v)

variable (B : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate2_rank R j node) V x start gates reports split tracks lam C)

/-- The exact original predecessor with the newly disclosed member
filled in. Its occupied pad coordinates are still the same uniform tape. -/
def selectedFamily (m : cvqcPrivate2_Pick) :
    OriginalCCZPhysicalBoundaryFamily R (currentMember R member j node m) (cvqcPrivate2_rank R j node)
      V x start gates reports split tracks lam C :=
  B.withMember R member (currentMember R member j node m) (currentMember_past R member j node m)

def selectedPadEquiv (lam : ℕ) (C : TargetCircuit) (m : cvqcPrivate2_Pick) :
    cvqcPrivate2_OldPads R member j node lam C ≃ cvqcPrivate2_ChoicePads R member j node lam C m :=
  memberPadEquiv (lam := lam) (C := C) R member (currentMember R member j node m) (currentMember_past R member j node m)

theorem selectedFamily_witness (m : cvqcPrivate2_Pick) (p : cvqcPrivate2_OldPads R member j node lam C) :
    (selectedFamily R member j node B m).witness (selectedPadEquiv R member j node lam C m p) = B.witness p :=
  B.withMember_witness R member (currentMember R member j node m) (currentMember_past R member j node m) p

private theorem cvqcPrivate2_selectedFamily_node_eq {P : Prover}
    (m : cvqcPrivate2_Pick) (p : cvqcPrivate2_OldPads R member j node lam C) (a : Path P (cvqcPrivate2_clock R j node start) cvqcPrivate2_Rounds) :
    let chosen := currentMember R member j node m
    let W := B.witness p
    let hJobs := B.originalJobs.trans W.jobs.symm
    let e := R.originalCCZRootIndexEquiv W.run hJobs
    let hRank := R.literalForestNodeEquiv_of_jobs W.run hJobs j node
    ∀ hMem : ∀ i n, (W.run.literalForestNodeEquiv (i,n)).val < cvqcPrivate2_rank R j node → W.member i n = chosen (e.symm i) n,
    onNode R chosen j node (selectedFamily R member j node B m) (selectedPadEquiv R member j node lam C m p) a =
      W.onNode P (e j) node hRank (chosen ∘ e.symm) hMem a := by
  intro chosen W hJobs e hRank hMem
  rfl

set_option linter.style.haveILetI false in
/-- The actual original 154-round chronology partitions the occupied
pad average by raw path and disclosed physical member. Each resulting
cell is read on the same family as the exact selected-node pad expansion. -/
theorem nativeReadout_average_node {O : Type*} [DecidableEq O]
    (P : Prover) (output : cvqcPrivate2_OldPads R member j node lam C → Transcript → Option O)
    (remain : ℕ) (ψ : cvqcPrivate2_OldPads R member j node lam C → QState P.n)
    (read : Path P (cvqcPrivate2_clock R j node start) cvqcPrivate2_Rounds → (m : cvqcPrivate2_Pick) → cvqcPrivate2_ChoicePads R member j node lam C m → RegisterKeys v 3 →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let S := cvqcPrivate2_OldPads R member j node lam C
    let clock := cvqcPrivate2_clock R j node start
    let W (p : S) := B.witness p
    letI : Fintype S := Fintype.ofFinite _
    letI (m : cvqcPrivate2_Pick) : Fintype (cvqcPrivate2_ChoicePads R member j node lam C m) := Fintype.ofFinite _
    (∀ p (a : Path P clock cvqcPrivate2_Rounds),
      let τ := adaptiveResourceHistory P (W p).next clock cvqcPrivate2_Rounds a (W p).prior
      (W p).run.stateAt split tracks start (V.msgBound x) τ = none →
        ∀ t, τ <+: t → output p t = none) →
    (∀ p (a : Path P clock cvqcPrivate2_Rounds) s,
      let w := W p
      let τ := adaptiveResourceHistory P w.next clock cvqcPrivate2_Rounds a w.prior
      let hJobs := B.originalJobs.trans w.jobs.symm
      let e := R.originalCCZRootIndexEquiv w.run hJobs
      let j' := e j
      let m := cczStateMembers (j'.val*cczDistillationNodes depth) s.verifierState node
      let live := (w.run.originalCCZReplayBlock w.layout w.jobs j').liveTreePad w.layout.keyDigits s ∘ node.retainedPacket
        (currentMember R member j node m j)
      w.run.stateAt split tracks start (V.msgBound x) τ = some s →
      read a m (selectedPadEquiv R member j node lam C m p) live =
        nativeAcceptedOutputLinear P w.next (output p) (clock+cvqcPrivate2_Rounds) remain τ) →
    (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
      nativeAcceptedOutputLinear P (W p).next (output p) clock (cvqcPrivate2_Rounds+remain) (W p).prior (amplitudeDensity (ψ p)) =
      ∑ a : Path P clock cvqcPrivate2_Rounds, ∑ m : cvqcPrivate2_Pick,
        (Fintype.card (cvqcPrivate2_ChoicePads R member j node lam C m) : ℂ)⁻¹ • ∑ q : cvqcPrivate2_ChoicePads R member j node lam C m,
          (onNode R (currentMember R member j node m) j node (selectedFamily R member j node B m) q a).readout
            (ψ ((selectedPadEquiv R member j node lam C m).symm q)) (read a m q) := by
  intro S k W hReject hRead
  letI : Fintype S := Fintype.ofFinite _
  letI (m : cvqcPrivate2_Pick) : Fintype (cvqcPrivate2_ChoicePads R member j node lam C m) := Fintype.ofFinite _
  have hRow (p : S) :
      nativeAcceptedOutputLinear P (W p).next (output p) k (cvqcPrivate2_Rounds+remain) (W p).prior (amplitudeDensity (ψ p)) =
      ∑ a : Path P k cvqcPrivate2_Rounds, ∑ m : cvqcPrivate2_Pick,
        (onNode R (currentMember R member j node m) j node (selectedFamily R member j node B m)
          (selectedPadEquiv R member j node lam C m p) a).readout
            (ψ p) (read a m (selectedPadEquiv R member j node lam C m p)) := by
    let w := W p
    let e := R.originalCCZRootIndexEquiv w.run (B.originalJobs.trans w.jobs.symm)
    let nmem (m : cvqcPrivate2_Pick) := currentMember R member j node m ∘ e.symm
    have hRank := R.literalForestNodeEquiv_of_jobs w.run (B.originalJobs.trans w.jobs.symm) j node
    have hMem (m : cvqcPrivate2_Pick) (i : cvqcPrivate2_Roots w.run) (n : CCZTreeNode depth)
        (h : (w.run.literalForestNodeEquiv (i,n)).val < cvqcPrivate2_rank R j node) : w.member i n = nmem m i n := by
      obtain ⟨j',rfl⟩ := e.surjective i
      have he := R.literalForestNodeEquiv_of_jobs w.run (B.originalJobs.trans w.jobs.symm) j' n
      have hja : (R.literalForestNodeEquiv (j',n)).val < cvqcPrivate2_rank R j node := he ▸ h
      have hm := (B.selected p j' n hja).trans (currentMember_past R member j node m j' n hja)
      simpa only [nmem,Function.comp_apply,Equiv.symm_apply_apply] using hm
    have hChosen (m : cvqcPrivate2_Pick) : nmem m (e j) node = m := by
      simpa only [nmem,Function.comp_apply,Equiv.symm_apply_apply] using currentMember_at R member j node m
    have hAfter (a : Path P k cvqcPrivate2_Rounds) (s : NativeCCZKeyState v)
        (hs : w.run.stateAt split tracks start (V.msgBound x)
          (adaptiveResourceHistory P w.next k cvqcPrivate2_Rounds a w.prior) = some s) :
        let m := cczStateMembers ((e j).val*cczDistillationNodes depth) s.verifierState node
        let live := (w.run.originalCCZReplayBlock w.layout w.jobs (e j)).liveTreePad w.layout.keyDigits s ∘ node.retainedPacket
          (nmem m (e j))
        read a m (selectedPadEquiv R member j node lam C m p) live =
          nativeAcceptedOutputLinear P w.next (output p) (k+cvqcPrivate2_Rounds) remain
            (adaptiveResourceHistory P w.next k cvqcPrivate2_Rounds a w.prior) := by
      simpa only [nmem,Function.comp_apply,Equiv.symm_apply_apply] using hRead p a s hs
    have h := w.nativeAcceptedOutput_node P (output p) remain (ψ p) (e j) node hRank nmem hMem hChosen
      (fun a m l => read a m (selectedPadEquiv R member j node lam C m p) l) (hReject p) hAfter
    refine h.trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ =>
      congrArg (fun nodeReplay => nodeReplay.readout (ψ p) (read a m (selectedPadEquiv R member j node lam C m p)))
        (cvqcPrivate2_selectedFamily_node_eq R member j node B m p a (hMem m)).symm
  simp only [hRow]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m _
  let e := selectedPadEquiv R member j node lam C m
  rw [← Fintype.card_congr e]
  apply congrArg ((_ : ℂ) • ·)
  let term (q : cvqcPrivate2_ChoicePads R member j node lam C m) :=
    (onNode R (currentMember R member j node m) j node (selectedFamily R member j node B m) q a).readout
      (ψ (e.symm q)) (read a m q)
  have hSum := Equiv.sum_comp e term
  refine Eq.trans ?_ hSum
  apply Finset.sum_congr rfl
  intro p _
  simp only [term,e.symm_apply_apply]
  rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end


