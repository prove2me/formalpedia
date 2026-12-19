-- Prove2me | Definitions.hex_4f.hex_84.Def_CVQC_CCZ_44046a5aa7
-- name    : CVQC_CCZ_44046a5aa7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T08:01:09.206285+00:00
-- url     : https://prove2.me/theorems/4f843110-afb7-5831-8aa1-856d049258bc
-- title:
--   CCZ Original Forest Pure Native Read
-- statement:
--   - **CCZ Original Forest Pure Native Read.** At a fixed original selected raw path, extract the exact passive amplitude using an arbitrary representative of the consumed pad fibre.
--   - **CCZ Native Original Node Pauli Readout.** A fixed original Pauli cell collects the selected clear refinements at one literal node, including their exact output densities.
--   - **CCZ Original Forest Terminal Outside.** The complete original wire placement is fixed throughout the private foreground CCZ replay.
--   - **CCZ Original Forest Low Readout.** At a fixed admitted physical raw path, each low Pauli cell is an exact weighted sum of the original succeeding uniform-pad readouts.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead.lean), [Lem_QSampVerif_CCZNativeOriginalNodePauliReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePauliReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestTerminalOutside](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestTerminalOutside.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestLowReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestLowReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestPureOutside](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureOutside.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestVisibleState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestVisibleState.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead.lean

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

import Definitions.hex_98.hex_5f.Def_CVQC_CCZ_e2371ec910
import Definitions.hex_97.hex_34.Def_CVQC_CCZ_b329ca97cd
import Definitions.hex_9c.hex_e4.Def_CVQC_CCZ_34ebec9e63
import Definitions.hex_8b.hex_e0.Def_CVQC_Protocol_b3b7efe3e3
import Definitions.hex_ac.hex_0e.Def_CVQC_TargetCircuit_740e3ff6f5
import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83
import Definitions.hex_52.hex_13.Def_CVQC_CCZ_44c0afe4f6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureNativeRead


set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 16500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate1_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate1_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate1_Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate1_Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate1_Root R → CCZPublicMembers depth)
variable (j : cvqcPrivate1_Root R) (node : CCZTreeNode depth)

private abbrev cvqcPrivate1_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate1_Boundary (m : cvqcPrivate1_Root R → CCZPublicMembers depth) (past : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m past V x start gates reports split tracks lam C
private abbrev cvqcPrivate1_Pads (m : cvqcPrivate1_Root R → CCZPublicMembers depth) (past : ℕ) :=
  R.originalCCZForestSlots lam C past m → Pad (Positions v)

/-- At a fixed original selected raw path, extract the exact passive
amplitude using an arbitrary representative of the consumed pad fibre. -/
def pureNodeOutside (L : cvqcPrivate1_Boundary (V := V) (x := x) (start := start) (gates := gates) (reports := reports)
      (split := split) (tracks := tracks) (lam := lam) (C := C) R member (cvqcPrivate1_rank R j node))
    (seed : cvqcPrivate1_Pads (lam := lam) (C := C) R member (cvqcPrivate1_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate1_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate1_Fresh v lam ambient C)
    (retired : cvqcPrivate1_Root R → QState ambient) (blank : QState ambient)
    (a : R.OriginalCCZForestOutside (lam := lam) (C := C) member j node → Pad (Positions v)) : QState ambient :=
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let p := E.symm ((E seed).1,a)
  let B := (L.witness p).layout
  let k := cvqcPrivate1_rank R j node
  let Q := R.originalCCZReplayBlock B L.originalJobs j
  Q.originalArbitraryFrontierOutside (member j) gates reports B.keyDigits hSlots
    (R.originalCCZForestPaddedColumns member clear (occupiedPadValue p) j) (R.originalCCZTreePrefix k j)
    ((cczTreeNodeOrder depth).drop ((cczTreeNodeOrdinal node).val+1)) node (retired j)
      (R.originalCCZForestTreeExternalKet B L.originalJobs k member gates reports hSlots clear
        (occupiedPadValue p) order fresh retired blank j)

/-- The actual original accepted suffix of a pure forest expands over
literal raw transcripts and disclosed member choices, with independent
surviving pad tables and the genuine selected original node kernels. -/
theorem nativeReadout_average_pureNode {before after : List PreparationTreeKind} {O : Type*} [DecidableEq O]
    (L : cvqcPrivate1_Boundary (V := V) (x := x) (start := start) (gates := gates) (reports := reports)
      (split := split) (tracks := tracks) (lam := lam) (C := C) R member (cvqcPrivate1_rank R j node))
    (geom : L.HasGeometry) (Q : CCZGlobalPreparationLayout v depth ambient before after)
    (hChart : Q.place = (R.rootAt j).layout.place) (P : Prover) (remain : ℕ)
    (output : cvqcPrivate1_Pads (lam := lam) (C := C) R member (cvqcPrivate1_rank R j node) → Transcript → Option O)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hTape : ∀ p, (L.witness p).run.orders = FourRosterReplay.secrets (L.witness p).layout.tapes)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness q).layout.tapes)
    (clear : cvqcPrivate1_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate1_Fresh v lam ambient C)
    (retired : cvqcPrivate1_Root R → QState ambient) (blank : QState ambient)
    (hFresh : ∀ i : cvqcPrivate1_Root R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : cvqcPrivate1_Root R, (R.rootAt i).layout.TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (cvqcPrivate1_rank R j node) i) (retired i))
    (hBlank : ∀ i : cvqcPrivate1_Root R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ)
    (read : Path P (start+cvqcPrivate1_rank R j node*cvqcPrivate1_Rounds) cvqcPrivate1_Rounds → (m : cvqcPrivate1_Pick) →
      cvqcPrivate1_Pads (lam := lam) (C := C) R (currentMember R member j node m) (cvqcPrivate1_rank R j node+1) →
        Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let k := cvqcPrivate1_rank R j node
    let clock := start+k*cvqcPrivate1_Rounds
    let S := cvqcPrivate1_Pads (lam := lam) (C := C) R member k
    let chosen (m : cvqcPrivate1_Pick) := currentMember R member j node m
    let S' (m : cvqcPrivate1_Pick) := cvqcPrivate1_Pads (lam := lam) (C := C) R (chosen m) k
    let T (m : cvqcPrivate1_Pick) := cvqcPrivate1_Pads (lam := lam) (C := C) R (chosen m) (k+1)
    let E (m : cvqcPrivate1_Pick) := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) (chosen m) j node tracks
    let D (m : cvqcPrivate1_Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let A (m : cvqcPrivate1_Pick) := selectedFamily R member j node L m
    let z (m : cvqcPrivate1_Pick) : S' m := fun _ => ⟨0,0⟩
    let W (m : cvqcPrivate1_Pick) (a : Path P clock cvqcPrivate1_Rounds) := onNode R (chosen m) j node (A m) (z m) a
    let cipher (p : S) := G *ᵥ R.originalCCZForestPureKet (L.witness p).layout L.originalJobs k
      member gates reports hSlots clear (occupiedPadValue p) order fresh retired blank
    let child (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
    letI : Fintype S := Fintype.ofFinite _
    letI (m : cvqcPrivate1_Pick) : Fintype (T m) := Fintype.ofFinite _
    (∀ p (a : Path P clock cvqcPrivate1_Rounds),
      let τ := adaptiveResourceHistory P (L.witness p).next clock cvqcPrivate1_Rounds a (L.witness p).prior
      (L.witness p).run.stateAt split tracks start (V.msgBound x) τ = none →
        ∀ t, τ <+: t → output p t = none) →
    (∀ p (a : Path P clock cvqcPrivate1_Rounds) s,
      let w := L.witness p
      let τ := adaptiveResourceHistory P w.next clock cvqcPrivate1_Rounds a w.prior
      let e := R.originalCCZRootIndexEquiv w.run (L.originalJobs.trans w.jobs.symm)
      let j' := e j
      let m := cczStateMembers (j'.val*cczDistillationNodes depth) s.verifierState node
      let live := (w.run.originalCCZReplayBlock w.layout w.jobs j').liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (chosen m j)
      let q := selectedPadEquiv R member j node lam C m p
      w.run.stateAt split tracks start (V.msgBound x) τ = some s →
      read a m ((D m).symm (live,(E m q).2)) = nativeAcceptedOutputLinear P w.next (output p) (clock+cvqcPrivate1_Rounds) remain τ) →
    (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
      nativeAcceptedOutputLinear P (L.witness p).next (output p) clock (cvqcPrivate1_Rounds+remain) (L.witness p).prior
        (amplitudeDensity (cipher p)) =
      ∑ a : Path P clock cvqcPrivate1_Rounds, ∑ m : cvqcPrivate1_Pick, ∑ b : cvqcPrivate1_Labels, if (W m a).selected b then
        (Fintype.card (T m) : ℂ)⁻¹ • ∑ q : T m,
          read a m q (Q.originalNodePhysicalOutsideExpansion node (chosen m j) split tracks R.π (V.msgBound x)
            (W m a).publicFields b G (D m q).1 child
            (pureNodeOutside R (chosen m) j node (A m) (z m) hSlots clear order fresh retired blank (D m q).2))
        else 0 := by
  intro k clock S chosen S' T E D A z W cipher child
  letI : Fintype S := Fintype.ofFinite _
  letI (m : cvqcPrivate1_Pick) : Fintype (T m) := Fintype.ofFinite _
  intro hReject hRead
  let rd (a : Path P clock cvqcPrivate1_Rounds) (m : cvqcPrivate1_Pick) (q : S' m) (l : RegisterKeys v 3) := read a m ((D m).symm (l,(E m q).2))
  have hMean := nativeReadout_average_node R member j node L P output remain cipher rd hReject hRead
  refine hMean.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro m _
  let e := selectedPadEquiv R member j node lam C m
  have hW (q : S' m) : (A m).witness q = L.witness (e.symm q) :=
    (congrArg (A m).witness (e.apply_symm_apply q).symm).trans
      (selectedFamily_witness R member j node L m (e.symm q))
  have hGeom : (A m).HasGeometry := fun q => by rw [hW q]; exact geom _
  have hRet' (i : cvqcPrivate1_Root R) := R.originalCCZForestResidue_of_pastMembers k member (chosen m)
    (currentMember_past R member j node m) i (retired i) (hRet i)
  have hKet (q : S' m) : R.originalCCZForestPureKet (A m |>.witness q).layout (A m).originalJobs k
      (chosen m) gates reports hSlots clear (occupiedPadValue q) order fresh retired blank =
      R.originalCCZForestPureKet (L.witness (e.symm q)).layout L.originalJobs k member gates reports
        hSlots clear (occupiedPadValue (e.symm q)) order fresh retired blank := by
    rw [hW q]
    have he : memberPadEquiv (lam := lam) (C := C) R member (chosen m)
        (currentMember_past R member j node m) (e.symm q) = q := e.apply_symm_apply q
    simpa only [he] using pureKet_member R member (chosen m) (currentMember_past R member j node m)
      (L.witness (e.symm q)).layout L.originalJobs gates reports hSlots clear (e.symm q) order fresh retired blank
  have hMean' := selectedNode_average_of_pureKet R (chosen m) j node Q hChart (A m) hGeom a (z m) hSlots hUse hSyn hBell
    (fun q => by rw [hW q]; exact hCode _) (fun q => by rw [hW q]; exact hTape _)
    (fun q => by rw [hW q,hW (z m)]; exact hOrder _ _) clear order fresh retired blank hFresh hRet' hBlank G (read a m)
  refine Eq.trans ?_ hMean'
  apply congrArg ((_ : ℂ) • ·)
  apply Finset.sum_congr rfl
  intro q _
  have hs := congrArg (G *ᵥ ·) (hKet q).symm
  exact congrArg (fun ψ => (onNode R (chosen m) j node (A m) q a).readout ψ (rd a m q)) hs

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodePauliReadout


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate2_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate2_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- A fixed original Pauli cell collects the selected clear refinements
at one literal node, including their exact output densities. -/
def originalNodePauliReadout {n : ℕ} {Y : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) (keep : cvqcPrivate2_Labels → Prop) : Y :=
  let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let Q := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
    (P.originalNodeEncoderOuter node member split tr F G)
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
  ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : cvqcPrivate2_Outcomes v split tr π raw b,
    ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
      read (P.originalNodeOutsideBellSlice node member split tr π cap (originalNodeFieldSuffix F 143) raw b
        q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) Q live ψ out) else 0

/-- A selected original node averaged on its independent next pad tape
is a sum over the same original Pauli cells, with zero if any original
native raw-width guard fails. -/
theorem originalNodeSelectedPauliReadout_eq {n : ℕ} {Y T : Type*} [Fintype T]
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    [AddCommMonoid Y] [Module ℂ Y]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : T → RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : T → QState ambient)
    (read : T → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] Y) (keep : cvqcPrivate2_Labels → Prop) :
    let U := ∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length
    let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
    let B := ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take cap).length
    let avg (f : T → Y) := (Fintype.card T : ℂ)⁻¹ • ∑ t, f t
    (∑ b : cvqcPrivate2_Labels, if keep b then avg (fun t => read t
      (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G (live t) ψ (out t))) else 0) =
      if (U ∧ S) ∧ B then ∑ q : cvqcPrivate2_Mask v, ∑ s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v, ∑ d : OriginalDecoderPauliTape v,
        avg (fun t => P.originalNodePauliReadout node member split tr π cap F q s d G (live t) ψ (out t) (read t) keep)
      else 0 := by
  intro U S B avg
  let f (b : cvqcPrivate2_Labels) (t : T) := read t (P.originalNodePhysicalOutsideExpansion node member split tr π cap F b G (live t) ψ (out t))
  have hSum :
      (∑ b : cvqcPrivate2_Labels, if keep b then avg (f b) else 0) = avg (fun t => ∑ b, if keep b then f b t else 0) := by
    unfold avg
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : keep b <;> simp only [hb,if_true,if_false,Finset.sum_const_zero,smul_zero]
  refine hSum.trans ?_
  have hPoint (t : T) := P.originalNodePhysicalOutsideExpansion_grouped node member split tr π cap F G
    (live t) ψ (out t) (read t) keep
  let g (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v) (t : T) :=
    P.originalNodePauliReadout node member split tr π cap F q s d G (live t) ψ (out t) (read t) keep
  change ∀ t : T, (∑ b : cvqcPrivate2_Labels, if keep b then f b t else 0) =
    if U ∧ S then ∑ q, ∑ s, ∑ d, g q s d t else 0 at hPoint
  simp only [hPoint]
  by_cases hUS : U ∧ S
  · simp only [hUS,if_true,true_and]
    by_cases hB : B
    · simp only [hB,if_true,avg]
      rw [Finset.sum_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm,Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm,Finset.smul_sum]
    · simp only [hB,if_false]
      have hz (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v) (t : T) : g q s d t = 0 := by
        unfold g originalNodePauliReadout
        simp only [P.originalNodeOutsideBellSlice_eq_zero_of_width node member split tr π cap
          (originalNodeFieldSuffix F 143) _ _ _ _ _ _ _ _ _ _ _ _ _ hB,map_zero,ite_self,Finset.sum_const_zero]
      simp only [hz,avg,Finset.sum_const_zero,smul_zero]
  · simp only [hUS,if_false,false_and,avg,Finset.sum_const_zero,smul_zero]

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTerminalOutside


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

variable {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient)
    (B : TargetAcceptedLayout (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (hDepth : 0 < cvqcPrivate3_D lam C) (s : NativeCCZKeyState (cvqcPrivate3_V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate3_D lam C))

/-- The complete original wire placement is fixed throughout the
private foreground CCZ replay. -/
theorem targetOriginalCCZForestPlace_eq_of_state (t : NativeCCZKeyState (cvqcPrivate3_V lam C)) :
    R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s =
      R.targetOriginalCCZForestPlace B hJobs hRoster hDepth t := by
  apply Function.Embedding.ext
  rintro ⟨⟨j,a⟩|a,u⟩
  · rfl
  · exact congrArg
      (fun f : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate3_V lam C) ↪ Fin ambient => f (a,u))
      (targetOriginalFreshPacketPlacement_eq_of_state B R hJobs hRoster hDepth s t)

/-- The original terminal target exterior reads the exact carried
retired forest column on the same physical coordinate. -/
theorem originalCCZForestExterior_target_at
    (retired : Fin (cczRootJobIndices R.jobs).length → QState ambient) (blank : QState ambient)
    (hRetired : ∀ j : Fin (cczRootJobIndices R.jobs).length,
      (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (member j) (R.originalCCZTreePrefix R.nodes j) (retired j))
    (hMember : ∀ j, member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate3_D lam C)) s.verifierState (cczTreeRoot hDepth)) :
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMember
    let ξ := R.originalCCZForestExterior final retired blank
    SupportedAwayFrom (Set.range final) blank → ∀ x : Qubits ambient,
      (∏ j, retired j x) * blank x = targetPlacedFrontierOutside chart final hRange ξ (fun w => x w.val) := by
  intro geom final chart hRange ξ hBlank x
  have h := R.originalCCZForestExterior_at B hJobs hRoster (targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s)
    (targetOriginalFreshPacketPlacement_disjoint B R hJobs hRoster hDepth s) R.nodes le_rfl member retired blank hRetired hBlank x
  exact h.symm.trans (congrArg ξ (funext (ambientPacketBasis_unused final x)))

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestLowReadout


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 17000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate4_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate4_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate4_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate4_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate4_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate4_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate4_Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate4_Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate4_Root R → CCZPublicMembers depth)
variable (j : cvqcPrivate4_Root R) (node : CCZTreeNode depth)

private abbrev cvqcPrivate4_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate4_Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

/-- At a fixed admitted physical raw path, each low Pauli cell is an
exact weighted sum of the original succeeding uniform-pad readouts. -/
theorem originalSelectedLowCell_read_next {before after : List PreparationTreeKind} {Y : Type*}
    [AddCommMonoid Y] [Module ℂ Y]
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hChart : Q.place = (R.rootAt j).layout.place)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate4_rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry)
    (T : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate4_rank R j node+1) V x start gates reports split tracks lam C)
    (rawPath : Path P (start+cvqcPrivate4_rank R j node*cvqcPrivate4_Rounds) cvqcPrivate4_Rounds) (replay : ReplaysNode R member j node L T rawPath)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hCode : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p q, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness q).layout.tapes)
    (seed : cvqcPrivate4_Pads R member lam C (cvqcPrivate4_rank R j node))
    (clear : cvqcPrivate4_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate4_Fresh v lam ambient C)
    (retired : cvqcPrivate4_Root R → QState ambient) (blank : QState ambient)
    (hRet : (R.rootAt j).layout.TreeResidueSupported (member j) (R.originalCCZTreePrefix (cvqcPrivate4_rank R j node) j) (retired j))
    (F : NativePacketPathFields P.n) (q : cvqcPrivate4_Mask v) (s : cvqcPrivate4_Syn v × cvqcPrivate4_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Option (Fin 14))
    (hClean : ∀ i, bad = some i → ∀ a ≠ i, clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hLow : originalCCZNodeLow v split q s d bad) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (opened : OriginalNodeOpenedKeys v) (nodeOrder : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (keep : cvqcPrivate4_Labels → Prop)
    (read : cvqcPrivate4_Pads R member lam C (cvqcPrivate4_rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] Y) :
    let k := cvqcPrivate4_rank R j node
    let cap := V.msgBound x
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let cc (a : Fin 14) := clear j (node.childSource a)
    let ψ (x : Fin 14 → RegisterBasis v 3) := ∏ a, cc a (x a)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let out := pureNodeOutside R member j node L seed hSlots clear order fresh retired blank
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tailReport := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (member j) split tracks cap F q s d G bad
    let K (i : cvqcPrivate4_Inactive v) (l : SyndromeRetiredBank v) (a : cvqcPrivate4_Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (member j) split tracks records tailReport M i l a
    let W := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d cc keep (bad := bad)
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d cc fallback (bad := bad)
    let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad) :=
      Function.update clear j (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : cvqcPrivate4_Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate member j node Q split tracks retired (records,tailReport,i,l)
    letI : Fintype (cvqcPrivate4_Pads R member lam C (k+1)) := Fintype.ofFinite _
    let inv := (Fintype.card (cvqcPrivate4_Pads R member lam C (k+1)) : ℂ)⁻¹
    (∀ p : cvqcPrivate4_Pads R member lam C (k+1),
      SupportedAwayFrom (Set.range (Q.fullBankPlace node (member j))) (out (D p).2)) →
    inv • (∑ p : cvqcPrivate4_Pads R member lam C (k+1),
      Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D p).1 ψ (out (D p).2) (read p) keep) =
      ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad, (↑(W h) : ℂ) • ∑ i, ∑ l, ∑ a,
        inv • ∑ p : cvqcPrivate4_Pads R member lam C (k+1), read p (amplitudeDensity (K i l a *ᵥ
          R.originalCCZForestPureKet (T.witness p).layout T.originalJobs (k+1) member gates reports hSlots
            (clear' h) (occupiedPadValue p) order fresh (retired' i l) blank)) := by
  intro k cap raw cc ψ D out records tailReport M K W parent clear' retired'
  letI : Fintype (cvqcPrivate4_Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro inv hOut
  have hNext := originalOutsideParentRows_read_next R member j node Q hChart L geom T rawPath replay hSlots hCode hOrder
    seed clear order fresh retired blank hRet parent W records tailReport M read
  refine Eq.trans ?_ hNext
  apply congrArg (inv • ·)
  apply Finset.sum_congr rfl
  intro p _
  have hLowCells := Q.originalNodeOutsideLowRows_eq node (member j) split tracks R.π cap F q s d aux cc bad hClean
    (D p).1 G hLow opened nodeOrder fallback hFallback (out (D p).2) (hOut p) keep
  have hCell := congrArg (read p) hLowCells
  refine Eq.trans ?_ hCell
  simp only [originalNodePauliReadout,map_sum,apply_ite,map_zero,ψ]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureOutside


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 14800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate5_Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate5_Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate5_Root R → CCZPublicMembers depth)
variable (j : cvqcPrivate5_Root R) (node : CCZTreeNode depth)

private abbrev cvqcPrivate5_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate5_Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

/-- The exact passive original amplitude is independent of every wire in
the current node's original physical bank. -/
theorem pureNodeOutside_supported {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout v depth ambient before after) (hChart : Q.place = (R.rootAt j).layout.place)
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate5_rank R j node) V x start gates reports split tracks lam C)
    (geom : L.HasGeometry) (seed : cvqcPrivate5_Pads R member lam C (cvqcPrivate5_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate5_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate5_Fresh v lam ambient C)
    (retired : cvqcPrivate5_Root R → QState ambient) (blank : QState ambient)
    (hFresh : ∀ i : cvqcPrivate5_Root R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : cvqcPrivate5_Root R, (R.rootAt i).layout.TreeResidueSupported (member i)
      (R.originalCCZTreePrefix (cvqcPrivate5_rank R j node) i) (retired i))
    (hBlank : ∀ i : cvqcPrivate5_Root R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (a : R.OriginalCCZForestOutside (lam := lam) (C := C) member j node → Pad (Positions v)) :
    SupportedAwayFrom (Set.range (Q.fullBankPlace node (member j)))
      (pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a) := by
  let k := cvqcPrivate5_rank R j node
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let p := E.symm ((E seed).1,a)
  let B := (L.witness p).layout
  let A := R.originalCCZReplayBlock B L.originalJobs j
  have place (i : cvqcPrivate5_Root R) : (R.originalCCZReplayBlock B L.originalJobs i).place = (R.rootAt i).layout.place :=
    replayBlock_place_eq L geom hSlots p i
  have hABA : A.fullBankPlace node (member j) = Q.fullBankPlace node (member j) := by
    unfold fullBankPlace
    rw [place j,hChart]
  have hRet' (i : cvqcPrivate5_Root R) : (R.originalCCZReplayBlock B L.originalJobs i).TreeResidueSupported (member i)
      (R.originalCCZTreePrefix k i) (retired i) := by
    simpa only [TreeResidueSupported,RetiredAgree,place i] using hRet i
  let ext := R.originalCCZForestTreeExternalKet B L.originalJobs k member gates reports hSlots clear
    (occupiedPadValue p) order fresh retired blank j
  have hDisjoint (i t : cvqcPrivate5_Root R) (hne : i ≠ t) :
      Disjoint (Set.range (R.originalCCZReplayBlock B L.originalJobs i).place)
        (Set.range (R.originalCCZReplayBlock B L.originalJobs t).place) := by
    rw [place i,place t]
    exact R.rootAt_disjoint i t hne
  have hExt : A.TreeExternal (member j) ext := by
    have ha := R.originalCCZForestTreeExternalKet_away_of_disjoint B L.originalJobs hDisjoint k member gates reports hSlots
      clear (occupiedPadValue p) order fresh (fun i => by rw [place i]; exact hFresh i) retired blank hRet' j
      (by rw [place j]; exact hBlank j)
    intro n x y hab
    apply ha x y
    intro wire hw
    exact hab wire (by rintro ⟨z,u,_,rfl⟩; exact hw ⟨(z,u),rfl⟩)
  have hs := (A.originalArbitraryFrontier_cut (member j) gates reports B.keyDigits hSlots
    (R.originalCCZForestPaddedColumns member clear (occupiedPadValue p) j)
    (R.originalCCZTreePrefix_next node (j := j)).1 (retired j) ext (hRet' j) hExt).1
  rw [← hABA]
  exact hs

/-- Every original passive pad word acts on the same normalized plain
outside column and the same retired reference, on the disclosed chart. -/
theorem pureNodeOutside_uniform_of_recorded
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate5_rank R j node) V x start gates reports split tracks lam C)
    (seed : cvqcPrivate5_Pads R member lam C (cvqcPrivate5_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hBlock : ∀ p i, (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).place = (R.rootAt i).layout.place)
    (hAux : ∀ p i n, n ∈ R.originalCCZTreeRest (cvqcPrivate5_rank R j node) i → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).originalPacketPad (.inr (n,a))
        (L.witness p).layout.keyDigits = occupiedPadValue p (.inl (i,.inr (n,a))))
    (clear : cvqcPrivate5_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate5_Fresh v lam ambient C)
    (retired : cvqcPrivate5_Root R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate5_Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (cvqcPrivate5_rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : cvqcPrivate5_Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u)) :
    let k := cvqcPrivate5_rank R j node
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let out := R.originalCCZForestPlaceOn place J
    let ξ := R.originalCCZForestExterior all retired blank
    let B := (L.witness seed).layout
    let φ := R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B L.originalJobs member j node gates reports hSlots clear order)
    let key : (J → Pad (Positions v)) ≃ RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
      Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)
    (∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 = (∏ i : cvqcPrivate5_Root R, retired i x) * blank x) →
    nativePlainMass φ = 1 ∧ ∀ a x,
      pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a x =
        (packetBankPadMatrix R.π (key a) *ᵥ φ) (ambientPacketBasis out x).1 * ξ (ambientPacketBasis all x).2 := by
  intro k J all out ξ B φ key hξ
  refine ⟨R.originalCCZForestPreparedOutsideProduct_weight B L.originalJobs member j node gates reports hSlots clear order leaf hClear,?_⟩
  intro a x
  let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
  let p := E.symm ((E seed).1,a)
  let A := (L.witness p).layout
  let H := R.originalCCZForestOutsideGroupIndex (lam := lam) (C := C) member j node
  let I := R.originalCCZForestSlotsIndex J
  let G := R.originalCCZForestOutsideGroupEquiv (lam := lam) (C := C) member j node
  have hp : (E p).2 = a := congrArg Prod.snd (E.apply_symm_apply _)
  have hVal (z : J) : occupiedPadValue p z.val = a z := by
    have hz := (R.originalCCZForestCutPadEquiv_apply (lam := lam) (C := C) member j node tracks p).2.2 z
    change (E p).2 z = p ⟨z.val,z.2.1⟩ at hz
    rw [hp] at hz
    exact (occupiedPadValue_at p ⟨z.val,z.2.1⟩).trans hz.symm
  have hKey (r : Fin (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node)) :
      occupiedPadValue p (R.originalCCZForestOutsideGroupSlot (H.symm r)) = key a r := by
    have hz : G (H.symm r) = I.symm r := G.apply_symm_apply (I.symm r)
    change occupiedPadValue p (G (H.symm r)).val = a (I.symm r)
    exact (hVal _).trans (congrArg a hz)
  let old := R.originalCCZForestPreparedOutsideGroup A L.originalJobs member j node gates reports hSlots clear order
  let new := R.originalCCZForestPreparedOutsideGroup B L.originalJobs member j node gates reports hSlots clear order
  have hGroups : old = new := by
    funext g
    rcases g with (⟨i,c⟩|⟨i,n,z⟩)|c
    · rfl
    · exact congrArg (fun o => originalAuxRootBareColumn v o z)
        (replayBlock_auxOrder_eq L hSlots p seed i (hOrder p) n.1 z)
    · rfl
  have hTree (i : cvqcPrivate5_Root R) q u : place (.inl (i,q),u) = (R.originalCCZReplayBlock A L.originalJobs i).place (q,u) := by
    rw [hBlock p i]
    exact hPlace i q u
  have hCipher := R.originalCCZForestPreparedOutsideProduct_cipher_at A L.originalJobs (code p) member j node gates reports
    hSlots clear order fresh place hTree hFresh (occupiedPadValue p)
    (fun i n hn z => (hAux p i n hn z).symm) x
  dsimp only at hCipher
  have hPhi : R.originalCCZForestOutsideClearProduct member j node old = φ :=
    congrArg (R.originalCCZForestOutsideClearProduct member j node) hGroups
  rw [funext hKey, hPhi] at hCipher
  have hKet := R.originalCCZForestTreeOutsideKet_eq_groupProduct A L.originalJobs member j node gates reports hSlots
    clear (occupiedPadValue p) order fresh retired blank x
  exact hKet.trans (congrArg₂ (· * ·) hCipher.symm (hξ x).symm)

/-- Every original passive pad word acts on the same normalized plain
outside column and the same retired reference, on the disclosed chart. -/
theorem pureNodeOutside_uniform
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate5_rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry) (seed : cvqcPrivate5_Pads R member lam C (cvqcPrivate5_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate5_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate5_Fresh v lam ambient C)
    (retired : cvqcPrivate5_Root R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate5_Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (cvqcPrivate5_rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : cvqcPrivate5_Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u)) :
    let k := cvqcPrivate5_rank R j node
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let out := R.originalCCZForestPlaceOn place J
    let ξ := R.originalCCZForestExterior all retired blank
    let B := (L.witness seed).layout
    let φ := R.originalCCZForestOutsideClearProduct member j node
      (R.originalCCZForestPreparedOutsideGroup B L.originalJobs member j node gates reports hSlots clear order)
    let key : (J → Pad (Positions v)) ≃ RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
      Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)
    (∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 = (∏ i : cvqcPrivate5_Root R, retired i x) * blank x) →
    nativePlainMass φ = 1 ∧ ∀ a x,
      pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a x =
        (packetBankPadMatrix R.π (key a) *ᵥ φ) (ambientPacketBasis out x).1 * ξ (ambientPacketBasis all x).2 :=
  pureNodeOutside_uniform_of_recorded R member j node L seed hSlots
    (replayBlock_place_eq L geometry hSlots) (replayBlock_recordedAux L geometry hSlots)
    clear order fresh retired blank leaf hClear code hOrder place hPlace hFresh

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleState


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate6_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate6_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate6_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate6_Roots R → Fin (14^depth) → Bool

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) (P : Prover)

/-- At each physical cut the original transcript, disclosed members,
retired physical records, and common ciphertext depend only on the
visible raw and Pauli history. -/
structure OriginalCCZForestVisibleState where
  prior : Transcript
  member : cvqcPrivate6_Roots R → CCZPublicMembers depth
  retired : cvqcPrivate6_Roots R → QState ambient
  operator : Matrix (Qubits P.n) (Qubits ambient) ℂ

variable {R P}

/-- The visible update at the given node on its selected original
physical chart. -/
def originalCCZForestVisibleAt
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (address : cvqcPrivate6_Roots R × CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    R.OriginalCCZForestVisibleState P :=
  let (j,node) := address
  let ⟨raw,pick,q,s,d,i,l,a⟩ := cell
  let member := currentMember R state.member j node pick
  let clock := start+k*cvqcPrivate6_Rounds
  let Q := (R.rootAt j).layout
  let command := Q.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap
  let F := NativePacketPathFields.adaptive P command clock cvqcPrivate6_Rounds raw state.prior
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm
    (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1) i)
  let tail := originalPlacedTailReports v cap F
  let M := Q.originalCCZNodeRetainedOperator node (member j) split tracks cap F q s d state.operator
    (R.originalCCZNodeBadIndex leaf j node)
  ⟨adaptiveResourceHistory P command clock cvqcPrivate6_Rounds raw state.prior, member,
    R.originalCCZForestRetiredUpdate member j node Q split tracks state.retired (records,tail,i,l),
    Q.originalNodeFrontierAmbientOperator node (member j) split tracks records tail M i l a⟩

/-- The deterministic visible step at the exact literal node clock. -/
def originalCCZForestVisibleStep
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    R.OriginalCCZForestVisibleState P :=
  originalCCZForestVisibleAt split tracks start gates reports cap leaf k (R.literalForestNodeEquiv.symm ⟨k,hk⟩) state cell

theorem originalCCZForestVisibleStep_member
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).member =
      currentMember R state.member address.1 address.2 cell.2.1 := by
  intro address
  change (originalCCZForestVisibleAt split tracks start gates reports cap leaf k address state cell).member = _
  obtain ⟨j,node⟩ := address
  obtain ⟨raw,pick,q,s,d,i,l,a⟩ := cell
  rfl

/-- Compose the original visible steps in child-first forest order. -/
def originalCCZForestVisibleState
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R)
    (initial : R.OriginalCCZForestVisibleState P) :
    (k : ℕ) → OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k → R.OriginalCCZForestVisibleState P
  | 0, () => initial
  | k+1, (p,a) =>
    let prev := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    if hk : k < R.nodes then originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk prev a else prev

theorem originalCCZForestVisibleStep_prior_length
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).prior.length =
      state.prior.length+cvqcPrivate6_Rounds := by
  obtain ⟨raw,pick,q,s,d,i,l,a⟩ := cell
  unfold originalCCZForestVisibleStep originalCCZForestVisibleAt
  generalize R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,node⟩ := address
  exact adaptiveResourceHistory_length P _ _ _ raw state.prior

theorem originalCCZForestVisibleState_prior_length
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (hInitial : initial.prior.length = start)
    (k : ℕ) (hk : k ≤ R.nodes) (p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k) :
    (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p).prior.length =
      start+k*cvqcPrivate6_Rounds := by
  induction k with
  | zero => rcases p with ⟨⟩; simpa only [originalCCZForestVisibleState,Nat.zero_mul,Nat.add_zero] using hInitial
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have h : k < R.nodes := hk
    rw [originalCCZForestVisibleState,dif_pos h,originalCCZForestVisibleStep_prior_length,ih h.le p,Nat.succ_mul,Nat.add_assoc]

theorem originalCCZForestVisibleStep_past
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k)
    (i : cvqcPrivate6_Roots R) (node : CCZTreeNode depth) (h : (R.literalForestNodeEquiv (i,node)).val < k) :
    (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).member i node =
      state.member i node := by
  obtain ⟨raw,pick,q,s,d,a,l,b⟩ := cell
  generalize ha : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,t⟩ := address
  have hr : (R.literalForestNodeEquiv (j,t)).val = k :=
    congrArg Fin.val ((congrArg R.literalForestNodeEquiv ha).symm.trans (R.literalForestNodeEquiv.apply_symm_apply _))
  unfold originalCCZForestVisibleStep
  rw [ha]
  exact (currentMember_past R state.member j t pick i node (hr.symm ▸ h)).symm

/-- Each visible retirement preserves support on the exact already
consumed packets of the original forest. -/
theorem originalCCZForestVisibleStep_retired
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k)
    (hRet : ∀ i : cvqcPrivate6_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) :
    let next := originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell
    ∀ i : cvqcPrivate6_Roots R, (R.rootAt i).layout.TreeResidueSupported (next.member i)
      (R.originalCCZTreePrefix (k+1) i) (next.retired i) := by
  intro next i
  obtain ⟨raw,pick,q,s,d,a,l,b⟩ := cell
  generalize ha : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,node⟩ := address
  have hr : (R.literalForestNodeEquiv (j,node)).val = k :=
    congrArg Fin.val ((congrArg R.literalForestNodeEquiv ha).symm.trans (R.literalForestNodeEquiv.apply_symm_apply _))
  let member := currentMember R state.member j node pick
  have hRet' (u : cvqcPrivate6_Roots R) : (R.rootAt u).layout.TreeResidueSupported (member u)
      (R.originalCCZTreePrefix (R.literalForestNodeEquiv (j,node)).val u) (state.retired u) :=
    R.originalCCZForestResidue_of_pastMembers _ state.member member (currentMember_past R state.member j node pick) u _
      (hr.symm ▸ hRet u)
  have hAt : next = originalCCZForestVisibleAt split tracks start gates reports cap leaf k (j,node)
      state (raw,pick,q,s,d,a,l,b) :=
    congrArg (fun address => originalCCZForestVisibleAt split tracks start gates reports cap leaf k address state
      (raw,pick,q,s,d,a,l,b)) ha
  rw [hAt]
  dsimp only [originalCCZForestVisibleAt]
  have hPrefix := congrArg (fun rank => R.originalCCZTreePrefix (rank+1) i) hr
  rw [← hPrefix]
  exact R.originalCCZForestRetiredUpdate_supported member j node (R.rootAt j).layout rfl split tracks state.retired _ hRet' i

/-- A later visible cut only drops original live packet slots. -/
theorem originalCCZForestVisibleStep_live_subset {lam : ℕ} {C : TargetCircuit}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    R.originalCCZForestSlots lam C (k+1) (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell).member ⊆
      R.originalCCZForestSlots lam C k state.member := by
  obtain ⟨raw,pick,q,s,d,a,l,b⟩ := cell
  generalize ha : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = address
  obtain ⟨j,node⟩ := address
  have hr : (R.literalForestNodeEquiv (j,node)).val = k :=
    congrArg Fin.val ((congrArg R.literalForestNodeEquiv ha).symm.trans (R.literalForestNodeEquiv.apply_symm_apply _))
  let member := currentMember R state.member j node pick
  have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) _ state.member member
    (currentMember_past R state.member j node pick)
  have hs := (R.originalCCZForestSlots_succ_subset (lam := lam) (C := C) member j node).trans hSlots.symm.subset
  rw [hr] at hs
  simpa only [originalCCZForestVisibleStep,ha,originalCCZForestVisibleAt,member] using hs

theorem originalCCZForestVisibleState_retired
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (hRet : ∀ i : cvqcPrivate6_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i)) :
    ∀ (k : ℕ), k ≤ R.nodes → ∀ p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k,
    let state := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    ∀ i : cvqcPrivate6_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i) (R.originalCCZTreePrefix k i) (state.retired i) := by
  intro k
  induction k with
  | zero => intro _ p; rcases p with ⟨⟩; exact hRet
  | succ k ih =>
    intro hk p
    obtain ⟨p,a⟩ := p
    have hk' : k < R.nodes := hk
    simpa only [originalCCZForestVisibleState,dif_pos hk'] using
      originalCCZForestVisibleStep_retired split tracks start gates reports cap leaf k hk'
        (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p) a (ih hk'.le p)

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


