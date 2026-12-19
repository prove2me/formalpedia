-- Prove2me | Definitions.hex_97.hex_34.Def_CVQC_CCZ_b329ca97cd
-- name    : CVQC_CCZ_b329ca97cd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:47:39.60931+00:00
-- url     : https://prove2.me/theorems/973478f4-907d-5b46-b8a9-bfd225e1c16b
-- title:
--   CCZ Native Original Outside First High Readout
-- statement:
--   - **CCZ Native Original Outside First High Readout.** An actual-guarded linear continuation of one original first-high slice costs no more than its corresponding common physical reference.
--   - **CCZ Original Forest Pure Choice.** The pure state entering an original CCZ node is unchanged when its public member cells are filled after the previous boundary.
--   - **CCZ Native Original Node Closed Bell.** An incomplete original Bell word has no strict clear refinement, so its exact, potentially first-high physical slice vanishes.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOutsideFirstHighReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutsideFirstHighReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestPureChoice](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestPureChoice.lean), [Lem_QSampVerif_CCZNativeOriginalNodeClosedBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeClosedBell.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutsideFirstHighReadout.lean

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

import Definitions.hex_4e.hex_54.Def_CVQC_CCZ_7ed4e90f4a
import Definitions.hex_08.hex_48.Def_CVQC_CCZ_d62fa093f2
import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalOutsideFirstHighReadout


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Use := 14*10
private abbrev cvqcPrivate1_Load := L.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate1_Passive := L.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate1_Label (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate1_Use
private abbrev cvqcPrivate1_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient
private abbrev cvqcPrivate1_Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)
private abbrev cvqcPrivate1_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 cvqcPrivate1_Use

/-- An actual-guarded linear continuation of one original first-high
slice costs no more than its corresponding common physical reference. -/
theorem originalNodeOutsideFirstHighReadout_le {n roles outside later : ℕ} {O : Type*} [Fintype O]
    [Fintype (L.cvqcPrivate1_Load node member)] [DecidableEq (L.cvqcPrivate1_Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n) (bad : Fin 14)
    (q : cvqcPrivate1_Label v) (s : cvqcPrivate1_Syn v × cvqcPrivate1_Syn v) (d : OriginalDecoderPauliTape v)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (opened : Equiv.Perm (Positions v) → OriginalNodeOpenedKeys v) (order : Fin 14 → Fin 3 → Bool)
    (all : cvqcPrivate1_Placed v roles ambient) (future : cvqcPrivate1_Placed v outside ambient) (advance : cvqcPrivate1_Placed v later ambient)
    (hApart : Disjoint (Set.range (L.fullBankPlace node member)) (Set.range future))
    (hAll : Set.range all = Set.range (L.fullBankPlace node member) ∪ Set.range future)
    (hNext : Set.range advance = Set.range (L.originalNodeDecoderActivePlace node member) ∪ Set.range future)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, L.place (z,u) ∉ Set.range advance)
    (ψ : Equiv.Perm (Positions v) → RegisterBasis v outside → ℂ) (hNorm : ∀ π, nativePlainMass (ψ π) = 1)
    (ξ : AmbientPacketReference all → ℂ) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw j)).take cap).length)
    (π : Equiv.Perm (Positions v)) (hMagic : nativePlainMass (magic π) ≤ 1)
    (j : cvqcPrivate1_Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some j)
    (out : RegisterKeys v outside → QState ambient)
    (hOut : ∀ k, SupportedAwayFrom (Set.range (L.fullBankPlace node member)) (out k))
    (read : RegisterKeys v outside → RegisterKeys v 3 → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ k l (ρ : Matrix (Qubits n) (Qubits n) ℂ), ρ.PosSemidef → (∑ o, (read k l ρ o).re) ≤ ρ.trace.re)
    (keep : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel) → Prop) :
    let p := L.fullBankPlace node member
    let D := originalCCZOutsideReferenceEquiv p future all hApart hAll
    let BF := originalNodeFieldSuffix F 143
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let syn := (nativeOriginalSyndromeMaskEquiv v).symm s
    let Q := L.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (L.originalNodeEncoderOuter node member split tr F G)
    let child (a : Fin 14 → RegisterBasis v 3) := originalNodeOneBadChildColumn v bad (magic π) (fun _ : Unit => 1) a ()
    let t := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) j
    (∀ k (r : AmbientPacketReference p),
      out k ((L.fullNodeBankBasis node member).symm (0,r)) =
        (packetBankPadMatrix π k *ᵥ ψ π) (D r).1 * ξ (D r).2) →
    ((Fintype.card (RegisterKeys v outside) : ℝ)⁻¹ * ∑ k : RegisterKeys v outside,
      ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b,
        ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
          (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ l : RegisterKeys v 3,
            ∑ o, (read k l (L.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
              decoded d records tail Q l child (out k)) o).re else 0) ≤
      if t.map π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) j).unchecked then
        ∑ i : cvqcPrivate1_Inactive v, ∑ l : SyndromeRetiredBank v,
          L.originalNodeLiteralPlacedCharge node member split tr cap F q s d all advance ξ G i l
      else 0 := by
  intro p D BF raw records tail syn Q child t hOutside
  let UF := originalNodeFieldSuffix F 1
  let C (i : ℕ) := NativeUseLayerRegister v split tr i (L.cvqcPrivate1_Load node member)
  let R := UF.readPath (fun i => nativeCCZOriginalLayerSelector v cap i) (fun _ => ∅)
  let used := R.fixedDirectPauliOperator (C := C) (nativeUseLayerPrepareAt (Ref := L.cvqcPrivate1_Load node member) v split tr)
    0 cvqcPrivate1_Use q (L.originalNodeEncoderOuter node member split tr F G)
  have hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) _ ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ L.originalNodeDecoderFixedUseRecord node member split tr records)) = Q :=
    L.originalNodeCiphertextTail_fixedUseRecord node member split tr records used (Equiv.refl _) cap F
      (fun _ => (false,false)) s d
  let E := originalNodeKeyTapeEquiv (v := v) node member tr
  let η (k : RegisterKeys v outside) (u : OriginalNodeUnopenedKeys v) (r : L.cvqcPrivate1_Passive node member) :=
    L.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r *
      ((packetBankPadMatrix π k *ᵥ ψ π) (D r.2).1 * ξ (D r.2).2)
  let mass (k : RegisterKeys v outside) := (Fintype.card (OriginalNodeUnopenedKeys v) : ℝ)⁻¹ * ∑ u,
    L.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
      (L.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad (magic π) (η k u))) Q
  let cell (k : RegisterKeys v outside) (w : cvqcPrivate1_Syn v) (b : Fin 14 → UseDecodedRecord) (y : cvqcPrivate1_Outcomes v split tr π raw b)
      (decoded : Fin 11 → BellLabel) (l : RegisterKeys v 3) :=
    L.originalNodeOutsideBellSlice node member split tr π cap BF raw b q y (w+s.1)
      decoded d records tail Q l child (out k)
  have traceMean (k : RegisterKeys v outside) :
      (∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : cvqcPrivate1_Outcomes v split tr π raw b,
        ∑ decoded : Fin 11 → BellLabel, (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ l, (cell k w b y decoded l).trace.re) =
      mass k := by
    have hs : (nativeOriginalSyndromeMaskEquiv v syn).1 = s.1 :=
      congrArg Prod.fst ((nativeOriginalSyndromeMaskEquiv v).apply_symm_apply s)
    have H := L.originalNodeOutsideBellSlices_trace node member split tr π cap BF raw q syn d records tail Q hQ
      child (opened π) order (out k) (hOut k)
    dsimp only at H
    rw [hs] at H
    have hη (u : OriginalNodeUnopenedKeys v) :
        (fun a (r : L.cvqcPrivate1_Passive node member) => child a *
          (L.originalNodePreparedInactiveColumn node member π (E.symm (opened π,u)).1 order r *
            out k ((L.fullNodeBankBasis node member).symm (0,r.2)))) =
        originalNodeOneBadChildColumn v bad (magic π) (η k u) := by
      funext a r
      rw [hOutside k r.2]
      simp only [child,η,originalNodeOneBadChildColumn,mul_one]
    exact H.trans (congrArg ((_ : ℝ) * ·) (Finset.sum_congr rfl fun u _ =>
      congrArg (fun z => L.originalNodeRetiredBellRefinementMass node member split tr π cap BF raw q syn d
        (L.originalNodeClearWorkingInput node member z) Q) (hη u)))
  calc
    _ ≤ (Fintype.card (RegisterKeys v outside) : ℝ)⁻¹ * ∑ k, mass k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      rw [← traceMean k]
      apply Finset.sum_le_sum
      intro w _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro decoded _
      have hPSD (l : RegisterKeys v 3) : (cell k w b y decoded l).PosSemidef :=
        L.originalNodeOutsideBellSlice_posSemidef node member split tr π cap BF raw b q y (w+s.1)
          decoded d records tail Q l child (out k)
      by_cases hk : keep (b,decoded)
      · rw [if_pos hk]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun l _ => hRead k l _ (hPSD l)
      · rw [if_neg hk]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ =>
          (Complex.nonneg_iff.mp (hPSD l).trace_nonneg).1)
    _ ≤ _ := L.originalNodeLiteralFirstHighMass_pointwise node member split tr cap F bad q s d aux magic opened order
      all future advance hApart hAll hNext hRetired ψ hNorm ξ G hWidth π hMagic j hFirst

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestPureChoice


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate2_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate2_Members {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate2_Roots R → CCZPublicMembers depth

variable {v depth ambient lam past : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient) (member chosen : cvqcPrivate2_Members R)
variable (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = chosen j n)

private theorem cvqcPrivate2_occupiedPad_member (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    occupiedPadValue (memberPadEquiv (lam := lam) (C := C) R member chosen h p) = occupiedPadValue p := by
  ext a : 1
  let e := Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) past member chosen h)
  let q := memberPadEquiv (lam := lam) (C := C) R member chosen h p
  by_cases ha : a ∈ R.originalCCZForestSlots lam C past member
  · let a' := e ⟨a,ha⟩
    rw [show occupiedPadValue q a = q a' from occupiedPadValue_at q a',occupiedPadValue_at p ⟨a,ha⟩]
    exact congrArg p (e.symm_apply_apply ⟨a,ha⟩)
  · have hq : a ∉ R.originalCCZForestSlots lam C past chosen := by
      rw [← R.originalCCZForestSlots_eq_of_pastMembers past member chosen h]
      exact ha
    rw [occupiedPadValue,dif_neg hq,occupiedPadValue,dif_neg ha]

include h in
private theorem cvqcPrivate2_livePacket_eq (j : cvqcPrivate2_Roots R) (a : MagicSource depth)
    (ha : a ∈ cczLiveSources (R.originalCCZTreePrefix past j)) (r : Fin 3) :
    a.packet (member j) r = a.packet (chosen j) r := by
  rcases a with a|n
  · rfl
  · have hn := (R.mem_originalCCZTreePrefix past j n).1 (mem_cczLiveSources.mp ha).1
    change n.retainedPacket (member j) r = n.retainedPacket (chosen j) r
    simp only [CCZTreeNode.retainedPacket,h j n hn]

/-- The pure state entering an original CCZ node is unchanged when
its public member cells are filled after the previous boundary. -/
theorem pureKet_member (B : TargetAcceptedLayout v depth ambient lam C)
    (jobs : R.jobs = protocolPreparationJobs lam C)
    (gates reports : ℕ) (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate2_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : cvqcPrivate2_Roots R → QState ambient) (blank : QState ambient) :
    R.originalCCZForestPureKet B jobs past chosen gates reports hSlots clear
      (occupiedPadValue (memberPadEquiv (lam := lam) (C := C) R member chosen h p)) order fresh retired blank =
    R.originalCCZForestPureKet B jobs past member gates reports hSlots clear
      (occupiedPadValue p) order fresh retired blank := by
  rw [cvqcPrivate2_occupiedPad_member R member chosen h p]
  funext x
  unfold NativeCCZRun.originalCCZForestPureKet
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro j _
  apply congrArg (· * retired j x)
  unfold NativeCCZRun.originalCCZForestTreeKet originalArbitraryFrontier
  apply congrArg (· * _)
  apply Finset.prod_congr rfl
  intro a ha
  have hPacket (r : Fin 3) : a.packet (member j) r = a.packet (chosen j) r := cvqcPrivate2_livePacket_eq R member chosen h j a ha r
  simp only [originalArbitrarySourceColumn,NativeCCZRun.originalCCZForestPaddedColumns,hPacket]

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

/-- The original retired report coordinates are determined by the past
public member choices, including those of the retained children. -/
theorem originalCCZForestResidue_of_pastMembers (past : ℕ)
    (left right : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (h : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → left j n = right j n)
    (j : Fin (cczRootJobIndices R.jobs).length) (ρ : QState ambient)
    (hRet : (R.rootAt j).layout.TreeResidueSupported (left j) (R.originalCCZTreePrefix past j) ρ) :
    (R.rootAt j).layout.TreeResidueSupported (right j) (R.originalCCZTreePrefix past j) ρ := by
  intro x y hxy
  apply hRet x y
  intro n hn
  have hRank := (R.mem_originalCCZTreePrefix past j n).mp hn
  have hChild (i : Fin 14) (r : Fin 3) : n.childPacket (left j) i r = n.childPacket (right j) i r := by
    by_cases hi : n.1.val+1 < depth
    · rw [n.childPacket_node _ _ _ hi,n.childPacket_node _ _ _ hi]
      have hBefore : (R.literalForestNodeEquiv (j,n.childNode i hi)).val < (R.literalForestNodeEquiv (j,n)).val := by
        rw [R.literalForestNodeEquiv_val,R.literalForestNodeEquiv_val]
        exact Nat.add_lt_add_left (cczTreeChildOrdinal_lt n i hi) _
      simp only [CCZTreeNode.retainedPacket,h j (n.childNode i hi) (hBefore.trans hRank)]
    · have hl : n.1.val+1 = depth := by have := n.1.isLt; omega
      rw [n.childPacket_leaf _ _ _ hl,n.childPacket_leaf _ _ _ hl]
  have hChildRange : (fun t : Fin 14 × Fin 3 => n.childPacket (left j) t.1 t.2) =
      (fun t : Fin 14 × Fin 3 => n.childPacket (right j) t.1 t.2) := funext fun t => hChild t.1 t.2
  have hRetained : n.retainedPacket (left j) = n.retainedPacket (right j) := by
    funext r
    simp only [CCZTreeNode.retainedPacket,h j n hRank]
  have hPackets : n.retiredNodePackets (left j) = n.retiredNodePackets (right j) := by
    simp only [CCZTreeNode.retiredNodePackets,CCZTreeNode.honestNodePackets,hChildRange,hRetained]
  simpa only [RetiredAgree,hPackets] using hxy n hn

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeClosedBell


set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate3_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate3_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate3_Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate3_Tail (v : ℕ) := ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) ×
  (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate3_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- An incomplete original Bell word has no strict clear refinement,
so its exact, potentially first-high physical slice vanishes. -/
theorem originalNodeOutsideBellSlice_eq_zero_of_width {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (q : cvqcPrivate3_Mask v)
    (y : cvqcPrivate3_Outcomes v split tr π raw b) (s : cvqcPrivate3_Syn v) (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (records : cvqcPrivate3_Use v) (tail : cvqcPrivate3_Tail v) (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (live : RegisterKeys v 3) (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (h : ¬(∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)) :
    P.originalNodeOutsideBellSlice node member split tr π cap F raw b q y s decoded d records tail Q live ψ out = 0 := by
  have hNone : IsEmpty (OriginalDecoderLabelOutcomes π cap F decoded) := ⟨fun z =>
    h (originalDecoderLabelOutcomes_width π cap F decoded z)⟩
  letI := hNone
  simp only [originalNodeOutsideBellSlice,Fintype.sum_empty]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


