-- Prove2me | Definitions.hex_f8.hex_40.Def_CVQC_CCZ_0e375c6865
-- name    : CVQC_CCZ_0e375c6865
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:28:34.68722+00:00
-- url     : https://prove2.me/theorems/f840af46-ae8d-5ce1-9b85-ad1ae4fe2aab
-- title:
--   CCZ Native First High Address
-- statement:
--   - **CCZ Native First High Address.** A physical read address selects one original invocation and its grouped cut, forgetting only the within-group physical packet address.
--   - **CCZ Native Layer Local Canonical.** One invocation remains clear-encoded with its actual current resource and retired packet factors, up to its own accumulated branch scalar.
--   - **CCZ Native First High Replay.** An earliest high-weight original physical packet that hits the checked trap makes the chronological branch zero. The proof uses the literal original record order and keeps the later physical residual unrestricted.
--   - **CCZ Native Layer Local Rejection.** A specified good invocation hits a checked trap before it has any high-weight predecessor in its own chronology. Earlier invocations, including the exceptional one, do not enter this predicate.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeFirstHighAddress](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeFirstHighAddress.lean), [Lem_QSampVerif_CCZNativeLayerLocalCanonical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerLocalCanonical.lean), [Lem_QSampVerif_CCZNativeFirstHighReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeFirstHighReplay.lean), [Lem_QSampVerif_CCZNativeLayerLocalRejection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerLocalRejection.lean), [Lem_QSampVerif_CCZOneBadRelevantCuts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadRelevantCuts.lean), [Lem_QSampVerif_CCZNativeLayerLocalTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLayerLocalTrajectory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeFirstHighAddress.lean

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

import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeFirstHighAddress


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Classical

private abbrev cvqcPrivate1_Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) × (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)
private abbrev cvqcPrivate1_Physical := Fin (14*59)
private abbrev cvqcPrivate1_Group := Fin (14*10)

/-- A physical read address selects one original invocation and its
grouped cut, forgetting only the within-group physical packet address. -/
noncomputable def nativeUseLayerPacketGroup (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : cvqcPrivate1_Physical) : cvqcPrivate1_Group :=
  let p := nativeUsePacketOrder split j
  finProdFinEquiv (p.1,p.2.groupRank)

private theorem cvqcPrivate1_groupEquiv_at (a : Fin 10) : nativeUseLayerGroup a = nativeUseGroupEquiv a := by
  unfold nativeUseLayerGroup
  exact congrArg nativeUseGroupEquiv (Fin.ext (Nat.mod_eq_of_lt a.isLt))

private theorem cvqcPrivate1_slotGroup_rank (g : NativeUseGroup) (j : g.FaultPacket) :
    nativeUseGroupEquiv (nativeUseFaultPacketSlotEquiv ⟨g,j⟩).groupRank = g := by
  cases g with
  | hadamard h => fin_cases h <;> rfl
  | controlled c =>
    obtain ⟨i,b⟩ := j
    fin_cases c <;> rfl
  | direct d => fin_cases d <;> rfl

private theorem cvqcPrivate1_layerAddress_packetGroup (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : cvqcPrivate1_Physical) :
    nativeUseLayerAddress (nativeUseLayerPacketGroup split j) =
      ((nativeUsePacketOrder split j).1,(nativeUsePacketOrder split j).2.groupRank) :=
  finProdFinEquiv.symm_apply_apply _

/-- The grouped cut and its original physical packet address name the
same invocation. -/
theorem nativeUseLayerPacketGroup_invocation (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : cvqcPrivate1_Physical) :
    (nativeUseLayerAddress (nativeUseLayerPacketGroup split j)).1 = (nativeUsePacketOrder split j).1 :=
  congrArg Prod.fst (cvqcPrivate1_layerAddress_packetGroup split j)

/-- All earlier groups' packets precede every packet of the selected group. -/
theorem nativeUseLayerPacketGroup_mono (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) :
    Monotone (nativeUseLayerPacketGroup split) := by
  intro j j' h
  let P : cvqcPrivate1_Physical ≃ Fin 14 × Fin 59 := finProdFinEquiv.symm
  let p := P j
  let p' := P j'
  have e₀ : j.val = p.2.val + 59*p.1.val := by
    exact (congrArg Fin.val (P.symm_apply_apply j)).symm
  have e₁ : j'.val = p'.2.val + 59*p'.1.val := by
    exact (congrArg Fin.val (P.symm_apply_apply j')).symm
  let a := (cczUseReadEquiv split p.2).groupRank
  let a' := (cczUseReadEquiv split p'.2).groupRank
  change a.val + 10*p.1.val ≤ a'.val + 10*p'.1.val
  change j.val ≤ j'.val at h
  have hp := p.2.isLt
  have hp' := p'.2.isLt
  have ha := a.isLt
  have ha' := a'.isLt
  by_cases same : p.1.val = p'.1.val
  · have hab : p.2 ≤ p'.2 := by
      change p.2.val ≤ p'.2.val
      omega
    have hRank : a.val ≤ a'.val := cczUseReadEquiv_groupRank_mono split hab
    omega
  · omega

private theorem cvqcPrivate1_packetGroup_of_slot (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (k : cvqcPrivate1_Group)
    (p : (nativeUseLayerGroup k).FaultPacket) :
    nativeUseLayerPacketGroup split ((nativeUsePacketOrder split).symm
      ((nativeUseLayerAddress k).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩)) = k := by
  let s := nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩
  have hRank : s.groupRank = (nativeUseLayerAddress k).2 := by
    apply nativeUseGroupEquiv.injective
    exact (cvqcPrivate1_slotGroup_rank (nativeUseLayerGroup k) p).trans ((nativeUseLayerGroup_eq_local k).trans (cvqcPrivate1_groupEquiv_at _))
  unfold nativeUseLayerPacketGroup
  rw [Equiv.apply_symm_apply]
  change finProdFinEquiv ((nativeUseLayerAddress k).1,s.groupRank) = k
  rw [hRank]
  exact finProdFinEquiv.apply_symm_apply k

private theorem cvqcPrivate1_packetSupport_of_group (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : cvqcPrivate1_Group, cvqcPrivate1_Q v k) (k : cvqcPrivate1_Group) (p : (nativeUseLayerGroup k).FaultPacket) :
    nativeUsePacketSupport v split q ((nativeUsePacketOrder split).symm
        ((nativeUseLayerAddress k).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩)) =
      (nativeUseFaultBasis (nativeUseLayerGroup k) p).flipSupport (nativeUseFaultPacket v (nativeUseLayerGroup k) (q k) p) := by
  unfold nativeUsePacketSupport
  rw [Equiv.apply_symm_apply]
  have hF := nativeUseLayerFaultAt_groupPacket v q k p
  have hB := nativeUseFaultBasis_eq_slotBasis (nativeUseLayerGroup k) p
  change (nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩).basis.flipSupport
    (nativeUseLayerFaultAt v q (nativeUseLayerAddress k).1
      (nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩)) = _
  rw [← hB]
  exact congrArg ((nativeUseFaultBasis (nativeUseLayerGroup k) p).flipSupport) hF

private theorem cvqcPrivate1_slot_cast {g h : NativeUseGroup} (e : g = h) (p : g.FaultPacket) :
    nativeUseFaultPacketSlotEquiv ⟨h,cast (congrArg NativeUseGroup.FaultPacket e) p⟩ =
      nativeUseFaultPacketSlotEquiv ⟨g,p⟩ := by
  cases e
  rfl

private theorem cvqcPrivate1_packet_of_group (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (j : cvqcPrivate1_Physical) :
    let k := nativeUseLayerPacketGroup split j
    ∃ p : (nativeUseLayerGroup k).FaultPacket,
      (nativeUsePacketOrder split).symm
        ((nativeUseLayerAddress k).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup k,p⟩) = j := by
  let k := nativeUseLayerPacketGroup split j
  let x := nativeUsePacketOrder split j
  let m := nativeUseFaultPacketSlotEquiv.symm x.2
  have hx : nativeUseFaultPacketSlotEquiv ⟨m.1,m.2⟩ = x.2 := nativeUseFaultPacketSlotEquiv.apply_symm_apply x.2
  have he := cvqcPrivate1_layerAddress_packetGroup split j
  have hg := cvqcPrivate1_slotGroup_rank m.1 m.2
  rw [hx] at hg
  have hGroup : m.1 = nativeUseLayerGroup k := by
    rw [nativeUseLayerGroup_eq_local k, cvqcPrivate1_groupEquiv_at, congrArg Prod.snd he]
    exact hg.symm
  refine ⟨cast (congrArg NativeUseGroup.FaultPacket hGroup) m.2, ?_⟩
  rw [cvqcPrivate1_slot_cast hGroup m.2, hx, congrArg Prod.fst he]
  exact (nativeUsePacketOrder split).symm_apply_apply j

private theorem cvqcPrivate1_earlierGroup_low_of_packets (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : cvqcPrivate1_Group, cvqcPrivate1_Q v k) (j : cvqcPrivate1_Physical) (t : cvqcPrivate1_Group) (ht : t < nativeUseLayerPacketGroup split j)
    (hEarly : ∀ j' : cvqcPrivate1_Physical, j' < j → (nativeUsePacketOrder split j').1 = (nativeUseLayerAddress t).1 →
      (nativeUsePacketSupport v split q j').card < 3 ^ v) :
    nativeUseGroupLowWeight v (nativeUseLayerGroup t) (q t) := by
  intro p
  let a := ((nativeUseLayerAddress t).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup t,p⟩)
  let j' := (nativeUsePacketOrder split).symm a
  have hAt : nativeUseLayerPacketGroup split j' = t := cvqcPrivate1_packetGroup_of_slot split t p
  have hLt : j' < j := by
    by_contra! hLe
    have hMono := nativeUseLayerPacketGroup_mono split hLe
    rw [hAt] at hMono
    exact (not_le_of_gt ht) hMono
  rw [← cvqcPrivate1_packetSupport_of_group v split q t p]
  exact hEarly j' hLt (congrArg Prod.fst ((nativeUsePacketOrder split).apply_symm_apply a))

private theorem cvqcPrivate1_packetHit_implies_groupHit (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : cvqcPrivate1_Group, cvqcPrivate1_Q v k) (j : cvqcPrivate1_Physical) (π : Equiv.Perm (Positions v))
    (hTrap : ¬ (nativeUsePacketSupport v split q j).map π.symm.toEmbedding ⊆ nativeUsePacketUnchecked v split j) :
    ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup (nativeUseLayerPacketGroup split j))
      (q (nativeUseLayerPacketGroup split j)) := by
  intro hGood
  let k := nativeUseLayerPacketGroup split j
  obtain ⟨p,hp⟩ := cvqcPrivate1_packet_of_group split j
  have he := cvqcPrivate1_packetSupport_of_group v split q k p
  rw [hp] at he
  have hUnchecked : nativeUsePacketUnchecked v split j =
      (nativeUseFaultBasis (nativeUseLayerGroup k) p).unchecked := by
    unfold nativeUsePacketUnchecked
    rw [← hp, Equiv.apply_symm_apply, ← nativeUseFaultBasis_eq_slotBasis]
  rw [he,hUnchecked] at hTrap
  exact hTrap (hGood p)

/-- If the earliest high-weight actual slot is in a grouped cut, every
strictly earlier group is packetwise low-weight. A hit on that slot's
checked trap makes the entire current grouped row fail the trap condition. -/
theorem nativeUseLayer_firstHigh_groups (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : cvqcPrivate1_Group, cvqcPrivate1_Q v k) (j : cvqcPrivate1_Physical) (hFirst : nativeUseFirstHighPacket v split q = some j) :
    let k := nativeUseLayerPacketGroup split j
    (∀ t : cvqcPrivate1_Group, t < k → nativeUseGroupLowWeight v (nativeUseLayerGroup t) (q t)) ∧
    ∀ π : Equiv.Perm (Positions v),
      ¬ (nativeUsePacketSupport v split q j).map π.symm.toEmbedding ⊆ nativeUsePacketUnchecked v split j →
        ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) (q k) := by
  have hEarly := (nativeUseFirstHighPacket_some v split q j hFirst).2
  exact ⟨fun t ht => cvqcPrivate1_earlierGroup_low_of_packets v split q j t ht (fun j' hj' _ => hEarly j' hj'),
    cvqcPrivate1_packetHit_implies_groupHit v split q j⟩

/-- Earlier packets in the same invocation suffice to justify its
low-weight preceding groups and a checked trap at its current group. -/
theorem nativeUseLayer_sameInvocation_firstHigh_groups (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : cvqcPrivate1_Group, cvqcPrivate1_Q v k) (j : cvqcPrivate1_Physical)
    (hEarly : ∀ j' : cvqcPrivate1_Physical, j' < j → (nativeUsePacketOrder split j').1 = (nativeUsePacketOrder split j).1 →
      (nativeUsePacketSupport v split q j').card < 3 ^ v) :
    let k := nativeUseLayerPacketGroup split j
    (∀ t : cvqcPrivate1_Group, t < k → (nativeUseLayerAddress t).1 = (nativeUseLayerAddress k).1 →
      nativeUseGroupLowWeight v (nativeUseLayerGroup t) (q t)) ∧
    ∀ π : Equiv.Perm (Positions v),
      ¬ (nativeUsePacketSupport v split q j).map π.symm.toEmbedding ⊆ nativeUsePacketUnchecked v split j →
        ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) (q k) := by
  refine ⟨?_,cvqcPrivate1_packetHit_implies_groupHit v split q j⟩
  intro t ht hi
  apply cvqcPrivate1_earlierGroup_low_of_packets v split q j t ht
  intro j' hj' hj
  exact hEarly j' hj' (hj.trans (hi.trans (nativeUseLayerPacketGroup_invocation split j)))

/-- The exact lower-weight predicate on one grouped cut follows from
the original physical packet bounds for its own invocation. -/
theorem nativeUseLayerGroup_low_of_invocationPackets (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (q : ∀ k : cvqcPrivate1_Group, cvqcPrivate1_Q v k) (i : Fin 14) (t : cvqcPrivate1_Group) (ht : (nativeUseLayerAddress t).1 = i)
    (hPackets : ∀ j : cvqcPrivate1_Physical, (nativeUsePacketOrder split j).1 = i →
      (nativeUsePacketSupport v split q j).card < 3 ^ v) :
    nativeUseGroupLowWeight v (nativeUseLayerGroup t) (q t) := by
  intro p
  let a := ((nativeUseLayerAddress t).1,nativeUseFaultPacketSlotEquiv ⟨nativeUseLayerGroup t,p⟩)
  let j := (nativeUsePacketOrder split).symm a
  rw [← cvqcPrivate1_packetSupport_of_group v split q t p]
  exact hPackets j ((congrArg Prod.fst ((nativeUsePacketOrder split).apply_symm_apply a)).trans ht)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerLocalCanonical


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1300000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate2_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev cvqcPrivate2_G (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2
private abbrev cvqcPrivate2_P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- One invocation remains clear-encoded with its actual current resource
and retired packet factors, up to its own accumulated branch scalar. -/
def NativeUseLocalCanonical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) (s : Fin 11) (ψ : cvqcPrivate2_P v split tr s → ℂ) : Prop :=
  ∃ c : ℂ, ∃ φ : Qubits (nativeUseWorkingCount s) → Unit → ℂ,
    ψ = c • nativeUseClearBoundary v split tr b s φ

private theorem cvqcPrivate2_canonical_cast (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (b : UseDecodedRecord) {s t : Fin 11} (e : s = t) (ψ : cvqcPrivate2_P v split tr s → ℂ)
    (h : NativeUseLocalCanonical v split tr b s ψ) :
    NativeUseLocalCanonical v split tr b t (ψ ∘ cast (congrArg (cvqcPrivate2_P v split tr) e.symm)) := by
  cases e
  exact h

private theorem cvqcPrivate2_groupAvoidsTrap_cast (v : ℕ) (π : Equiv.Perm (Positions v)) {g h : NativeUseGroup}
    (e : g = h) (q : cvqcPrivate2_G v g × cvqcPrivate2_G v g) :
    nativeUseGroupAvoidsTrap v π h
      (((Equiv.cast (congrArg (cvqcPrivate2_G v) e)).prodCongr (Equiv.cast (congrArg (cvqcPrivate2_G v) e))) q) ↔
      nativeUseGroupAvoidsTrap v π g q := by
  cases e
  rfl

/-- The addressed tensor component is the exact local measured row. -/
theorem nativeUseLayerProductAdvance_active (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (w : cvqcPrivate2_W v k) :
    let i := (nativeUseLayerAddress k).1
    let s := (nativeUseLayerAddress k).2
    nativeUseLayerProductAdvance v split tr π b k z w i =
      (measuredWordSlice (nativeUseLayerWordEquiv v k w) *ᵥ
        (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ
          (z i ∘ cast (congrArg (cvqcPrivate2_P v split tr) (nativeUseLayerStage_before k).symm)))) ∘
        cast (congrArg (cvqcPrivate2_P v split tr) (nativeUseLayerStage_after k)) := by
  dsimp only
  funext x
  unfold nativeUseLayerProductAdvance
  rw [dif_pos rfl]
  rfl

/-- A physical cut on any other invocation, including the flagged bad one,
does not alter this selected good invocation's canonical state. -/
theorem nativeUseLayerProduct_idleCanonical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (w : cvqcPrivate2_W v k) (j : Fin 14)
    (hOther : j ≠ (nativeUseLayerAddress k).1)
    (hState : NativeUseLocalCanonical v split tr (b j) (nativeUseLayerStage k j) (z j)) :
    NativeUseLocalCanonical v split tr (b j) (nativeUseLayerStage (k.val+1) j)
      (nativeUseLayerProductAdvance v split tr π b k z w j) := by
  have hNext :
      nativeUseLayerProductAdvance v split tr π b k z w j =
        z j ∘ cast (congrArg (cvqcPrivate2_P v split tr) (nativeUseLayerStage_other k j hOther)) := by
    funext x
    unfold nativeUseLayerProductAdvance
    rw [dif_neg hOther]
    rfl
  rw [hNext]
  exact cvqcPrivate2_canonical_cast v split tr (b j) (nativeUseLayerStage_other k j hOther).symm (z j) hState

/-- The actual placed low-weight step preserves the canonical state of
the active invocation, with no assumptions on the spectator invocations. -/
theorem nativeUseLayerProduct_activeCanonical (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (q : cvqcPrivate2_W v k × cvqcPrivate2_W v k) (w : cvqcPrivate2_W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q)
    (hState : NativeUseLocalCanonical v split tr (b (nativeUseLayerAddress k).1)
      (nativeUseLayerStage k (nativeUseLayerAddress k).1) (z (nativeUseLayerAddress k).1)) :
    let i := (nativeUseLayerAddress k).1
    NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage (k.val+1) i)
      (nativeUseLayerProductAdvance v split tr π b k z (w+q.1) i) := by
  dsimp only
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let input := z i ∘ cast (congrArg (cvqcPrivate2_P v split tr) (nativeUseLayerStage_before k).symm)
  have hOld : NativeUseLocalCanonical v split tr (b i) s.castSucc input :=
    cvqcPrivate2_canonical_cast v split tr (b i) (nativeUseLayerStage_before k) (z i) hState
  obtain ⟨c,φ,hφ⟩ := hOld
  have hWord := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hw
  have hLow' := (nativeUseLayerWordEquiv_lowWeight v k q).2 hLow
  have hs := nativeUseClearStep v split tr π (b i) s φ q' (E w) hWord hLow'
  let F := measuredWordSlice (E (w+q.1)) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ input)
  have hF : NativeUseLocalCanonical v split tr (b i) s.succ F := by
    refine ⟨c * nativeUseGroupGain v split tr π (b i) (nativeUseLayerGroup s) q' (E w),
      nativeUseGroupedLogicalStep (b i) s φ,?_⟩
    unfold F
    rw [hφ,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hShift : E (w+q.1) = E w + q'.1 := nativeUseLayerWordEquiv_shift v k w q.1
    rw [hShift,hs,smul_smul]
  rw [nativeUseLayerProductAdvance_active]
  exact cvqcPrivate2_canonical_cast v split tr (b i) (nativeUseLayerStage_after k).symm F hF

/-- A checked trap in a good selected invocation zeros that invocation's
complete physical row, even if an earlier exceptional invocation had an
arbitrary high-weight history. -/
theorem nativeUseLayerProduct_activeTrapZero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (q : cvqcPrivate2_W v k × cvqcPrivate2_W v k) (w : cvqcPrivate2_W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q)
    (hState : NativeUseLocalCanonical v split tr (b (nativeUseLayerAddress k).1)
      (nativeUseLayerStage k (nativeUseLayerAddress k).1) (z (nativeUseLayerAddress k).1)) :
    nativeUseLayerProductAdvance v split tr π b k z (w+q.1) (nativeUseLayerAddress k).1 = 0 := by
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let input := z i ∘ cast (congrArg (cvqcPrivate2_P v split tr) (nativeUseLayerStage_before k).symm)
  have hOld : NativeUseLocalCanonical v split tr (b i) s.castSucc input :=
    cvqcPrivate2_canonical_cast v split tr (b i) (nativeUseLayerStage_before k) (z i) hState
  obtain ⟨c,φ,hφ⟩ := hOld
  have hWord := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hw
  have hTrap' : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) q' :=
    mt (cvqcPrivate2_groupAvoidsTrap_cast v π (nativeUseLayerGroup_eq_local k) q).1 hTrap
  have hs := nativeUseClearStep_trap_zero v split tr π (b i) s φ q' (E w) hWord hTrap'
  have hShift : E (w+q.1) = E w + q'.1 := nativeUseLayerWordEquiv_shift v k w q.1
  rw [nativeUseLayerProductAdvance_active]
  change (measuredWordSlice (E (w+q.1)) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ input)) ∘ _ = 0
  rw [hφ,Matrix.mulVec_smul,Matrix.mulVec_smul,hShift,hs,smul_zero]
  rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeFirstHighReplay


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate3_Q (v k : ℕ) := (Fin (nativeUseLayerGroupWidth v k) → ZMod 2) × (Fin (nativeUseLayerGroupWidth v k) → ZMod 2)

private def cvqcPrivate3_hitsTrap (v : ℕ) (π : Equiv.Perm (Positions v)) (k : ℕ) (q : cvqcPrivate3_Q v k) : Prop :=
  k < 14*10 ∧ ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q

private theorem cvqcPrivate3_pred_cast {v : ℕ} (P : ∀ k, cvqcPrivate3_Q v k → Prop) {i j : ℕ} (e : i = j) (x : cvqcPrivate3_Q v i) :
    P j (cast (congrArg (cvqcPrivate3_Q v) e) x) ↔ P i x := by
  cases e
  rfl

private theorem cvqcPrivate3_caughtAfterGood_of_index (v : ℕ) (π : Equiv.Perm (Positions v)) (k h : ℕ)
    (f : ∀ j : Fin h, cvqcPrivate3_Q v (k+j)) (j : Fin h)
    (hEarlier : ∀ t < j, nativeUseLayerGoodCut v (k+t) (f t))
    (hHit : cvqcPrivate3_hitsTrap v π (k+j) (f j)) :
    nativeUseLayerCaughtAfterGood v π k h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) k h f) := by
  induction h generalizing k with
  | zero => exact j.elim0
  | succ h ih =>
    let e (i : Fin h) : k + (i.succ : ℕ) = (k+1) + (i : ℕ) := by
      simp only [Fin.val_succ]
      omega
    let tail (i : Fin h) : cvqcPrivate3_Q v ((k+1)+i) := cast (congrArg (cvqcPrivate3_Q v) (e i)) (f i.succ)
    change cvqcPrivate3_hitsTrap v π k (f 0) ∨ (nativeUseLayerGoodCut v k (f 0) ∧
      nativeUseLayerCaughtAfterGood v π (k+1) h (futureUseMasksEquiv (nativeUseLayerGroupWidth v) (k+1) h tail))
    revert hEarlier hHit
    refine Fin.cases ?_ (fun i => ?_) j
    · intro _ hHit
      exact Or.inl hHit
    · intro hEarlier hHit
      refine Or.inr ⟨hEarlier 0 (show (0 : Fin (h+1)) < i.succ from Nat.zero_lt_succ _), ?_⟩
      apply ih (k+1) tail i
      · intro t ht
        exact (cvqcPrivate3_pred_cast (nativeUseLayerGoodCut v) (e t) (f t.succ)).2
          (hEarlier t.succ (Fin.succ_lt_succ_iff.mpr ht))
      · exact (cvqcPrivate3_pred_cast (cvqcPrivate3_hitsTrap v π) (e i) (f i.succ)).2 hHit

/-- An earliest high-weight original physical packet that hits the checked
trap makes the chronological branch zero. The proof uses the literal
original record order and keeps the later physical residual unrestricted. -/
theorem nativeUseLayerCaughtAfterGood_of_firstHigh (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (π : Equiv.Perm (Positions v))
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (j : Fin (14*59)) (hFirst : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = some j)
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j) :
    nativeUseLayerCaughtAfterGood v π 0 (14*10) q := by
  let E := futureUseMasksEquiv (nativeUseLayerGroupWidth v) 0 (14*10)
  let f := E.symm q
  let k := nativeUseLayerPacketGroup split j
  have h := nativeUseLayer_firstHigh_groups v split (nativeUseLayerTapeTable v q) j hFirst
  rw [← E.apply_symm_apply q]
  apply cvqcPrivate3_caughtAfterGood_of_index v π 0 (14*10) f k
  · intro t ht
    apply (cvqcPrivate3_pred_cast (nativeUseLayerGoodCut v) (Nat.zero_add (t : ℕ)) (f t)).1
    exact ⟨t.isLt,h.1 t ht⟩
  · apply (cvqcPrivate3_pred_cast (cvqcPrivate3_hitsTrap v π) (Nat.zero_add (k : ℕ)) (f k)).1
    exact ⟨k.isLt,h.2 π hTrap⟩

set_option maxHeartbeats 700000 in
/-- For any fixed compatible inner record and any future raw transcript,
a trajectory charged to its first high-weight original packet vanishes
whenever that packet's permuted support intersects a checked trap. -/
theorem nativeUseLayerPlain_firstHigh_trap_zero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (φ : NativeUseLayerLogical 0 → Ref → ℂ)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (j : Fin (14*59)) (hFirst : nativeUseFirstHighPacket v split (nativeUseLayerTapeTable v q) = some j)
    (hTrap : ¬ (nativeUsePacketSupport v split (nativeUseLayerTapeTable v q) j).map π.symm.toEmbedding ⊆
      nativeUsePacketUnchecked v split j)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v)
      (nativeUseLayerOriginalRawAt v split tr π raw b) (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10) q y (nativeUseClearLayerEncode v split tr b 0 φ) = 0 :=
  nativeUseLayerPlain_trap_zero v split tr π raw b 0 (14*10) φ q
    (nativeUseLayerCaughtAfterGood_of_firstHigh v split π q j hFirst hTrap) y

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerLocalRejection


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate4_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

/-- A specified good invocation hits a checked trap before it has any
high-weight predecessor in its own chronology. Earlier invocations,
including the exceptional one, do not enter this predicate. -/
def nativeUseLayerCaughtOnInvocation (v : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin 14) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => False
  | k, h+1, q =>
    if hk : k < 14*10 then
      if (nativeUseLayerAddress ⟨k,hk⟩).1 = i then
        ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup k) q.1 ∨
          (nativeUseGroupLowWeight v (nativeUseLayerGroup k) q.1 ∧
            nativeUseLayerCaughtOnInvocation v π i (k+1) h q.2)
      else nativeUseLayerCaughtOnInvocation v π i (k+1) h q.2
    else False

private theorem cvqcPrivate4_advance_zero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (w : cvqcPrivate4_W v k) (i : Fin 14) (hi : z i = 0) :
    nativeUseLayerProductAdvance v split tr π b k z w i = 0 := by
  funext x
  unfold nativeUseLayerProductAdvance
  by_cases h : i = (nativeUseLayerAddress k).1
  · subst i
    rw [dif_pos rfl]
    have hz : (z (nativeUseLayerAddress k).1) ∘
        cast (congrArg (fun s => NativeUseRegister v split tr s Unit) (nativeUseLayerStage_before k).symm) = 0 := by
      rw [hi]
      rfl
    change ((measuredWordSlice (nativeUseLayerWordEquiv v k w)) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tr π (nativeUseLayerAddress k).2 (b (nativeUseLayerAddress k).1) *ᵥ
        ((z (nativeUseLayerAddress k).1) ∘
          cast (congrArg (fun s => NativeUseRegister v split tr s Unit) (nativeUseLayerStage_before k).symm)))) _ = _
    rw [hz,Matrix.mulVec_zero,Matrix.mulVec_zero]
    rfl
  · rw [dif_neg h,hi]
    rfl

private theorem cvqcPrivate4_productSuffix_zero (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (i : Fin 14) (hi : z i = 0) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i = 0 := by
  induction h generalizing k with
  | zero => exact hi
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate4_W v k := (y.1 : cvqcPrivate4_W v k) + q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i = 0
    exact ih (k+1) (by omega) q.2 y.2 next (cvqcPrivate4_advance_zero v split tr π b j z w i hi)

/-- A checked trap annihilates this invocation's local tensor trajectory,
regardless of the entire exceptional invocation's earlier behavior. -/
theorem nativeUseLayerProduct_caughtOnInvocation (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k)
    (hState : NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage k i) (z i))
    (hCaught : nativeUseLayerCaughtOnInvocation v π i k h q) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i = 0 := by
  induction h generalizing k with
  | zero => exact hCaught.elim
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let reported : cvqcPrivate4_W v k := y.1
    let w : cvqcPrivate4_W v k := reported + q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i = 0
    unfold nativeUseLayerCaughtOnInvocation at hCaught
    rw [dif_pos j.isLt] at hCaught
    by_cases hSelected : (nativeUseLayerAddress j).1 = i
    · rw [if_pos hSelected] at hCaught
      subst i
      have hWord : reported ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
          (nativeUseLayerOriginalRawAt v split tr π raw b k) := y.1.property
      rcases hCaught with hTrap | ⟨hLow,hTail⟩
      · have hz : next (nativeUseLayerAddress j).1 = 0 :=
          nativeUseLayerProduct_activeTrapZero v split tr π raw b j z q.1 reported hWord hTrap hState
        exact cvqcPrivate4_productSuffix_zero v split tr π raw b (k+1) h (by omega) q.2 y.2 next _ hz
      · have hNext : NativeUseLocalCanonical v split tr (b (nativeUseLayerAddress j).1)
            (nativeUseLayerStage (k+1) (nativeUseLayerAddress j).1) (next (nativeUseLayerAddress j).1) :=
          nativeUseLayerProduct_activeCanonical v split tr π raw b j z q.1 reported hWord hLow hState
        exact ih (k+1) (by omega) q.2 y.2 next hNext hTail
    · rw [if_neg hSelected] at hCaught
      exact ih (k+1) (by omega) q.2 y.2 next
        (nativeUseLayerProduct_idleCanonical v split tr π b j z w i (Ne.symm hSelected) hState) hCaught

/-- A caught good invocation annihilates the complete physical branch
even when started in a coherent sum with arbitrary exceptional columns
and entanglement with independent retained reference data. -/
theorem nativeUseLayerPlain_caughtOnInvocation {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {I : Type*} [Fintype I]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : I → NativeUseLayerLocalAmplitudes v split tr k) (aux : I → Ref → ℂ)
    (hState : ∀ a, NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage k i) (z a i))
    (hCaught : nativeUseLayerCaughtOnInvocation v π i k h q) :
    loadedSuffixPlain (nativeUseLayerGroupWidth v) (fun k => NativeUseLayerRegister v split tr k Ref)
      (nativeUseLayerDecodedPrepareAt (Ref := Ref) v split tr π b) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h q y
      (∑ a, nativeUseLayerProductState v split tr k (z a) (aux a)) = 0 := by
  rw [nativeUseLayerPlain_product_sum v split tr π raw b k h hK q y]
  apply Finset.sum_eq_zero
  intro a _
  have hZero := nativeUseLayerProduct_caughtOnInvocation v split tr π raw b i k h hK q y (z a) (hState a) hCaught
  funext x
  unfold nativeUseLayerProductState
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
    change nativeUseLayerProductSuffix v split tr π raw b k h hK q y (z a) i (x.1 i) = 0
    rw [hZero]
    rfl),zero_mul]
  rfl

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZOneBadRelevantCuts


set_option autoImplicit false
set_option maxRecDepth 3500

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Classical

private abbrev cvqcPrivate5_Tape (v : ℕ) :=
  ∀ k : Fin (14*10), (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- The first-relevant-high classifier omits every packet of the designated
faulty invocation, then includes both endpoints of the eleven actual
decoder Hadamards. -/
abbrev OneBadRelevantRead (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)

private noncomputable def cvqcPrivate5_regularReadEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ≃ {i : Fin 14 // i ≠ bad} × UseReadSlot :=
  ((nativeUsePacketOrder split).subtypeEquiv
    (q := fun p : Fin 14 × UseReadSlot => p.1 ≠ bad) (fun _ => Iff.rfl)).trans
    { toFun := fun p => (⟨p.1.1,p.2⟩,p.1.2)
      invFun := fun p => (⟨(p.1.1,p.2),p.1.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- There are 767 relevant injection packets and 22 effective decoder
packets in the one-flagged-bad branch. -/
theorem card_oneBadRelevantRead (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    Fintype.card (OneBadRelevantRead split bad) = 789 := by
  have hI : Fintype.card {i : Fin 14 // i = bad} = 1 := Fintype.card_unique
  have hRest : Fintype.card {i : Fin 14 // i ≠ bad} = 13 := by
    rw [Fintype.card_subtype_compl (fun i : Fin 14 => i = bad), hI,Fintype.card_fin]
  have hSlot : Fintype.card UseReadSlot = 59 :=
    (Fintype.card_congr (cczUseReadEquiv split)).symm.trans (Fintype.card_fin 59)
  rw [Fintype.card_sum,Fintype.card_congr (cvqcPrivate5_regularReadEquiv split bad)]
  simp only [Fintype.card_prod,hRest,hSlot,Fintype.card_fin]

private def cvqcPrivate5_rankedRead (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    OneBadRelevantRead split bad ↪ Fin (14*59+22) where
  toFun j := finSumFinEquiv (match j with
    | .inl k => .inl k.1
    | .inr t => .inr (finProdFinEquiv t))
  inj' := by
    intro a b h
    have hh := finSumFinEquiv.injective h
    cases a <;> cases b
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hh))
    · cases hh
    · cases hh
    · exact congrArg Sum.inr (finProdFinEquiv.injective (Sum.inr.inj hh))

private abbrev cvqcPrivate5_readOrder (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :
    LinearOrder (OneBadRelevantRead split bad) :=
  LinearOrder.lift' (cvqcPrivate5_rankedRead split bad) (cvqcPrivate5_rankedRead split bad).injective

/-- Each relevant read is tested in the actual physical X or Z basis. -/
noncomputable def oneBadReadBasis {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {bad : Fin 14} (j : OneBadRelevantRead split bad) :
    MeasurementBasis :=
  match j with
  | .inl k => (nativeUsePacketOrder split k.1).2.basis
  | .inr t => if t.2 = 0 then .x else .z

/-- The support driving the decoder trap check includes the reconstructed
Pauli propagated from the exceptional coordinate by the actual decoder.
The input syndrome is fixed in original ciphertext coordinates. -/
noncomputable def oneBadReadSupport (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : cvqcPrivate5_Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : OneBadRelevantRead split bad) :
    Finset (Positions v) :=
  match j with
  | .inl k => nativeUsePacketSupport v split q k.1
  | .inr t =>
    let e := decoderEffectiveFaults (reconstructedDecoderInput bad syndrome) decoder t.1
    if t.2 = 0 then MeasurementBasis.x.flipSupport e.1 else MeasurementBasis.z.flipSupport e.2

/-- The first relevant high-weight history entry, in the source's physical
order, ignoring only the declared one bad invocation. -/
noncomputable def firstOneBadHighRead (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : cvqcPrivate5_Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) : Option (OneBadRelevantRead split bad) :=
  letI := cvqcPrivate5_readOrder split bad
  let S := Finset.univ.filter fun j => 3 ^ v ≤ (oneBadReadSupport v split bad q syndrome decoder j).card
  if h : S.Nonempty then some (S.min' h) else none

theorem firstOneBadHighRead_some (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : cvqcPrivate5_Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : OneBadRelevantRead split bad)
    (h : firstOneBadHighRead v split bad q syndrome decoder = some j) :
    3 ^ v ≤ (oneBadReadSupport v split bad q syndrome decoder j).card ∧
      ∀ k, cvqcPrivate5_rankedRead split bad k < cvqcPrivate5_rankedRead split bad j →
        (oneBadReadSupport v split bad q syndrome decoder k).card < 3 ^ v := by
  let _ := cvqcPrivate5_readOrder split bad
  let S := Finset.univ.filter fun k => 3 ^ v ≤ (oneBadReadSupport v split bad q syndrome decoder k).card
  change (if h : S.Nonempty then some (S.min' h) else none) = some j at h
  split at h
  next hS =>
    obtain rfl := Option.some.inj h
    constructor
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    · intro k hk
      apply Nat.lt_of_not_ge
      intro hHigh
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hHigh⟩
      have hLe : cvqcPrivate5_rankedRead split bad (S.min' hS) ≤ cvqcPrivate5_rankedRead split bad k := Finset.min'_le S k hkS
      exact (not_le_of_gt hk) hLe
  next => cases h

/-- A later good invocation has a clean local prefix up to the
first relevant high packet even when the excluded invocation was arbitrary. -/
theorem firstOneBadHighRead_injection_earlier (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : cvqcPrivate5_Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (h : firstOneBadHighRead v split bad q syndrome decoder = some (.inl j))
    (t : Fin (14*59)) (ht : t < j.1)
    (hInvocation : (nativeUsePacketOrder split t).1 = (nativeUsePacketOrder split j.1).1) :
    (nativeUsePacketSupport v split q t).card < 3 ^ v := by
  let t' : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} := ⟨t,hInvocation.symm ▸ j.2⟩
  have hRank : cvqcPrivate5_rankedRead split bad (.inl t') < cvqcPrivate5_rankedRead split bad (.inl j) := ht
  exact (firstOneBadHighRead_some v split bad q syndrome decoder (.inl j) h).2 (.inl t') hRank

/-- If the earliest relevant high cut belongs to the decoder, all
checked injection packets of every good invocation are low weight. -/
theorem firstOneBadHighRead_decoder_priorInjections (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : cvqcPrivate5_Tape v) (syndrome : SyndromeRegisters (Pad (Positions v)))
    (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v)) (j : Fin 11 × Fin 2)
    (h : firstOneBadHighRead v split bad q syndrome decoder = some (.inr j))
    (t : Fin (14*59)) (ht : (nativeUsePacketOrder split t).1 ≠ bad) :
    (nativeUsePacketSupport v split q t).card < 3 ^ v := by
  let t' : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} := ⟨t,ht⟩
  have hRank : cvqcPrivate5_rankedRead split bad (.inl t') < cvqcPrivate5_rankedRead split bad (.inr j) := by
    change t.val < (14*59) + (finProdFinEquiv j).val
    exact t.isLt.trans_le (Nat.le_add_right _ _)
  exact (firstOneBadHighRead_some v split bad q syndrome decoder (.inr j) h).2 (.inl t') hRank

/-- A first relevant high injection packet is fixed by the completed
injection tape. Every later syndrome and decoder tape gives that same
first cut. -/
theorem firstOneBadHighRead_injection_changeTail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : cvqcPrivate5_Tape v) (s t : SyndromeRegisters (Pad (Positions v)))
    (d e : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (h : firstOneBadHighRead v split bad q s d = some (.inl j)) :
    firstOneBadHighRead v split bad q t e = some (.inl j) := by
  let _ := cvqcPrivate5_readOrder split bad
  let S := Finset.univ.filter fun k => 3 ^ v ≤ (oneBadReadSupport v split bad q t e k).card
  have hOld := firstOneBadHighRead_some v split bad q s d (.inl j) h
  have hMem : Sum.inl j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hOld.1⟩
  have hS : S.Nonempty := ⟨_,hMem⟩
  let k := S.min' hS
  have hLe : cvqcPrivate5_rankedRead split bad k ≤ cvqcPrivate5_rankedRead split bad (.inl j) := Finset.min'_le S _ hMem
  have hGe : cvqcPrivate5_rankedRead split bad (.inl j) ≤ cvqcPrivate5_rankedRead split bad k := by
    apply le_of_not_gt
    intro hk
    have hHigh : 3^v ≤ (oneBadReadSupport v split bad q t e k).card :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    cases hK : k with
    | inl a =>
      have hz := hOld.2 k hk
      rw [hK] at hz hHigh
      exact (not_lt_of_ge hHigh) hz
    | inr a =>
      rw [hK] at hLe
      have hRank : (cvqcPrivate5_rankedRead split bad (.inl j)).val < (cvqcPrivate5_rankedRead split bad (.inr a)).val := by
        change j.val.val < (14*59) + (finProdFinEquiv a).val
        exact j.val.isLt.trans_le (Nat.le_add_right _ _)
      exact (not_le_of_gt hRank) hLe
  have hEq : k = Sum.inl j := (cvqcPrivate5_rankedRead split bad).injective (le_antisymm hLe hGe)
  change (if h : S.Nonempty then some (S.min' h) else none) = _
  rw [dif_pos hS]
  exact congrArg some hEq

/-- Charge a designated collection of first-high physical cut locations
to their common per-cut reference budget. -/
theorem oneBad_firstHigh_reference_mass_le_reindex {J H O : Type*} [Fintype J] [Fintype H] [Fintype O]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : H → cvqcPrivate5_Tape v) (syndrome : H → SyndromeRegisters (Pad (Positions v)))
    (decoder : H → Fin 11 → Pad (Positions v) × Pad (Positions v))
    (loc : J → OneBadRelevantRead split bad) (μ : ℝ) (budget : J → H → ℝ)
    (hNonneg : ∀ j r, 0 ≤ budget j r) (hBudget : ∀ j, ∑ r, budget j r ≤ μ)
    (mass : H → Equiv.Perm (Positions v) → O → ℝ)
    (hCut : ∀ j r π, firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r) = some (loc j) →
      (∑ o, mass r π o) ≤
        if (oneBadReadSupport v split bad (q r) (syndrome r) (decoder r) (loc j)).map π.symm.toEmbedding ⊆
          (oneBadReadBasis (loc j)).unchecked then budget j r else 0) :
    let bucket r := firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r)
    (∑ j : J, ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (loc j) then mass r π o else 0) ≤
        (Fintype.card J : ℝ) * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  dsimp only
  let ε := (2 / 3 : ℝ) ^ (3 ^ v)
  have hε : 0 ≤ ε := by unfold ε; positivity
  let bucket r := firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r)
  have one (j : J) (r : H) :
      (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
        (∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some (loc j) then mass r π o else 0) ≤ budget j r * ε := by
    by_cases hb : bucket r = some (loc j)
    · simp only [hb,if_true]
      have hHigh := (firstOneBadHighRead_some v split bad (q r) (syndrome r) (decoder r) (loc j) hb).1
      have hUnchecked : ((oneBadReadBasis (loc j)).unchecked (ι := Fin (7 ^ v))).card = 2 * 7 ^ v := by
        simp [MeasurementBasis.unchecked,Finset.card_erase_of_mem (Finset.mem_univ ((oneBadReadBasis (loc j)).trapSlot))]
      rw [← Equiv.sum_comp (Equiv.symmEquiv (Positions v) (Positions v))]
      apply highWeightMeasurement_mass_le (7 ^ v) (3 ^ v) (by simp)
        (oneBadReadSupport v split bad (q r) (syndrome r) (decoder r) (loc j)) (oneBadReadBasis (loc j)).unchecked
        hHigh hUnchecked (budget j r) (hNonneg j r)
      intro π
      simpa only [Equiv.symmEquiv,Equiv.coe_fn_mk,Equiv.symm_symm] using hCut j r π.symm hb
    · simp only [hb,if_false,Finset.sum_const_zero,mul_zero]
      exact mul_nonneg (hNonneg _ _) hε
  calc
    _ ≤ ∑ _ : J, μ * ε := Finset.sum_le_sum fun j _ => by
      refine (Finset.sum_le_sum fun r _ => one j r).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hBudget j) hε
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- With a joint reference budget at each actual relevant cut, summing
their first-high accepted histories costs the 789-location factor. -/
theorem oneBad_firstHigh_reference_mass_le {H O : Type*} [Fintype H] [Fintype O]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14)
    (q : H → cvqcPrivate5_Tape v) (syndrome : H → SyndromeRegisters (Pad (Positions v)))
    (decoder : H → Fin 11 → Pad (Positions v) × Pad (Positions v))
    (μ : ℝ) (budget : OneBadRelevantRead split bad → H → ℝ)
    (hNonneg : ∀ j r, 0 ≤ budget j r) (hBudget : ∀ j, ∑ r, budget j r ≤ μ)
    (mass : H → Equiv.Perm (Positions v) → O → ℝ)
    (hCut : ∀ j r π, firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r) = some j →
      (∑ o, mass r π o) ≤
        if (oneBadReadSupport v split bad (q r) (syndrome r) (decoder r) j).map π.symm.toEmbedding ⊆
          (oneBadReadBasis j).unchecked then budget j r else 0) :
    let bucket r := firstOneBadHighRead v split bad (q r) (syndrome r) (decoder r)
    (∑ j : OneBadRelevantRead split bad, ∑ r, (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Positions v), ∑ o, if bucket r = some j then mass r π o else 0) ≤
        789 * (2 / 3 : ℝ) ^ (3 ^ v) * μ := by
  simpa only [card_oneBadRelevantRead,Nat.cast_ofNat,id_eq] using
    oneBad_firstHigh_reference_mass_le_reindex v split bad q syndrome decoder id μ budget hNonneg hBudget mass hCut

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLayerLocalTrajectory


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate6_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2
private abbrev cvqcPrivate6_P (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (s : Fin 11) :=
  NativeUseRegister v split tr s Unit

/-- The exact encoded logical trajectory of one invocation from its
original six data and magic qubit wires. -/
noncomputable def nativeUseLocalTrajectoryColumn (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) (s : Fin 11) : cvqcPrivate6_P v split tr s → ℂ :=
  nativeUseClearBoundary v split tr b s (nativeUseGroupedLogicalTrajectory b φ s)

/-- The physical invocation follows its ideal logical trajectory up to
its own accumulated scalar. This relation does not constrain other
invocations, including the arbitrary flagged coordinate. -/
def NativeUseMatchesLocalTrajectory (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) (s : Fin 11) (z : cvqcPrivate6_P v split tr s → ℂ) : Prop :=
  ∃ c : ℂ, z = c • nativeUseLocalTrajectoryColumn v split tr b φ s

private theorem cvqcPrivate6_trajectory_cast (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) {s t : Fin 11} (e : s = t) (z : cvqcPrivate6_P v split tr s → ℂ)
    (hz : NativeUseMatchesLocalTrajectory v split tr b φ s z) :
    NativeUseMatchesLocalTrajectory v split tr b φ t (z ∘ cast (congrArg (cvqcPrivate6_P v split tr) e.symm)) := by
  cases e
  exact hz

private theorem cvqcPrivate6_matches_idle (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (k : Fin (14*10))
    (z : NativeUseLayerLocalAmplitudes v split tr k) (w : cvqcPrivate6_W v k) (i : Fin 14)
    (hOther : i ≠ (nativeUseLayerAddress k).1) (φ : Qubits 6 → Unit → ℂ)
    (hState : NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage k i) (z i)) :
    NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (k.val+1) i)
      (nativeUseLayerProductAdvance v split tr π b k z w i) := by
  have hNext :
      nativeUseLayerProductAdvance v split tr π b k z w i =
        z i ∘ cast (congrArg (cvqcPrivate6_P v split tr) (nativeUseLayerStage_other k i hOther)) := by
    funext x
    unfold nativeUseLayerProductAdvance
    rw [dif_neg hOther]
    rfl
  rw [hNext]
  exact cvqcPrivate6_trajectory_cast v split tr (b i) φ (nativeUseLayerStage_other k i hOther).symm (z i) hState

private theorem cvqcPrivate6_scaledTrajectory_cast (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (b : UseDecodedRecord)
    (φ : Qubits 6 → Unit → ℂ) {s t : Fin 11} (e : s = t) (c : ℂ) :
    (c • nativeUseLocalTrajectoryColumn v split tr b φ s) ∘ cast (congrArg (cvqcPrivate6_P v split tr) e.symm) =
      c • nativeUseLocalTrajectoryColumn v split tr b φ t := by
  cases e
  rfl

private theorem cvqcPrivate6_trajectory_active_eq (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (q : cvqcPrivate6_W v k × cvqcPrivate6_W v k) (w : cvqcPrivate6_W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) (φ : Qubits 6 → Unit → ℂ) (c : ℂ)
    (hState : let i := (nativeUseLayerAddress k).1
      z i = c • nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage k i)) :
    let i := (nativeUseLayerAddress k).1
    nativeUseLayerProductAdvance v split tr π b k z (w+q.1) i =
      (c * nativeUseLayerGainAt v split tr π b k q w) •
        nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage (k.val+1) i) := by
  dsimp only at hState ⊢
  let i := (nativeUseLayerAddress k).1
  let s := (nativeUseLayerAddress k).2
  let E := nativeUseLayerWordEquiv v k
  let q' := (E.prodCongr E) q
  let input := z i ∘ cast (congrArg (cvqcPrivate6_P v split tr) (nativeUseLayerStage_before k).symm)
  have hφ : input = c • nativeUseLocalTrajectoryColumn v split tr (b i) φ s.castSucc := by
    unfold input
    rw [hState]
    exact cvqcPrivate6_scaledTrajectory_cast v split tr (b i) φ (nativeUseLayerStage_before k) c
  have hWord := (nativeUseLayerOriginalAcceptAt_mem_group v split tr π raw b k _ w).1 hw
  have hLow' := (nativeUseLayerWordEquiv_lowWeight v k q).2 hLow
  have hs := nativeUseClearStep v split tr π (b i) s (nativeUseGroupedLogicalTrajectory (b i) φ s.castSucc)
    q' (E w) hWord hLow'
  let F := measuredWordSlice (E (w+q.1)) *ᵥ
    (nativeUsePlacedDecodedPrepare (Ref := Unit) v split tr π s (b i) *ᵥ input)
  have hF : F = (c * nativeUseLayerGainAt v split tr π b k q w) •
      nativeUseLocalTrajectoryColumn v split tr (b i) φ s.succ := by
    unfold F
    rw [hφ,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hShift : E (w+q.1) = E w + q'.1 := nativeUseLayerWordEquiv_shift v k w q.1
    unfold nativeUseLocalTrajectoryColumn
    rw [hShift,hs,smul_smul,nativeUseGroupedLogicalTrajectory_succ]
    simp only [nativeUseLayerGainAt,dif_pos k.isLt]
    rfl
  rw [nativeUseLayerProductAdvance_active]
  change F ∘ cast (congrArg (cvqcPrivate6_P v split tr) (nativeUseLayerStage_after k)) = _
  rw [hF]
  exact cvqcPrivate6_scaledTrajectory_cast v split tr (b i) φ (nativeUseLayerStage_after k).symm _

private theorem cvqcPrivate6_matches_active (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (k : Fin (14*10)) (z : NativeUseLayerLocalAmplitudes v split tr k) (q : cvqcPrivate6_W v k × cvqcPrivate6_W v k) (w : cvqcPrivate6_W v k)
    (hw : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k (nativeUseLayerOriginalRawAt v split tr π raw b k))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup k) q) (φ : Qubits 6 → Unit → ℂ)
    (hState : NativeUseMatchesLocalTrajectory v split tr (b (nativeUseLayerAddress k).1) φ
      (nativeUseLayerStage k (nativeUseLayerAddress k).1) (z (nativeUseLayerAddress k).1)) :
    let i := (nativeUseLayerAddress k).1
    NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (k.val+1) i)
      (nativeUseLayerProductAdvance v split tr π b k z (w+q.1) i) := by
  obtain ⟨c,hc⟩ := hState
  exact ⟨_,cvqcPrivate6_trajectory_active_eq v split tr π raw b k z q w hw hLow φ c hc⟩

/-- The designated invocation has low weight at each of its own cuts.
No condition is imposed when another invocation is addressed. -/
def nativeUseLayerLocallyLow (v : ℕ) (i : Fin 14) :
    (k h : ℕ) → FutureUseMasks (nativeUseLayerGroupWidth v) k h → Prop
  | _, 0, _ => True
  | k, h+1, q =>
    (∀ hk : k < 14*10, (nativeUseLayerAddress ⟨k,hk⟩).1 = i →
      nativeUseGroupLowWeight v (nativeUseLayerGroup k) q.1) ∧
    nativeUseLayerLocallyLow v i (k+1) h q.2

/-- A good invocation's terminal factor is its literal encoded ideal
logical trajectory, independent of the exceptional invocation's input
or any of its shifted reads. -/
theorem nativeUseLayerProduct_matchesLocalTrajectory (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (φ : Qubits 6 → Unit → ℂ)
    (hState : NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage k i) (z i))
    (hLow : nativeUseLayerLocallyLow v i k h q) :
    NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (physicalReadPathEnd k h) i)
      (nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i) := by
  induction h generalizing k with
  | zero => exact hState
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let reported : cvqcPrivate6_W v k := y.1
    let w : cvqcPrivate6_W v k := reported+q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    change NativeUseMatchesLocalTrajectory v split tr (b i) φ (nativeUseLayerStage (physicalReadPathEnd (k+1) h) i)
      (nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i)
    apply ih (k+1) (by omega) q.2 y.2 next
    · by_cases hi : (nativeUseLayerAddress j).1 = i
      · subst i
        have hWord : reported ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
            (nativeUseLayerOriginalRawAt v split tr π raw b k) := y.1.property
        exact cvqcPrivate6_matches_active v split tr π raw b j z q.1 reported hWord (hLow.1 j.isLt rfl) φ hState
      · exact cvqcPrivate6_matches_idle v split tr π b j z w i (Ne.symm hi) φ hState
    · exact hLow.2

private theorem cvqcPrivate6_advance_congr_at (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord) (j : Fin (14*10))
    (z z' : NativeUseLayerLocalAmplitudes v split tr j) (w : cvqcPrivate6_W v j) (i : Fin 14) (hi : z i = z' i) :
    nativeUseLayerProductAdvance v split tr π b j z w i = nativeUseLayerProductAdvance v split tr π b j z' w i := by
  by_cases h : i = (nativeUseLayerAddress j).1
  · subst i
    rw [nativeUseLayerProductAdvance_active,nativeUseLayerProductAdvance_active,hi]
  · funext x
    unfold nativeUseLayerProductAdvance
    rw [dif_neg h,dif_neg h,hi]

/-- A local outgoing kernel depends only on the matching local input
column. This includes the faulty invocation even when its initial map
is arbitrary and the other thirteen input coordinates change. -/
theorem nativeUseLayerProductSuffix_congr_at (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z z' : NativeUseLayerLocalAmplitudes v split tr k) (hInput : z i = z' i) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i =
      nativeUseLayerProductSuffix v split tr π raw b k h hK q y z' i := by
  induction h generalizing k with
  | zero => exact hInput
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate6_W v k := (y.1 : cvqcPrivate6_W v k)+q.1.1
    let next := nativeUseLayerProductAdvance v split tr π b j z w
    let next' := nativeUseLayerProductAdvance v split tr π b j z' w
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i =
      nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next' i
    exact ih (k+1) (by omega) q.2 y.2 next next' (cvqcPrivate6_advance_congr_at v split tr π b j z z' w i hInput)

/-- The exact product of the original physical branch gains of one
invocation. It depends only on the raw/Fourier record and local settings. -/
noncomputable def nativeUseLayerInvocationGain (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) (i : Fin 14) :
    (k h : ℕ) → k+h ≤ 14*10 → FutureUseMasks (nativeUseLayerGroupWidth v) k h →
      FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
        (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h → ℂ
  | _, 0, _, _, _ => 1
  | k, h+1, hk, q, y =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    (if (nativeUseLayerAddress j).1 = i then nativeUseLayerGainAt v split tr π b k q.1 y.1 else 1) *
      nativeUseLayerInvocationGain v split tr π raw b i (k+1) h (by omega) q.2 y.2

/-- A good invocation's exact branch scalar is independent of its
logical data column and of every other invocation's input state. -/
theorem nativeUseLayerProduct_localTrajectory_exact (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (k h : ℕ) (hK : k+h ≤ 14*10) (q : FutureUseMasks (nativeUseLayerGroupWidth v) k h)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
      (nativeUseLayerOriginalAcceptAt v split tr π raw b) k h)
    (z : NativeUseLayerLocalAmplitudes v split tr k) (φ : Qubits 6 → Unit → ℂ) (c : ℂ)
    (hState : z i = c • nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage k i))
    (hLow : nativeUseLayerLocallyLow v i k h q) :
    nativeUseLayerProductSuffix v split tr π raw b k h hK q y z i =
      (c * nativeUseLayerInvocationGain v split tr π raw b i k h hK q y) •
        nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage (physicalReadPathEnd k h) i) := by
  induction h generalizing k c with
  | zero =>
    change z i = (c * 1) • nativeUseLocalTrajectoryColumn v split tr (b i) φ (nativeUseLayerStage k i)
    simpa only [mul_one] using hState
  | succ h ih =>
    let j : Fin (14*10) := ⟨k,by omega⟩
    let w : cvqcPrivate6_W v k := y.1
    let next := nativeUseLayerProductAdvance v split tr π b j z (w+q.1.1)
    let g := if (nativeUseLayerAddress j).1 = i then nativeUseLayerGainAt v split tr π b k q.1 w else 1
    let remainder := nativeUseLayerInvocationGain v split tr π raw b i (k+1) h (by omega) q.2 y.2
    have hNext : next i = (c*g) • nativeUseLocalTrajectoryColumn v split tr (b i) φ
        (nativeUseLayerStage (k+1) i) := by
      by_cases hi : (nativeUseLayerAddress j).1 = i
      · subst i
        have hWord : w ∈ nativeUseLayerOriginalAcceptAt v split tr π raw b k
            (nativeUseLayerOriginalRawAt v split tr π raw b k) := y.1.property
        have ha := cvqcPrivate6_trajectory_active_eq v split tr π raw b j z q.1 w hWord (hLow.1 j.isLt rfl) φ c hState
        dsimp only at ha
        simpa only [g,if_true] using ha
      · have hNext : next i =
            z i ∘ cast (congrArg (cvqcPrivate6_P v split tr) (nativeUseLayerStage_other j i (Ne.symm hi))) := by
          funext x
          unfold next nativeUseLayerProductAdvance
          rw [dif_neg (Ne.symm hi)]
          rfl
        rw [hNext,hState]
        simp only [g,hi,if_false,mul_one]
        exact cvqcPrivate6_scaledTrajectory_cast v split tr (b i) φ (nativeUseLayerStage_other j i (Ne.symm hi)).symm c
    change nativeUseLayerProductSuffix v split tr π raw b (k+1) h (by omega) q.2 y.2 next i =
      (c * (g * remainder)) • nativeUseLocalTrajectoryColumn v split tr (b i) φ
        (nativeUseLayerStage (physicalReadPathEnd (k+1) h) i)
    rw [← mul_assoc]
    exact ih (k+1) (by omega) q.2 y.2 next (c*g) hNext hLow.2

end QSampVerif.CCZInjection

end


