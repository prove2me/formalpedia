-- Prove2me | Definitions.hex_8b.hex_82.Def_CVQC_Cryptography_2682625586
-- name    : CVQC_Cryptography_2682625586
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:42:25.922437+00:00
-- url     : https://prove2.me/theorems/8b828c78-5d76-5e24-b502-30b8f95a97b4
-- title:
--   Gadget Honest Ciphertext
-- statement:
--   - **Gadget Honest Ciphertext.** Decode the whole tree of actual reports with the original leaf keys, in the same order as the Clifford updates used by the honesty experiment.
--   - **Distillation Key Replay.** The live pad of a subtree depends on coordinate-wise sums of its original leaf keys. These are the leaf offsets for either of the two nonzero survivor strides in the Clifford propagation table.
--
--   The corresponding formal source files are [Lem_QSampVerif_GadgetHonestCiphertext](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetHonestCiphertext.lean), [Lem_QSampVerif_NativeDistillationKeyReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeDistillationKeyReplay.lean), [Lem_QSampVerif_NativeFourOriginalMixedKey](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalMixedKey.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetHonestCiphertext.lean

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

import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetHonestCiphertext


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix

private abbrev cvqcPrivate1_Word (w : ℕ) := Fin w → ZMod 2
private abbrev cvqcPrivate1_Key (w : ℕ) := cvqcPrivate1_Word w × cvqcPrivate1_Word w
private abbrev cvqcPrivate1_Copies (w : ℕ) := Fin 4 → cvqcPrivate1_Word w
private abbrev cvqcPrivate1_Reports (w : ℕ) := Fin 3 → cvqcPrivate1_Word w
private abbrev cvqcPrivate1_Block (v : ℕ) := 3 * 7 ^ v

/-- Decode the whole tree of actual reports with the original leaf keys, in the
same order as the Clifford updates used by the honesty experiment. -/
def decodeTreeGadgetReports {w : ℕ} :
    (h : ℕ) → ConsumedPads w h → Equiv.Perm (TreeReports w h)
  | 0, _ => Equiv.refl _
  | h + 1, k =>
    (Equiv.piCongrRight fun j : Fin 4 => decodeTreeGadgetReports h (k.1 j)).prodCongr
      (decodeGadgetReport k.2)

/-- Execute every honest padded physical round and check its actual decoded
reports before using the surviving ciphertext in the parent round. -/
noncomputable def honestPaddedGadgetTree {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) : (h : ℕ) → LeafPads w h → TreeReports w h → cvqcPrivate1_Word w → ℂ
  | 0, k, _ => wordPadMatrix k *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH
  | h + 1, k, r =>
    let p := gadgetPublicPattern layout targetH
    let live := fun j : Fin 4 => (distillationTreePadEquiv p h (k j)).1
    let seed := fun x : cvqcPrivate1_Copies w => ∏ j, honestPaddedGadgetTree layout secret targetH h (k j) (r.1 j) (x j)
    acceptedGadgetPadded layout secret targetH live seed r.2

private theorem cvqcPrivate1_acceptedGadgetPadded_smul {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) (k : Fin 4 → cvqcPrivate1_Key w) (c : ℂ) (seed : cvqcPrivate1_Copies w → ℂ) (r : cvqcPrivate1_Reports w) :
    acceptedGadgetPadded layout secret targetH k (c • seed) r =
      c • acceptedGadgetPadded layout secret targetH k seed r := by
  classical
  unfold acceptedGadgetPadded
  dsimp only
  split
  · funext u
    have h : (c • seed) ∘ mixedControlBackward (publicFrameSplit (gadgetPublicPattern layout targetH)) =
        c • (seed ∘ mixedControlBackward (publicFrameSplit (gadgetPublicPattern layout targetH))) := rfl
    rw [h, Matrix.mulVec_smul]
    rfl
  · simp

/-- Product of independently scaled, padded child columns at the original
four-copy addresses. -/
theorem product_pad {w : ℕ} (children : Fin 4 → cvqcPrivate1_Word w → ℂ) (k : Fin 4 → cvqcPrivate1_Key w) (c : Fin 4 → ℂ) :
    (fun x : cvqcPrivate1_Copies w => ∏ j : Fin 4, (c j • (wordPadMatrix (k j) *ᵥ children j)) (x j)) =
      (∏ j, c j) • pauliCopies (fun j => (k j).1) (fun j => (k j).2) (fun x => ∏ j, children j (x j)) := by
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply, pauliCopies, Pi.add_apply,
    Finset.prod_mul_distrib]

private theorem cvqcPrivate1_noMeasuredPaulis_apply {w : ℕ} (ψ : cvqcPrivate1_Copies w → ℂ) :
    pauliCopies (noMeasuredPaulis w).x (noMeasuredPaulis w).z ψ = ψ := by
  funext x
  simp [noMeasuredPaulis, pauliCopies]

set_option maxHeartbeats 1250000 in
/-- Pointwise, for every original leaf key and every original raw report, the
accepted physical branch is its honest decoded counterpart with the exact
updated ciphertext key and one scalar phase of modulus one. -/
theorem honestPaddedGadgetTree_factor {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w)
    (secret targetH : Bool) (h : ℕ) (k : LeafPads w h) (r : TreeReports w h) :
    let p := gadgetPublicPattern layout targetH
    let keys := distillationTreePadEquiv p h k
    let d := decodeTreeGadgetReports h keys.2 r
    ∃ c : ℂ, ‖c‖ = 1 ∧
      honestPaddedGadgetTree layout secret targetH h k r =
        c • (wordPadMatrix keys.1 *ᵥ rawGadgetTreeRoot layout secret targetH (honestTree w h) d) := by
  dsimp only
  let p := gadgetPublicPattern layout targetH
  induction h with
  | zero =>
    refine ⟨1,norm_one,?_⟩
    rw [one_smul]
    rfl
  | succ h ih =>
    let keys := fun j : Fin 4 => distillationTreePadEquiv p h (k j)
    let live := fun j : Fin 4 => (keys j).1
    let updated := distillationMixedKeySplit p live
    let d := fun j : Fin 4 => decodeTreeGadgetReports h (keys j).2 (r.1 j)
    let dr := decodeGadgetReport updated.2 r.2
    let children := fun j : Fin 4 => rawGadgetTreeRoot layout secret targetH (honestTree w h) (d j)
    let seed := fun x : cvqcPrivate1_Copies w => ∏ j : Fin 4, children j (x j)
    choose c hc he using (fun j : Fin 4 => ih (k j) (r.1 j))
    have hin : (fun x : cvqcPrivate1_Copies w => ∏ j : Fin 4, honestPaddedGadgetTree layout secret targetH h (k j) (r.1 j) (x j)) =
        (∏ j, c j) • pauliCopies (fun j => (live j).1) (fun j => (live j).2) seed := by
      calc
        _ = (fun x : cvqcPrivate1_Copies w => ∏ j : Fin 4, (c j • (wordPadMatrix (live j) *ᵥ children j)) (x j)) := by
          funext x
          exact Finset.prod_congr rfl fun j _ => congrFun (he j) (x j)
        _ = _ := product_pad children live c
    obtain ⟨a, ha, hA⟩ := acceptedGadgetPadded_factor layout secret targetH live seed r.2
    refine ⟨(∏ j, c j) * a, by simp only [norm_mul,norm_prod,hc,ha,Finset.prod_const_one,mul_one], ?_⟩
    have hk : (distillationTreePadEquiv (gadgetPublicPattern layout targetH) (h+1) k).1 = updated.1 := rfl
    have hr : decodeTreeGadgetReports (h+1)
        (distillationTreePadEquiv (gadgetPublicPattern layout targetH) (h+1) k).2 r =
        ((d,dr) : TreeReports w (h+1)) := rfl
    rw [honestPaddedGadgetTree, hk, hr]
    rw [hin, cvqcPrivate1_acceptedGadgetPadded_smul, hA, smul_smul]
    dsimp only [honestTree, rawGadgetTreeRoot]
    rw [cvqcPrivate1_noMeasuredPaulis_apply]
    have hChildren : (fun x : cvqcPrivate1_Copies w => ∏ j : Fin 4,
      framedGadgetTree layout secret targetH (honestTree w h) (d j) (x j)) = seed := by
      simp_rw [← rawGadgetTreeRoot_honest_eq_framed]
      rfl
    rw [hChildren]

theorem wordPad_weight {w : ℕ} (k : cvqcPrivate1_Key w) (ψ : cvqcPrivate1_Word w → ℂ) :
    vectorWeight (wordPadMatrix k *ᵥ ψ) = vectorWeight ψ := by
  unfold vectorWeight
  have hSign (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
    obtain h | h := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b <;> simp [h]
  simp only [wordPadMatrix_apply, norm_mul, hSign, one_mul]
  exact Equiv.sum_comp (Equiv.addRight k.1) (fun x => ‖ψ x‖ ^ 2)

/-- Honest Section 8 distillation with arbitrary original leaf pads. It accepts
with probability one and its accepted output is exactly the trap ciphertext
under the root key computed by the protocol. -/
theorem honestPaddedGadgetTree_output {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret targetH : Bool)
    (h : ℕ) (k : LeafPads w h) :
    let p := gadgetPublicPattern layout targetH
    let keys := distillationTreePadEquiv p h k
    let out := honestPaddedGadgetTree layout secret targetH h k
    let target := wordPadMatrix keys.1 *ᵥ gadgetWholePairPhysicalAmplitudes layout secret targetH
    (∑ r : TreeReports w h, vectorWeight (out r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports w h, out r u * star (out r y)) = target u * star (target y) := by
  dsimp only
  let p := gadgetPublicPattern layout targetH
  let keys := distillationTreePadEquiv p h k
  let d := decodeTreeGadgetReports h keys.2
  let raw := rawGadgetTreeRoot layout secret targetH (honestTree w h)
  let out := honestPaddedGadgetTree layout secret targetH h k
  obtain ⟨hm,hd⟩ := honestGadgetTree_physical layout secret targetH h
  choose c hc he using (fun r : TreeReports w h => honestPaddedGadgetTree_factor layout secret targetH h k r)
  have hFactor (r : TreeReports w h) :
      out r = c r • (wordPadMatrix keys.1 *ᵥ raw (d r)) := he r
  refine ⟨?_, fun u y => ?_⟩
  · have hWeight (r : TreeReports w h) : vectorWeight (out r) = vectorWeight (raw (d r)) := by
      rw [hFactor]
      change (∑ x, ‖(c r • (wordPadMatrix keys.1 *ᵥ raw (d r))) x‖ ^ 2) = _
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      exact wordPad_weight _ _
    calc
      _ = (∑ r, vectorWeight (raw (d r))) := Finset.sum_congr rfl (fun r _ => hWeight r)
      _ = 1 := (Equiv.sum_comp d (fun r => vectorWeight (raw r))).trans hm
  · let u' := u + keys.1.1
    let y' := y + keys.1.1
    let α := PauliBinary.sign (keys.1.2 ⬝ᵥ u')
    let β := PauliBinary.sign (keys.1.2 ⬝ᵥ y')
    have hDyad (r : TreeReports w h) :
        out r u * star (out r y) = (raw (d r) u' * star (raw (d r) y')) * (α * star β) := by
      rw [hFactor]
      simp only [Pi.smul_apply, smul_eq_mul, wordPadMatrix_apply, star_mul]
      have hz : c r * star (c r) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
        norm_num
      calc
        _ = (c r * star (c r)) * ((raw (d r) u' * star (raw (d r) y')) * (α * star β)) := by
          dsimp only [α, β, u', y']
          ac_rfl
        _ = _ := by rw [hz, one_mul]
    calc
      _ = ∑ r, (raw (d r) u' * star (raw (d r) y')) * (α * star β) :=
        Finset.sum_congr rfl fun r _ => hDyad r
      _ = (∑ r, raw r u' * star (raw r y')) * (α * star β) := by
        rw [← Finset.sum_mul, Equiv.sum_comp d (fun r => raw r u' * star (raw r y'))]
      _ = _ := by
        have ht := hd u' y'
        change (∑ r, raw r u' * star (raw r y')) = _ at ht
        rw [ht]
        simp only [wordPadMatrix_apply, star_mul]
        ac_rfl

/-- Honest controlled-CNOT gadget distillation, including the exact simultaneous
terminal gate and corresponding update to the retained ciphertext key. -/
theorem honestPaddedGadgetTree_terminalCNOT {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate1_Block v) ≃ Fin w) (secret : Bool)
    (ctrl tgt : Fin m) (hDistinct : ctrl ≠ tgt) (h : ℕ) (k : LeafPads w h) :
    let p := gadgetPublicPattern layout false
    let key := (distillationTreePadEquiv p h k).1
    let L := gadgetTerminalLowerCNOT layout ctrl tgt hDistinct
    let out := fun r => honestPaddedGadgetTree layout secret false h k r ∘ L.pullback
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret false ∘ L.pullback
    let target := wordPadMatrix (L.padUpdate key) *ᵥ ideal
    (∑ r : TreeReports w h, vectorWeight (out r)) = 1 ∧
      ∀ u y, (∑ r : TreeReports w h, out r u * star (out r y)) = target u * star (target y) := by
  dsimp only
  let L := gadgetTerminalLowerCNOT layout ctrl tgt hDistinct
  let key := (distillationTreePadEquiv (gadgetPublicPattern layout false) h k).1
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret false
  obtain ⟨hm, hd⟩ := honestPaddedGadgetTree_output layout secret false h k
  refine ⟨?_, fun u y => ?_⟩
  · exact (Finset.sum_congr rfl (fun r _ => L.weight_pullback (honestPaddedGadgetTree layout secret false h k r))).trans hm
  · rw [← L.wordPad key ideal]
    exact hd (L.pullback u) (L.pullback y)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeDistillationKeyReplay


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity

private abbrev cvqcPrivate2_Key (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- The live pad of a subtree depends on coordinate-wise sums of its
original leaf keys. These are the leaf offsets for either of the two
nonzero survivor strides in the Clifford propagation table. -/
def distillationSurvivorOffsets (stride : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | height+1 =>
    let previous := distillationSurvivorOffsets stride height
    previous ++ previous.map (fun x => stride*4^height+x)

def distillationReplayKey {n : ℕ} (pattern : Fin n → Bool) (leaves : ℕ → cvqcPrivate2_Key n)
    (first height : ℕ) : cvqcPrivate2_Key n :=
  (fun i => ((distillationSurvivorOffsets (if pattern i then 1 else 2) height).map
      (fun j => (leaves (first+j)).1 i)).sum,
   fun i => ((distillationSurvivorOffsets (if pattern i then 2 else 1) height).map
      (fun j => (leaves (first+j)).2 i)).sum)

@[simp] theorem distillationReplayKey_leaf {n : ℕ} (pattern : Fin n → Bool) (leaves : ℕ → cvqcPrivate2_Key n) (first : ℕ) :
    distillationReplayKey pattern leaves first 0 = leaves first := by
  simp [distillationReplayKey,distillationSurvivorOffsets]

private theorem cvqcPrivate2_replayCoordinate_succ (v : ℕ → ZMod 2) (stride first height : ℕ) :
    ((distillationSurvivorOffsets stride (height+1)).map (fun j => v (first+j))).sum =
      ((distillationSurvivorOffsets stride height).map (fun j => v (first+j))).sum +
      ((distillationSurvivorOffsets stride height).map (fun j => v (first+stride*4^height+j))).sum := by
  simp only [distillationSurvivorOffsets,List.map_append,List.map_map,List.sum_append,Function.comp_def,Nat.add_assoc]

/-- The computed live pad is precisely the original first-copy pad after
the mixed-control update at that node. Measured outcomes can affect
acceptance while the Clifford key replay depends only on the leaf keys. -/
theorem distillationReplayKey_succ {n : ℕ} (pattern : Fin n → Bool) (leaves : ℕ → cvqcPrivate2_Key n) (first height : ℕ) :
    let child (j : Fin 4) := distillationReplayKey pattern leaves (first+j.val*4^height) height
    let updated := mixedDistillationPadUpdate pattern ((fun j => (child j).1),(fun j => (child j).2))
    distillationReplayKey pattern leaves first (height+1) = (updated.1 0,updated.2 0) := by
  intro child updated
  apply Prod.ext
  · funext i
    change ((distillationSurvivorOffsets (if pattern i then 1 else 2) (height+1)).map
      (fun j => (leaves (first+j)).1 i)).sum = updated.1 0 i
    rw [cvqcPrivate2_replayCoordinate_succ (fun j => (leaves j).1 i) (if pattern i then 1 else 2) first height,
      show updated.1 0 i = _ from mixedDistillationPadUpdate_shift pattern _ 0 i]
    cases h : pattern i <;>
      simp [h,propagateXLabels,propagateZLabels,child,distillationReplayKey]
  · funext i
    change ((distillationSurvivorOffsets (if pattern i then 2 else 1) (height+1)).map
      (fun j => (leaves (first+j)).2 i)).sum = updated.2 0 i
    rw [cvqcPrivate2_replayCoordinate_succ (fun j => (leaves j).2 i) (if pattern i then 2 else 1) first height,
      show updated.2 0 i = _ from mixedDistillationPadUpdate_phase pattern _ 0 i]
    cases h : pattern i <;>
      simp [h,propagateXLabels,propagateZLabels,child,distillationReplayKey]

/-- The four pads supplied to a bottom-up native node use the same original
child addresses as its quantum circuit. -/
def FourTreeNode.replayedKeys {n depth : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool)
    (leaves : ℕ → cvqcPrivate2_Key n) (j : Fin 4) : cvqcPrivate2_Key n :=
  distillationReplayKey pattern leaves (node.childLeaf j).val node.1.val

theorem FourTreeNode.replayedKeys_merge {n depth : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool)
    (leaves : ℕ → cvqcPrivate2_Key n) :
    let k := node.replayedKeys pattern leaves
    let u := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
    (u.1 0,u.2 0) = distillationReplayKey pattern leaves (node.childLeaf 0).val (node.1.val+1) := by
  intro k u
  have hBase (j : Fin 4) : (node.childLeaf j).val = (node.childLeaf 0).val+j.val*4^node.1.val := by
    change node.2.val*4^(node.1.val+1)+j.val*4^node.1.val =
      (node.2.val*4^(node.1.val+1)+0*4^node.1.val)+j.val*4^node.1.val
    simp
  unfold u
  have he (j : Fin 4) : k j =
      distillationReplayKey pattern leaves ((node.childLeaf 0).val+j.val*4^node.1.val) node.1.val :=
    congrArg (fun x => distillationReplayKey pattern leaves x node.1.val) (hBase j)
  change ((mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))).1 0,
    (mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))).2 0) = _
  rw [show k = _ from funext he]
  exact (distillationReplayKey_succ pattern leaves (node.childLeaf 0).val node.1.val).symm

/-- A higher node reuses the exact Clifford-updated pad of the node whose
live first register supplies that child. -/
theorem FourTreeNode.replayedKeys_child {n depth : ℕ} (node : FourTreeNode depth) (pattern : Fin n → Bool)
    (leaves : ℕ → cvqcPrivate2_Key n) (j : Fin 4) (hLevel : 0 < node.1.val) :
    ∃ p : FourTreeNode depth, p.1.val+1 = node.1.val ∧
      let ks := p.replayedKeys pattern leaves
      let update := mixedDistillationPadUpdate pattern ((fun k => (ks k).1),(fun k => (ks k).2))
      (update.1 0,update.2 0) = node.replayedKeys pattern leaves j := by
  obtain ⟨p,hHeight,hAddress⟩ := fourTreeChild_root node j hLevel
  refine ⟨p,hHeight,?_⟩
  dsimp only
  rw [p.replayedKeys_merge pattern leaves]
  exact congrArg₂ (distillationReplayKey pattern leaves) (congrArg Fin.val hAddress) hHeight

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalMixedKey


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7500

namespace QSampVerif.Distillation

open scoped Classical

private abbrev cvqcPrivate3_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate3_Key (n : ℕ) := cvqcPrivate3_Word n × cvqcPrivate3_Word n
private abbrev cvqcPrivate3_Copies (n : ℕ) := Fin 4 → cvqcPrivate3_Word n

private theorem cvqcPrivate3_originalFourPad_update_publicFrame {n : ℕ} (pattern : Fin n → Bool) (k : Fin 4 → cvqcPrivate3_Key n) (j : Fin 4) :
    let c := fun j => measurementPadEquiv pattern (k j)
    let b := distillationPadUpdate n ((fun j => (c j).1),(fun j => (c j).2))
    let a := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
    measurementPadEquiv pattern (a.1 j,a.2 j) = (b.1 j,b.2 j) := by
  intro c b a
  have hB : b = (propagateXLabels (fun j => (c j).1),propagateZLabels (fun j => (c j).2)) := rfl
  rw [hB]
  apply Prod.ext <;> funext i <;> cases hp : pattern i <;> fin_cases j <;>
    simp [a,c,measurementPadEquiv,hp,mixedDistillationPadUpdate_shift,
      mixedDistillationPadUpdate_phase,propagateXLabels,propagateZLabels]

private theorem cvqcPrivate3_originalFourCommonMeasured_at {n : ℕ} (b : cvqcPrivate3_Copies n × cvqcPrivate3_Copies n) (j : Fin 3) :
    let f (i : Fin n) := if j = 1 then b.2 j.succ i else b.1 j.succ i
    let g (i : Fin n) := if j = 1 then b.1 j.succ i else b.2 j.succ i
    (trapBlock (commonMeasuredKey b).1 j,trapBlock (commonMeasuredKey b).2 j) = (f,g) := by
  intro f g
  apply Prod.ext <;> funext i <;> fin_cases j <;> simp [commonMeasuredKey,f,g,Fin.isValue]

private theorem cvqcPrivate3_originalFourPhysicalMeasured_at {n : ℕ} (pattern : Fin n → Bool)
    (k : Fin 4 → cvqcPrivate3_Key n) (j : Fin 3) :
    let a := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
    let q := (distillationMixedKeySplit pattern k).2
    let basis (i : Fin n) := if j = 1 then !(pattern i) else pattern i
    measurementPadEquiv basis (a.1 j.succ,a.2 j.succ) = (trapBlock q.1 j,trapBlock q.2 j) := by
  intro a q basis
  apply Prod.ext <;> funext i
  · change (if basis i then a.2 j.succ i else a.1 j.succ i) =
      (if measuredPattern pattern (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i)))
    simp only [basis,measuredPattern,trapJoin,Equiv.symm_apply_apply]
  · change (if basis i then a.1 j.succ i else a.2 j.succ i) =
      (if measuredPattern pattern (finProdFinEquiv (j,i)) then
        trapJoin (fun j => a.1 j.succ) (finProdFinEquiv (j,i))
      else trapJoin (fun j => a.2 j.succ) (finProdFinEquiv (j,i)))
    simp only [basis,measuredPattern,trapJoin,Equiv.symm_apply_apply]

private theorem cvqcPrivate3_originalFourConsumedWord {n : ℕ} (pattern : Fin n → Bool) (k : Fin 4 → cvqcPrivate3_Key n) (j : Fin 3) :
    let c := fun j => measurementPadEquiv pattern (k j)
    let b := distillationPadUpdate n ((fun j => (c j).1),(fun j => (c j).2))
    let q := (distillationMixedKeySplit pattern k).2
    (trapBlock (commonMeasuredKey b).1 j,trapBlock (commonMeasuredKey b).2 j) =
      (trapBlock q.1 j,trapBlock q.2 j) := by
  intro c b q
  rw [cvqcPrivate3_originalFourCommonMeasured_at b j,← cvqcPrivate3_originalFourPhysicalMeasured_at pattern k j]
  have hFrame := cvqcPrivate3_originalFourPad_update_publicFrame pattern k j.succ
  apply Prod.ext <;> funext i
  all_goals
    have hU := congrFun (congrArg Prod.fst hFrame) i
    have hV := congrFun (congrArg Prod.snd hFrame) i
    dsimp only at hU hV
    fin_cases j <;> cases hp : pattern i <;>
      simp [measurementPadEquiv,hp,b,c,Fin.isValue] at hU hV ⊢ <;>
      first | exact hU.symm | exact hV.symm

theorem nativeFourOriginalMixedKey_split {n : ℕ} (pattern : Fin n → Bool) (k : Fin 4 → cvqcPrivate3_Key n) :
    let p := distillationMixedKeySplit pattern k
    let c := fun j => measurementPadEquiv pattern (k j)
    commonNodeKeySplit n ((fun j => (c j).1),(fun j => (c j).2)) =
      (measurementPadEquiv pattern p.1,p.2) := by
  intro p c
  let b := distillationPadUpdate n ((fun j => (c j).1),(fun j => (c j).2))
  let a := mixedDistillationPadUpdate pattern ((fun j => (k j).1),(fun j => (k j).2))
  have hFirst : p.1 = (a.1 0,a.2 0) := rfl
  have hNode : commonNodeKeySplit n ((fun j => (c j).1),(fun j => (c j).2)) =
      ((b.1 0,b.2 0),commonMeasuredKey b) := rfl
  rw [hNode]
  apply Prod.ext
  · rw [hFirst]
    exact (cvqcPrivate3_originalFourPad_update_publicFrame pattern k 0).symm
  · apply Prod.ext <;> funext w
    all_goals
      let t := (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).symm w
      have ht : finProdFinEquiv (t.1,t.2) = w :=
        (congrArg (finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)) (Prod.eta t)).trans
          ((finProdFinEquiv : Fin 3 × Fin n ≃ Fin (3*n)).apply_symm_apply w)
      have h := cvqcPrivate3_originalFourConsumedWord pattern k t.1
      first
      | exact (congrArg (fun w => (commonMeasuredKey b).1 w) ht).symm.trans
          ((congrFun (congrArg Prod.fst h) t.2).trans (congrArg (fun w => p.2.1 w) ht))
      | exact (congrArg (fun w => (commonMeasuredKey b).2 w) ht).symm.trans
          ((congrFun (congrArg Prod.snd h) t.2).trans (congrArg (fun w => p.2.2 w) ht))

end QSampVerif.Distillation

end


