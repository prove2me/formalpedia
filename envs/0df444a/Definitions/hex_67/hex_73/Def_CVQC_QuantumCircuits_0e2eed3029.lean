-- Prove2me | Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
-- name    : CVQC_QuantumCircuits_0e2eed3029
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:37:54.669251+00:00
-- url     : https://prove2.me/theorems/67731865-b53b-5584-b280-711eab8d9e2b
-- title:
--   Section 11 Honest Resources
-- statement:
--   - **Section 11 Honest Resources.** The declaration of an honest gadget trial determines only its public gate and the geometry for that gate.
--   - **Honest Authenticated Trial.** The trap permutation read in exactly the original split block indices.
--   - **Honest Native CCZ Step.** Keep the magic-state and gadget resource pads fixed and install the three incoming data pads at their actual wires 3, 4, and 5.
--   - **Honest Native Schedule.** The selected fresh resources and their exact masks at one location in the target gate list. A CCZ use records the Bell-packet and track layouts.
--
--   The corresponding formal source files are [Lem_QSampVerif_Section11HonestResources](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Section11HonestResources.lean), [Lem_QSampVerif_HonestAuthenticatedTrial](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestAuthenticatedTrial.lean), [Lem_QSampVerif_HonestNativeCCZStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestNativeCCZStep.lean), [Lem_QSampVerif_HonestNativeSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestNativeSchedule.lean), [Lem_QSampVerif_AddressedCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AddressedCNOT.lean), [Lem_QSampVerif_AuthenticatedSelectedTrace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedSelectedTrace.lean), [Lem_QSampVerif_GadgetMaskedMember](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetMaskedMember.lean), [Lem_QSampVerif_GadgetNativeResourceChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetNativeResourceChart.lean), [Lem_QSampVerif_GadgetIndexedEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetIndexedEncoding.lean), [Lem_QSampVerif_GadgetIndexedCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetIndexedCNOT.lean), [Lem_QSampVerif_GadgetResourceEndpoints](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetResourceEndpoints.lean), [Lem_QSampVerif_GadgetRoutedLayers](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetRoutedLayers.lean), [Lem_QSampVerif_GadgetResourceAssembly](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetResourceAssembly.lean), [Lem_QSampVerif_GadgetDistilledSupply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetDistilledSupply.lean), [Lem_QSampVerif_HonestBasicHadamardSupply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestBasicHadamardSupply.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_Section11HonestResources.lean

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

import Definitions.hex_8c.hex_18.Def_CVQC_Cryptography_33b1a87006
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9
import Definitions.hex_f7.hex_ed.Def_CVQC_QuantumCircuits_d1ce3bc019
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_Section11HonestResources


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix

private abbrev cvqcPrivate1_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate1_Block (v : ℕ) := 3 * 7 ^ v

/-- The declaration of an honest gadget trial determines only its public gate
and the geometry for that gate. -/
inductive Section11GadgetType (m : ℕ)
  | hadamard
  | cnot (control target : Fin m) (distinct : control ≠ target)

/-- A fresh, disjoint gadget trial with its actual private order, physical
layout, and original leaf keys. -/
structure Section11GadgetTrial (v : ℕ) where
  arity : ℕ
  width : ℕ
  depth : ℕ
  layout : GadgetEndpoint arity × Fin (cvqcPrivate1_Block v) ≃ Fin width
  order : Bool
  kind : Section11GadgetType arity
  keys : LeafPads width depth

noncomputable def Section11GadgetTrial.branch {v : ℕ} (g : Section11GadgetTrial v) :
    TreeReports g.width g.depth → cvqcPrivate1_Word g.width → ℂ :=
  match g.kind with
  | .hadamard => honestPaddedGadgetTree g.layout g.order true g.depth g.keys
  | .cnot control target h =>
    fun r => honestPaddedGadgetTree g.layout g.order false g.depth g.keys r ∘
      (gadgetTerminalLowerCNOT g.layout control target h).pullback

noncomputable def Section11GadgetTrial.target {v : ℕ} (g : Section11GadgetTrial v) :
    cvqcPrivate1_Word g.width → ℂ :=
  match g.kind with
  | .hadamard =>
    let p := gadgetPublicPattern g.layout true
    wordPadMatrix (distillationTreePadEquiv p g.depth g.keys).1 *ᵥ
      gadgetWholePairPhysicalAmplitudes g.layout g.order true
  | .cnot control target h =>
    let p := gadgetPublicPattern g.layout false
    let C := gadgetTerminalLowerCNOT g.layout control target h
    wordPadMatrix (C.padUpdate (distillationTreePadEquiv p g.depth g.keys).1) *ᵥ
      (gadgetWholePairPhysicalAmplitudes g.layout g.order false ∘ C.pullback)

theorem Section11GadgetTrial.output {v : ℕ} (g : Section11GadgetTrial v) :
    (∑ r, vectorWeight (g.branch r)) = 1 ∧
      ∀ x y, (∑ r, g.branch r x * star (g.branch r y)) = g.target x * star (g.target y) := by
  unfold Section11GadgetTrial.branch Section11GadgetTrial.target
  cases h : g.kind with
  | hadamard => exact honestPaddedGadgetTree_output g.layout g.order true g.depth g.keys
  | cnot control target distinct =>
    exact honestPaddedGadgetTree_terminalCNOT g.layout g.order control target distinct g.depth g.keys

/-- The ordinary zero bank and freshly assigned mixed-arity gadget bank have
separate initial authenticated leaves and their own report coordinates. -/
structure Section11ResourceBank (v zeroRoots gadgetRoots : ℕ) where
  π : Equiv.Perm (Fin (cvqcPrivate1_Block v))
  zeroDepth : Fin zeroRoots → ℕ
  zeroKeys : ∀ j, LeafPads (cvqcPrivate1_Block v) (zeroDepth j)
  gadget : Fin gadgetRoots → Section11GadgetTrial v

namespace Section11ResourceBank

private abbrev cvqcPrivate1_Id (zeros gadgets : ℕ) := Fin zeros ⊕ Fin gadgets

def Report {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    cvqcPrivate1_Id zeros gadgets → Type
  | .inl i => TreeReports (cvqcPrivate1_Block v) (B.zeroDepth i)
  | .inr i => TreeReports (B.gadget i).width (B.gadget i).depth

abbrev Basis {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    cvqcPrivate1_Id zeros gadgets → Type
  | .inl _ => cvqcPrivate1_Word (cvqcPrivate1_Block v)
  | .inr i => cvqcPrivate1_Word (B.gadget i).width

noncomputable instance reportFintype {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : cvqcPrivate1_Id zeros gadgets) : Fintype (B.Report i) := by
  cases i <;> exact inferInstanceAs (Fintype (TreeReports _ _))

instance basisFintype {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : cvqcPrivate1_Id zeros gadgets) : Fintype (B.Basis i) := by
  cases i <;> exact inferInstanceAs (Fintype (cvqcPrivate1_Word _))

noncomputable def branch {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    ∀ i : cvqcPrivate1_Id zeros gadgets, B.Report i → B.Basis i → ℂ
  | .inl i => honestPaddedZeroTree B.π (B.zeroDepth i) (B.zeroKeys i)
  | .inr i => (B.gadget i).branch

def zeroRootKeys {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : Fin zeros) : cvqcPrivate1_Word (cvqcPrivate1_Block v) × cvqcPrivate1_Word (cvqcPrivate1_Block v) :=
  (distillationTreePadEquiv (fun _ => false) (B.zeroDepth i) (B.zeroKeys i)).1

noncomputable def target {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    ∀ i : cvqcPrivate1_Id zeros gadgets, B.Basis i → ℂ
  | .inl i => wordPadMatrix (B.zeroRootKeys i) *ᵥ trapZeroPlaintextAmplitudes v B.π
  | .inr i => (B.gadget i).target

theorem trial_output {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets)
    (i : cvqcPrivate1_Id zeros gadgets) :
    (∑ r, ∑ x, ‖B.branch i r x‖ ^ 2) = 1 ∧
      ∀ x y, (∑ r, B.branch i r x * star (B.branch i r y)) = B.target i x * star (B.target i y) := by
  cases i with
  | inl i => exact honestPaddedZeroTree_output B.π (B.zeroDepth i) (B.zeroKeys i)
  | inr i => exact (B.gadget i).output

/-- The concrete combined Bank trial accepts with probability one and gives
exactly its ordered product of authenticated zero and fresh gadget outputs. -/
theorem output {v zeros gadgets : ℕ} (B : Section11ResourceBank v zeros gadgets) :
    (∑ r, ∑ x, ‖bankBranch B.branch r x‖ ^ 2) = 1 ∧
      ∀ x y, (∑ r, bankBranch B.branch r x * star (bankBranch B.branch r y)) =
        (∏ i, B.target i (x i)) * star (∏ i, B.target i (y i)) :=
  ⟨honestBank_mass B.branch (fun i => (B.trial_output i).1),
    honestBank_dyad B.branch B.target (fun i => (B.trial_output i).2)⟩

/-- Select the intended ordinary roots for data, work and spare rows and retain
the exact lifted key used by the physical raw-report adapter. -/
theorem initialized_input {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical) (assign : Fin rows ↪ Fin zeros)
    (x : Qubits physical) :
    (realCopyRowPad (selectedTrapRowKey locate assign B.zeroRootKeys) *ᵥ
      selectedTrapZeroInput locate B.π) x =
      ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i) :=
  selectedTrapZeroInput_ciphertext locate assign B.π B.zeroRootKeys x

/-- In the actual joint experiment, reorder the original ordinary address
space by the verifier's assignment and trace only the unassigned zero roots.
Every fresh gadget remains in the joint output with its own exact key. -/
theorem initialized_joint_density {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin physical) (assign : Fin rows ↪ Fin zeros)
    (x y : Qubits physical) (gx gy : ∀ i : Fin gadgets, cvqcPrivate1_Word (B.gadget i).width) :
    let U := {j : Fin zeros // j ∉ Set.range assign}
    let assemble : Qubits physical → (∀ i : Fin gadgets, cvqcPrivate1_Word (B.gadget i).width) →
      (U → cvqcPrivate1_Word (cvqcPrivate1_Block v)) → (∀ i : cvqcPrivate1_Id zeros gadgets, B.Basis i) := fun input g discard i =>
      match i with
      | .inl j => Sum.elim (trapBankRowChart locate input) discard ((selectedBankSplit assign).symm j)
      | .inr j => g j
    let init := realCopyRowPad (selectedTrapRowKey locate assign B.zeroRootKeys) *ᵥ selectedTrapZeroInput locate B.π
    let kept := fun input (g : ∀ i : Fin gadgets, cvqcPrivate1_Word (B.gadget i).width) =>
      init input * ∏ j, (B.gadget j).target (g j)
    (∑ raw, ∑ z, bankBranch B.branch raw (assemble x gx z) * star (bankBranch B.branch raw (assemble y gy z))) =
      kept x gx * star (kept y gy) := by
  classical
  dsimp only
  let U := {j : Fin zeros // j ∉ Set.range assign}
  let chart := trapBankRowChart locate
  let assemble : Qubits physical → (∀ i : Fin gadgets, cvqcPrivate1_Word (B.gadget i).width) →
      (U → cvqcPrivate1_Word (cvqcPrivate1_Block v)) → (∀ i : cvqcPrivate1_Id zeros gadgets, B.Basis i) := fun input g discard i =>
      match i with
      | .inl j => Sum.elim (chart input) discard ((selectedBankSplit assign).symm j)
      | .inr j => g j
  let init := realCopyRowPad (selectedTrapRowKey locate assign B.zeroRootKeys) *ᵥ selectedTrapZeroInput locate B.π
  let kept := fun input (g : ∀ i : Fin gadgets, cvqcPrivate1_Word (B.gadget i).width) =>
    init input * ∏ j, (B.gadget j).target (g j)
  let rem := fun z : U → cvqcPrivate1_Word (cvqcPrivate1_Block v) => ∏ j, B.target (.inl j.1) (z j)
  have hWeight (i : Fin zeros) : vectorWeight (B.target (.inl i)) = 1 :=
    (wordPad_weight (B.zeroRootKeys i) _).trans (trapZeroPlaintext_normalized v B.π)
  have hNorm : (∑ z, ‖rem z‖ ^ 2) = 1 := by
    simp only [rem, norm_prod, ← Finset.prod_pow]
    exact (Fintype.prod_sum (fun (j : U) z => ‖B.target (.inl j.1) z‖ ^ 2)).symm.trans
      (Finset.prod_congr rfl (fun j _ => hWeight j.1) |>.trans (by simp))
  have hSplit (input : Qubits physical) (g : ∀ i : Fin gadgets, cvqcPrivate1_Word (B.gadget i).width)
      (z : U → cvqcPrivate1_Word (cvqcPrivate1_Block v)) :
      (∏ i, B.target i (assemble input g z i)) = kept input g * rem z := by
    rw [Fintype.prod_sum_type]
    change (∏ j, B.target (.inl j) (Sum.elim (chart input) z ((selectedBankSplit assign).symm j))) *
      (∏ j, (B.gadget j).target (g j)) = kept input g * rem z
    rw [selectedBank_factor (A := cvqcPrivate1_Word (cvqcPrivate1_Block v)) assign (fun j => B.target (.inl j)) (chart input) z,
      ← B.initialized_input locate assign input]
    unfold kept
    change (init input * rem z) * (∏ j, (B.gadget j).target (g j)) =
      (init input * ∏ j, (B.gadget j).target (g j)) * rem z
    ac_rfl
  change (∑ raw, ∑ z, bankBranch B.branch raw (assemble x gx z) * star (bankBranch B.branch raw (assemble y gy z))) =
    kept x gx * star (kept y gy)
  rw [Finset.sum_comm]
  calc
    _ = ∑ z, (kept x gx * rem z) * star (kept y gy * rem z) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [B.output.2, hSplit, hSplit]
    _ = (kept x gx * star (kept y gy)) * ∑ z, ((‖rem z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      have hR : rem z * star (rem z) = ((‖rem z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hR, star_mul]
      ac_rfl
    _ = _ := by rw [← Complex.ofReal_sum, hNorm, Complex.ofReal_one, mul_one]

/-- The physical real-copy adapter reads the actual designated root
ciphertexts with their retained pads. Its decoded branch law is that of the
given physical circuit on the initialized trap-encoded input. -/
theorem initialized_compiled_readout {v zeros gadgets rows n : ℕ}
    (B : Section11ResourceBank v zeros gadgets)
    (locate : Fin rows × Fin (cvqcPrivate1_Block v) ≃ Fin (n+2)) (assign : Fin rows ↪ Fin zeros)
    (c : Layered n) (slots : ℕ) (hSlots : (brickworkCompiledStrips c).length ≤ slots)
    (reports : ℕ → RealCopyColumnRecord (n+2)) (raw : Qubits (n+2)) :
    let key := selectedTrapRowKey locate assign B.zeroRootKeys
    let input := fun x : Qubits (n+2) => ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i)
    let state := selectedTrapZeroInput locate B.π
    let run := runRealCopyCompiled c slots key reports
    ‖(run.2 *ᵥ input) raw‖ ^ 2 =
      ((2 : ℝ) ^ (n+2))⁻¹ ^ (8 * slots) *
        ‖runLayered (brickworkPaddedCircuit c) state (realCopyDecodeOutput run.1 raw)‖ ^ 2 := by
  dsimp only
  let key := selectedTrapRowKey locate assign B.zeroRootKeys
  let state := selectedTrapZeroInput locate B.π
  have hIn : (fun x => ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i)) =
      realCopyRowPad key *ᵥ state := funext fun x => (B.initialized_input locate assign x).symm
  rw [hIn]
  exact runRealCopyCompiled_readout c slots hSlots key reports state raw

end Section11ResourceBank
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestAuthenticatedTrial


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms TrapCode
open scoped Matrix

private abbrev cvqcPrivate2_BlockSize (v : ℕ) := 3 * 7 ^ v

/-- The trap permutation read in exactly the original split block indices. -/
def splitTrapPermutation {v : ℕ} (π : Equiv.Perm (Fin (cvqcPrivate2_BlockSize v))) : Equiv.Perm (Positions v) :=
  let e : Positions v ≃ Fin (cvqcPrivate2_BlockSize v) := finProdFinEquiv
  (e.trans π).trans e.symm

@[simp] theorem flatTrapPermutation_split {v : ℕ} (π : Equiv.Perm (Fin (cvqcPrivate2_BlockSize v))) :
    flatTrapPermutation (splitTrapPermutation π) = π := by
  apply Equiv.ext
  intro i
  let e : Positions v ≃ Fin (cvqcPrivate2_BlockSize v) := finProdFinEquiv
  change e (e.symm (π (e (e.symm i)))) = π i
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Use the exact surviving physical masks of each assigned zero root. -/
def Section11ResourceBank.initialRegisterKeys {v zeros gadgets rows : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros) : RegisterKeys v rows :=
  fun i =>
    let p := B.zeroRootKeys (assign i)
    let e : Positions v ≃ Fin (cvqcPrivate2_BlockSize v) := finProdFinEquiv
    ⟨p.1 ∘ e, p.2 ∘ e⟩

private theorem cvqcPrivate2_flatTrapReport_compunflat {v : ℕ} (x : Fin (cvqcPrivate2_BlockSize v) → ZMod 2) :
    flatTrapReport (x ∘ (finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate2_BlockSize v))) = x := by
  funext i
  let e : Positions v ≃ Fin (cvqcPrivate2_BlockSize v) := finProdFinEquiv
  change x (e (e.symm i)) = x i
  rw [e.apply_symm_apply]

theorem Section11ResourceBank.initialRegisterKeys_physical {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    (locate : Fin rows × Fin (cvqcPrivate2_BlockSize v) ≃ Fin physical) :
    physicalRegisterKey locate (B.initialRegisterKeys assign) = selectedTrapRowKey locate assign B.zeroRootKeys := by
  funext j
  unfold physicalRegisterKey Section11ResourceBank.initialRegisterKeys selectedTrapRowKey
  simp only [Function.Embedding.refl_apply, cvqcPrivate2_flatTrapReport_compunflat]

private theorem cvqcPrivate2_physicalRegisterEncoding_zero {v rows physical : ℕ}
    (locate : Fin rows × Fin (cvqcPrivate2_BlockSize v) ≃ Fin physical) (π : Equiv.Perm (Positions v)) :
    physicalRegisterEncoding locate π *ᵥ zeroState rows = selectedTrapZeroInput locate (flatTrapPermutation π) := by
  funext x
  rw [selectedTrapZeroInput_encoded]
  rfl

/-- The actual selected output of the honest resource bank initializes the
logical protocol under exactly its own surviving authentication keys. -/
theorem Section11ResourceBank.initialized_authenticated_input {v zeros gadgets rows physical : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    (locate : Fin rows × Fin (cvqcPrivate2_BlockSize v) ≃ Fin physical) (x : Qubits physical) :
    encodeRegister v rows (splitTrapPermutation B.π) (B.initialRegisterKeys assign)
      (fun b (_ : Unit) => zeroState rows b) (physicalRowReport locate x) () =
      ∏ i, B.target (.inl (assign i)) (trapBankRowChart locate x i) := by
  have h := congrFun (encodeRegister_physical_rows locate (splitTrapPermutation B.π) (B.initialRegisterKeys assign)
    (fun b (_ : Unit) => zeroState rows b) ()) x
  rw [B.initialRegisterKeys_physical assign locate, cvqcPrivate2_physicalRegisterEncoding_zero, flatTrapPermutation_split] at h
  exact h.trans (B.initialized_input locate assign x)

private theorem cvqcPrivate2_logicalFold_real {rows : ℕ} (gs : List (RealInstr rows)) (ψ : Qubits rows → ℝ) :
    gs.foldl (fun f g => logicalInstruction g f) (fun b (_ : Unit) => (ψ b : ℂ)) =
      fun b (_ : Unit) => (gs.foldl (fun f g => g.apply f) ψ b : ℂ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have h : logicalInstruction g (fun b (_ : Unit) => (ψ b : ℂ)) =
        fun b (_ : Unit) => (g.apply ψ b : ℂ) :=
      funext fun b => funext fun r => logicalInstruction_real g (fun y (_ : Unit) => ψ y) b r
    rw [h, ih]

/-- Once the actual witnesses for the scheduled H and CCZ uses are installed,
the jointly initialized trial has the exact real target Born law for every
decoded output. In particular this instantiates H with its actual instrument
and derives the common chronological law independently of the choice of
original leaf keys, private layout and output restriction. -/
theorem Section11ResourceBank.honest_decoded_target {v zeros gadgets rows : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    {gs : List (RealInstr rows)}
    (P : HonestAuthenticatedSchedule v rows Unit (splitTrapPermutation B.π) gs)
    (b : Qubits rows) :
    P.decodedMass (B.initialRegisterKeys assign) (fun x (_ : Unit) => zeroState rows x) b () =
      (RealInstr.run gs (fun _ => false) b) ^ 2 := by
  rw [P.decodedMass_eq]
  have hInput : (fun x (_ : Unit) => zeroState rows x) =
      (fun x (_ : Unit) => ((if x = (fun _ => false) then 1 else 0 : ℝ) : ℂ)) := by
    funext x r
    by_cases h : x = (fun _ => false) <;> simp [zeroState, h]
  rw [hInput, cvqcPrivate2_logicalFold_real]
  simp [RealInstr.run, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestNativeCCZStep


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode

/-- Keep the magic-state and gadget resource pads fixed and install the
three incoming data pads at their actual wires 3, 4, and 5. -/
def loadNativeUseKeys {v : ℕ} (resource : NativeUseKeys v) (data : RegisterKeys v 3) : NativeUseKeys v
  | .inl i => match (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm i with
    | .inl _ => resource (useWire i)
    | .inr j => data j
  | .inr j => resource (.inr j)

private theorem cvqcPrivate3_loadNativeUseKeys_data {v : ℕ} (resource : NativeUseKeys v) (data : RegisterKeys v 3) :
    activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data) ∘ Fin.natAdd 3 = data := by
  funext j
  fin_cases j <;> rfl

/-- Tensor the fresh fixed-key resource into the three live input blocks. -/
private noncomputable def cvqcPrivate3_appendMagicCipher {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (initial : RegisterKeys v 6) :
    UseCipher v 3 Ref →ₗ[ℂ] UseCipher v 6 Ref where
  toFun f a r := encodeRegister v 3 π (initial ∘ Fin.castAdd 3)
    (fun b (_ : Unit) => (magicState (b 0,b 1,b 2) : ℂ)) (a ∘ Fin.castAdd 3) () *
    f (a ∘ Fin.natAdd 3) r
  map_add' f g := by funext a r; exact mul_add _ _ _
  map_smul' c f := by funext a r; exact mul_left_comm _ _ _

private theorem cvqcPrivate3_appendMagicCipher_factor {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (resource : NativeUseKeys v) (data : RegisterKeys v 3) (ψ : UsePlain 3 Ref) :
    cvqcPrivate3_appendMagicCipher π (activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data))
      (encodeRegister v 3 π data ψ) =
      encodeRegister v 6 π (activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data))
        (fun y q => (magicState (y 0,y 1,y 2) : ℂ) * ψ ![y 3,y 4,y 5] q) := by
  funext a r
  let key := activeUseKeys (by decide : 6 ≤ 6) (loadNativeUseKeys resource data)
  let φ : Bits → Ref → ℂ := fun b q => ψ ![b.1,b.2.1,b.2.2] q
  have h := encodeNativeUseInput π key φ a r
  rw [cvqcPrivate3_loadNativeUseKeys_data] at h
  have hEta (b : Qubits 3) : ![b 0,b 1,b 2] = b := by
    funext j
    fin_cases j <;> rfl
  simp only [φ, hEta] at h
  exact h.symm

private theorem cvqcPrivate3_encodeRegister_smul {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n) (z : ℂ) (ψ : UsePlain n Ref) :
    encodeRegister v n π key (z • ψ) = z • encodeRegister v n π key ψ := by
  funext a r
  simp only [encodeRegister, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm _ z]

/-- The honest local CCZ instrument, using the actual encrypted resource
injection and accepted physical branch on arbitrary coherent live data. -/
noncomputable def honestNativeCCZStep {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v) :
    HonestAuthenticatedStep v 3 Ref π (.ccz (0 : Fin 3) 1 2) where
  physical key raw :=
    let k := loadNativeUseKeys resource key
    match decodeNativeUse split tr π aux k raw.1 with
    | none => 0
    | some lab =>
      let program := nativeHonestUseProgram split tr π aux lab.2.2
      (program.physical k (nativeUseBranchEquiv v raw)).comp
        (cvqcPrivate3_appendMagicCipher π (activeUseKeys (by decide : 6 ≤ 6) k))
  update key raw := updateNativeUseKeys split tr π aux (loadNativeUseKeys resource key) raw.1
  scale key raw := nativeAcceptedCoeff split tr π aux (loadNativeUseKeys resource key) raw.1 raw.2
  factor key raw ψ := by
    dsimp only
    set k := loadNativeUseKeys resource key
    set d := decodeNativeUse split tr π aux k raw.1
    have hupdate : updateNativeUseKeys split tr π aux k raw.1 =
        d.map (fun lab => activeUseKeys (by decide : 3 ≤ 6)
          (useKeyTrajectory split tr π lab.1 lab.2.1 lab.2.2 k)) := rfl
    rw [hupdate]
    cases hD : d with
    | none => rfl
    | some lab =>
      simp only [LinearMap.comp_apply, Option.map_some]
      rw [cvqcPrivate3_appendMagicCipher_factor, HonestUseProgram.physical_factor, nativeHonestUseProgram_logical_ccz]
      set trace := nativeUseFactors split tr π aux lab.2.2 nativeUseInstructions (nativeUseBranchEquiv v raw) k
      set final := useKeyTrajectory split tr π lab.1 lab.2.1 lab.2.2 k
      have hKey := nativeUseFactors_finalKey split tr π aux k raw.1 raw.2 lab.2.2
      change trace.map Prod.fst = d.bind _ at hKey
      rw [hD] at hKey
      simp only [Option.bind_some] at hKey
      change trace.map Prod.fst = some final at hKey
      have hs : nativeAcceptedCoeff split tr π aux k raw.1 raw.2 = (branchScale : ℂ) * trace.elim 0 Prod.snd := by
        unfold nativeAcceptedCoeff
        change d.elim _ _ = _
        rw [hD]
        exact congrArg (fun b => (branchScale : ℂ) *
          (nativeUseFactors split tr π aux lab.2.2 nativeUseInstructions (nativeUseBranchEquiv v b) k).elim 0 Prod.snd)
          (Prod.eta raw)
      rw [hs]
      cases hT : trace with
      | none => rw [hT] at hKey; cases hKey
      | some p =>
        rcases p with ⟨next,z⟩
        rw [hT] at hKey
        have hNext : next = final := Option.some.inj hKey
        rw [hNext]
        dsimp only [Option.elim_some]
        rw [cvqcPrivate3_encodeRegister_smul, smul_smul, mul_comm z (branchScale : ℂ)]
  rejectScale key raw h := by
    let d := decodeNativeUse split tr π aux (loadNativeUseKeys resource key) raw.1
    change d.map _ = none at h
    change d.elim 0 _ = 0
    cases hd : d with
    | none => rfl
    | some lab => rw [hd] at h; cases h
  totalScale key := nativeAcceptedCoeff_total split tr π aux (loadNativeUseKeys resource key)

/-- Place the fully checked local CCZ action at any distinct data addresses
in a larger authenticated register, preserving all coherent spectators. -/
noncomputable def honestNativeCCZAt {Ref : Type*} {v n : ℕ}
    (select : Fin 3 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v))) (resource : NativeUseKeys v) :
    HonestAuthenticatedStep v n Ref π (.ccz (select 0) (select 1) (select 2)) :=
  placeHonestCCZStep select π (honestNativeCCZStep split tr π aux resource)

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestNativeSchedule


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms CCZInjection

/-- The selected fresh resources and their exact masks at one location in
the target gate list. A CCZ use records the Bell-packet and track layouts. -/
inductive HonestGateResources (v n : ℕ) : RealInstr n → Type
  | hadamard (i : Fin n) (first second : Pad (Positions v)) : HonestGateResources v n (.h i)
  | ccz (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
      (aux : UseAuxiliaryPads (Pad (Positions v))) (keys : NativeUseKeys v) :
      HonestGateResources v n (.ccz a b c)

/-- The three original physical addresses of a native CCZ instruction. -/
def cczAddresses {n : ℕ} (a b c : Fin n) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : Fin 3 ↪ Fin n where
  toFun := ![a,b,c]
  inj' i j h := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (ab h).elim
    · exact (ac h).elim
    · exact (ab h.symm).elim
    · rfl
    · exact (bc h).elim
    · exact (ac h.symm).elim
    · exact (bc h.symm).elim
    · rfl

/-- Instantiate the honest physical gadget with the supplied initializer
and known keys, on the exact gate addresses from the specification. -/
noncomputable def HonestGateResources.step {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {g : RealInstr n} → HonestGateResources v n g → HonestAuthenticatedStep v n Ref π g
  | _, .hadamard i first second => honestHadamardStep v n π i first second
  | _, .ccz a b c ab ac bc split tracks aux keys =>
    honestNativeCCZAt (cczAddresses a b c ab ac bc) split tracks π aux keys

/-- Separate resource specifications in chronological instruction order. -/
inductive HonestCircuitResources (v n : ℕ) : List (RealInstr n) → Type
  | nil : HonestCircuitResources v n []
  | cons {g : RealInstr n} {gs : List (RealInstr n)}
      (now : HonestGateResources v n g) (rest : HonestCircuitResources v n gs) :
      HonestCircuitResources v n (g :: gs)

noncomputable def HonestCircuitResources.schedule {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v)) :
    {gs : List (RealInstr n)} → HonestCircuitResources v n gs → HonestAuthenticatedSchedule v n Ref π gs
  | _, .nil => .nil
  | _, .cons first rest => .cons (first.step π) (rest.schedule π)

end QSampVerif.TrapCode

namespace QSampVerif

open QAlgorithms TrapCode

/-- The concrete supplied-resource instrument evaluates every compilable
H/CCZ instruction chronologically, starting with the selected zero bank
and keeping the exact decoder's Born law for each final basis output. -/
theorem Section11ResourceBank.honest_native_decoded_target {v zeros gadgets rows : ℕ}
    (B : Section11ResourceBank v zeros gadgets) (assign : Fin rows ↪ Fin zeros)
    {gs : List (RealInstr rows)} (supply : HonestCircuitResources v rows gs) (b : Qubits rows) :
    (supply.schedule (splitTrapPermutation B.π)).decodedMass (B.initialRegisterKeys assign)
      (fun x (_ : Unit) => zeroState rows x) b () =
      (RealInstr.run gs (fun _ => false) b) ^ 2 :=
  QSampVerif.Section11ResourceBank.honest_decoded_target B assign
    (supply.schedule (splitTrapPermutation B.π)) b

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AddressedCNOT


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary CCZInjection

/-- A binary row update matching one selected ciphertext CNOT. -/
def addressCnotBinary {n : ℕ} (address : Fin 2 ↪ Fin n) (a : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  Function.update a (address 1) (a (address 1) + a (address 0))

private theorem cvqcPrivate5_logicalCnotBits {Ref : Type*} {n : ℕ} (address : Fin 2 ↪ Fin n)
    (ψ : Qubits n → Ref → ℂ) (a : Fin n → ZMod 2) (r : Ref) :
    logicalCNOTAt address ψ (bitsEquiv n a) r = ψ (bitsEquiv n (addressCnotBinary address a)) r := by
  apply congrArg (fun x => ψ x r)
  funext i
  change Function.update (bitsEquiv n a) (address 1)
      (xor (bitsEquiv n a (address 0)) (bitsEquiv n a (address 1))) i =
      bitsEquiv n (Function.update a (address 1) (a (address 1) + a (address 0))) i
  by_cases h : i = address 1
  · subst i
    rw [Function.update_self]
    change xor (decide (a (address 0) = 1)) (decide (a (address 1) = 1)) =
      decide (Function.update a (address 1) (a (address 1) + a (address 0)) (address 1) = 1)
    rw [Function.update_self]
    exact (by decide : ∀ x y : ZMod 2, xor (decide (x=1)) (decide (y=1)) = decide (y+x=1)) _ _
  rw [Function.update_of_ne h]
  change decide (a i = 1) = decide (Function.update a (address 1) (a (address 1) + a (address 0)) i = 1)
  rw [Function.update_of_ne h]

/-- Pullback through a literal addressed CNOT word uses its binary updates in reverse order. -/
theorem addressedCnot_logical_pullback {G Ref : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (ψ : Qubits n → Ref → ℂ) (a : Fin n → ZMod 2) (r : Ref) :
    TriorthogonalCCZ.runAddressedCnotLogical address gates ψ (bitsEquiv n a) r =
      ψ (bitsEquiv n (gates.reverse.foldl (fun x g => addressCnotBinary (address g) x) a)) r := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have h : TriorthogonalCCZ.runAddressedCnotLogical address (g::gs) ψ =
        TriorthogonalCCZ.runAddressedCnotLogical address gs (logicalCNOTAt (address g) ψ) := rfl
    rw [h, ih, cvqcPrivate5_logicalCnotBits, List.reverse_cons, List.foldl_append]
    rfl

/-- If no control is ever a target, the literal addressed CNOT word accumulates
exactly the specified source values at each destination. A destination may
receive many distinct or repeated edges. -/
theorem addressedCnot_binary_bipartite {G : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (hd : ∀ g ∈ gates, ∀ h ∈ gates, address g 0 ≠ address h 1)
    (a : Fin n → ZMod 2) (i : Fin n) :
    gates.foldl (fun x g => addressCnotBinary (address g) x) a i =
      a i + (gates.map (fun g => if i = address g 1 then a (address g 0) else 0)).sum := by
  induction gates generalizing a with
  | nil => simp
  | cons g gs ih =>
    let next := addressCnotBinary (address g) a
    have hs : ∀ u ∈ gs, ∀ w ∈ gs, address u 0 ≠ address w 1 :=
      fun u hu w hw => hd u (List.mem_cons_of_mem _ hu) w (List.mem_cons_of_mem _ hw)
    have ha : (gs.map (fun h => if i = address h 1 then next (address h 0) else 0)) =
        gs.map (fun h => if i = address h 1 then a (address h 0) else 0) := by
      apply List.map_congr_left
      intro h hh
      have hw : next (address h 0) = a (address h 0) :=
        Function.update_of_ne (hd h (List.mem_cons_of_mem _ hh) g List.mem_cons_self) _ a
      rw [hw]
    change gs.foldl (fun x g => addressCnotBinary (address g) x) next i = _
    rw [ih hs next, ha, List.map_cons, List.sum_cons]
    have hi : next i = a i + if i = address g 1 then a (address g 0) else 0 := by
      by_cases he : i = address g 1
      · subst i
        simp only [next, addressCnotBinary, Function.update_self, if_true]
      · simp only [next, addressCnotBinary, Function.update_of_ne he, if_neg he, add_zero]
    rw [hi, add_assoc]

/-- The same parity rule describes the amplitude pullback for a bipartite
network, independent of the written execution order within that network. -/
theorem addressedCnot_logical_bipartite {G Ref : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gates : List G) (hd : ∀ g ∈ gates, ∀ h ∈ gates, address g 0 ≠ address h 1)
    (ψ : Qubits n → Ref → ℂ) (a : Fin n → ZMod 2) (r : Ref) :
    TriorthogonalCCZ.runAddressedCnotLogical address gates ψ (bitsEquiv n a) r =
      ψ (bitsEquiv n (fun i => a i + (gates.map (fun g => if i = address g 1 then a (address g 0) else 0)).sum)) r := by
  rw [addressedCnot_logical_pullback]
  apply congrArg (fun x => ψ (bitsEquiv n x) r)
  funext i
  have hrev : ∀ g ∈ gates.reverse, ∀ h ∈ gates.reverse, address g 0 ≠ address h 1 :=
    fun g hg h hh => hd g (List.mem_reverse.mp hg) h (List.mem_reverse.mp hh)
  rw [addressedCnot_binary_bipartite address gates.reverse hrev, List.map_reverse, List.sum_reverse]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedSelectedTrace


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Classical

abbrev OutsideSelection {m n : ℕ} (select : Fin m ↪ Fin n) :=
  {j : Fin n // j ∉ Set.range select}

/-- Ciphertext tensor encoding on the exact complement of a selected address
embedding, retaining the original pad of each omitted block. -/
noncomputable def encodeOutsideSelection {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (φ : (OutsideSelection select → Bool) → ℂ)
    (a : OutsideSelection select → Report v) : ℂ :=
  ∑ b : OutsideSelection select → Bool,
    (∏ j, cipherBasis v π (k j.1) (b j) (a j)) * φ b

/-- A product between selected data and its independent discarded register
stays a product beneath the trap encoding, in the actual native coordinates. -/
theorem encodeRegister_selected_product {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (ψ : Qubits m → Ref → ℂ) (φ : (OutsideSelection select → Bool) → ℂ)
    (a : RegisterBasis v m) (o : OutsideSelection select → Report v) (r : Ref) :
    encodeRegister v n π k
      (fun b t => ψ ((selectedRegister select Bool b).1) t * φ ((selectedRegister select Bool b).2))
      ((selectedRegister select (Report v)).symm (a,o)) r =
      encodeRegister v m π (k ∘ select) ψ a r * encodeOutsideSelection select π k φ o := by
  rw [encodeRegister_select select]
  simp only [← selectedRegister_apply_used select, ← selectedRegister_apply_unused select, Equiv.apply_symm_apply]
  have h : focusSelectedRegister select π k
      (fun b t => ψ ((selectedRegister select Bool b).1) t * φ ((selectedRegister select Bool b).2)) =
      fun b ar => ψ b ar.2 * encodeOutsideSelection select π k φ ar.1 := by
    funext b ar
    unfold focusSelectedRegister encodeOutsideSelection
    simp only [Equiv.apply_symm_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h]
  unfold encodeRegister
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem encodeOutsideSelection_weight {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (φ : (OutsideSelection select → Bool) → ℂ) :
    (∑ a, ‖encodeOutsideSelection select π k φ a‖ ^ 2) = ∑ b, ‖φ b‖ ^ 2 := by
  let R := OutsideSelection select
  let d := Fintype.card R
  let e : R ≃ Fin d := Fintype.equivFin R
  let changeBasis (A : Type) := Equiv.arrowCongr e (Equiv.refl A)
  let k' j := k (e.symm j).1
  let φ' (b : Qubits d) (_ : Unit) := φ ((changeBasis Bool).symm b)
  have h (a : R → Report v) :
      encodeOutsideSelection select π k φ a = encodeRegister v d π k' φ' (changeBasis (Report v) a) () := by
    unfold encodeOutsideSelection encodeRegister
    rw [← Equiv.sum_comp (changeBasis Bool).symm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Equiv.prod_comp e.symm]
    have hB (j : Fin d) : (changeBasis Bool).symm b (e.symm j) = b j := by
      change b (e (e.symm j)) = _
      rw [e.apply_symm_apply]
    simp only [hB]
    rfl
  have hN := Equiv.sum_comp (changeBasis (Report v))
    (fun a => ‖encodeRegister v d π k' φ' a ()‖ ^ 2)
  calc
    _ = ∑ a : R → Report v, ‖encodeRegister v d π k' φ' (changeBasis (Report v) a) ()‖ ^ 2 :=
      Finset.sum_congr rfl (fun a _ => by rw [h a])
    _ = _ := hN.trans ((encodeRegister_total_weight v d π k' φ' ()).trans
      (Equiv.sum_comp (changeBasis Bool).symm (fun b => ‖φ b‖ ^ 2)))

/-- The physical trace of a normalized independent complement preserves
every selected ciphertext ket-bra entry and all reference coordinates. -/
theorem traceOutsideSelection {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (ψ : Qubits m → Ref → ℂ) (φ : (OutsideSelection select → Bool) → ℂ)
    (hφ : (∑ b, ‖φ b‖ ^ 2) = 1) (a a' : RegisterBasis v m) (r s : Ref) :
    let γ := encodeRegister v n π k
      (fun b t => ψ ((selectedRegister select Bool b).1) t * φ ((selectedRegister select Bool b).2))
    let e := (selectedRegister select (Report v)).symm
    (∑ o, γ (e (a,o)) r * star (γ (e (a',o)) s)) =
      encodeRegister v m π (k ∘ select) ψ a r * star (encodeRegister v m π (k ∘ select) ψ a' s) := by
  dsimp only
  simp only [encodeRegister_selected_product]
  let F := encodeOutsideSelection select π k φ
  let C := encodeRegister v m π (k ∘ select) ψ a r * star (encodeRegister v m π (k ∘ select) ψ a' s)
  have h (d : OutsideSelection select → Report v) : F d * star (F d) = ((‖F d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  have hu : (∑ d, F d * star (F d)) = 1 := by
    simp only [h, ← Complex.ofReal_sum]
    exact congrArg (fun x : ℝ => (x : ℂ)) ((encodeOutsideSelection_weight select π k φ).trans hφ)
  calc
    _ = ∑ d, C * (F d * star (F d)) := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [C,F,star_mul]
      ring
    _ = C := by rw [← Finset.mul_sum, hu, mul_one]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetMaskedMember


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.Distillation

open PauliBinary
open scoped Matrix Classical

private abbrev cvqcPrivate7_Block (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate7_Word (n : ℕ) := Fin n → ZMod 2

/-- Coordinates inside one selected member, keeping its layer, track,
position and endpoint labels from the transmitted ordered pair. -/
abbrev GadgetMemberSlot (m : ℕ) := Bool × Bool × Fin m
abbrev GadgetMemberEndpoint (m : ℕ) := GadgetMemberSlot m × Fin 2
abbrev GadgetMemberBasis (v m : ℕ) := GadgetMemberEndpoint m × Fin (cvqcPrivate7_Block v) → ZMod 2

def splitGadgetMembers {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w) :
    cvqcPrivate7_Word w ≃ (Bool → GadgetMemberBasis v m) where
  toFun x b | (⟨slot,side⟩,j) => x (layout (((b,slot),side),j))
  invFun x j :=
    let e := layout.symm j
    x e.1.1.1 ((e.1.1.2,e.1.2),e.2)
  left_inv x := by
    funext i
    obtain ⟨⟨⟨⟨b,slot⟩,side⟩,j⟩,rfl⟩ := layout.surjective i
    simp
  right_inv x := by
    funext b p
    rcases p with ⟨⟨slot,side⟩,j⟩
    simp

/-- The routed member swaps precisely its first endpoints between tracks. -/
def memberSwapEndpoint {m : ℕ} (routeBit : Bool) : Equiv.Perm (GadgetMemberEndpoint m) where
  toFun e := let ⟨⟨input,lower,i⟩,side⟩ := e
    if side = 0 then ((input,lower ^^ routeBit,i),side) else e
  invFun e := let ⟨⟨input,lower,i⟩,side⟩ := e
    if side = 0 then ((input,lower ^^ routeBit,i),side) else e
  left_inv e := by
    rcases e with ⟨⟨input,lower,i⟩,side⟩
    fin_cases side <;> cases lower <;> cases routeBit <;> rfl
  right_inv e := by
    rcases e with ⟨⟨input,lower,i⟩,side⟩
    fin_cases side <;> cases lower <;> cases routeBit <;> rfl

/-- The exact native endpoint coordinate map of each routed member slot. -/
def memberSlotCoordinates (v m : ℕ) (routeBit : Bool) :
    GadgetMemberSlot m × Fin (2 * cvqcPrivate7_Block v) ≃ GadgetMemberEndpoint m × Fin (cvqcPrivate7_Block v) :=
  ((Equiv.refl (GadgetMemberSlot m)).prodCongr (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate7_Block v) ≃ _).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((memberSwapEndpoint routeBit).prodCongr (Equiv.refl _)))

private theorem cvqcPrivate7_gadgetMember_read {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (order b : Bool) (s : GadgetMemberSlot m) (x : cvqcPrivate7_Word w) (j : Fin (2 * cvqcPrivate7_Block v)) :
    gadgetSlotRead layout order (b,s) x j =
      splitGadgetMembers layout x b (memberSlotCoordinates v m (b ^^ order) (s,j)) := by
  rcases s with ⟨input,lower,i⟩
  obtain ⟨⟨side,t⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate7_Block v) ≃ _).surjective j
  let e : Fin 2 × Fin (cvqcPrivate7_Block v) ≃ Fin (2 * cvqcPrivate7_Block v) := finProdFinEquiv
  change x (layout (gadgetEndpointLayout order ((b,input,lower,i),(e.symm (e (side,t))).1),
    (e.symm (e (side,t))).2)) = splitGadgetMembers layout x b
      (memberSlotCoordinates v m (b ^^ order) ((input,lower,i),e (side,t)))
  have hc : memberSlotCoordinates v m (b ^^ order) ((input,lower,i),e (side,t)) =
      (memberSwapEndpoint (b ^^ order) ((input,lower,i),side),t) := by
    simp [memberSlotCoordinates,e]
  rw [hc,e.symm_apply_apply]
  fin_cases side <;> rfl

/-- The physical column of one member in its native endpoint coordinates. -/
noncomputable def gadgetMemberPhysicalAmplitudes {v m : ℕ} (routeBit targetH : Bool) (x : GadgetMemberBasis v m) : ℂ :=
  ∏ s : GadgetMemberSlot m, if targetH && s.1 && s.2.1 then
    trapHadamardAmplitudes v (fun j => x (memberSlotCoordinates v m routeBit (s,j)))
  else trapPairAmplitudes v false (fun j => x (memberSlotCoordinates v m routeBit (s,j)))

theorem gadgetWholePairPhysical_memberFactors {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (order targetH : Bool) (x : cvqcPrivate7_Word w) :
    gadgetWholePairPhysicalAmplitudes layout order targetH x =
      ∏ b : Bool, gadgetMemberPhysicalAmplitudes (b ^^ order) targetH (splitGadgetMembers layout x b) := by
  rw [gadgetWholePairPhysicalAmplitudes, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro b _
  apply Finset.prod_congr rfl
  intro s _
  have h := funext (cvqcPrivate7_gadgetMember_read layout order b s x)
  rw [h]
  rfl

theorem gadgetMemberPhysical_weight {v m : ℕ} (routeBit targetH : Bool) :
    (∑ x : GadgetMemberBasis v m, ‖gadgetMemberPhysicalAmplitudes routeBit targetH x‖ ^ 2) = 1 := by
  let e := (Equiv.arrowCongr (memberSlotCoordinates v m routeBit).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.curry (GadgetMemberSlot m) (Fin (2 * cvqcPrivate7_Block v)) (ZMod 2))
  let f (s : GadgetMemberSlot m) (x : cvqcPrivate7_Word (2 * cvqcPrivate7_Block v)) :=
    ‖(if targetH && s.1 && s.2.1 then trapHadamardAmplitudes v else trapPairAmplitudes v false) x‖ ^ 2
  have h (x : GadgetMemberBasis v m) : ‖gadgetMemberPhysicalAmplitudes routeBit targetH x‖ ^ 2 =
      ∏ s, f s (e x s) := by
    simp only [gadgetMemberPhysicalAmplitudes, norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro s _
    dsimp only [f,e,Equiv.trans_apply]
    by_cases hs : (targetH && s.1 && s.2.1) = true
    · simp only [if_pos hs]; rfl
    · simp only [if_neg hs]; rfl
  rw [Finset.sum_congr rfl (fun x _ => h x), Equiv.sum_comp e (fun a => ∏ s, f s (a s)),
    ← Fintype.prod_sum f]
  exact (Finset.prod_congr rfl (fun s _ => gadgetSlotPhysical_normalized v _)).trans (by simp)

/-- A public selection uses the localized physical member at exactly its
intended route bit. The other member remains an independent tensor factor. -/
theorem gadgetWholePairPhysical_maskedFactors {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (control order targetH : Bool) (x : cvqcPrivate7_Word w) :
    gadgetWholePairPhysicalAmplitudes layout order targetH x =
      gadgetMemberPhysicalAmplitudes control targetH (splitGadgetMembers layout x (control ^^ order)) *
      gadgetMemberPhysicalAmplitudes (!control) targetH (splitGadgetMembers layout x (!(control ^^ order))) := by
  rw [gadgetWholePairPhysical_memberFactors, Fintype.prod_bool]
  cases control <;> cases order <;> simp [mul_comm]

/-- The original bitwise lower-input-track terminal gate, in one member. -/
def memberTerminalCnot {v m : ℕ} (control target : Fin m) (x : GadgetMemberBasis v m) :
    GadgetMemberBasis v m :=
  fun (((input,lower,i),side),j) =>
    if input && lower && decide (side = 1) && decide (i = target) then
      x (((input,lower,i),side),j) + x (((input,lower,control),side),j)
    else x (((input,lower,i),side),j)

private theorem cvqcPrivate7_memberTerminalCnot_involutive {v m : ℕ} (control target : Fin m) (h : control ≠ target) :
    Function.Involutive (memberTerminalCnot (v := v) control target) := by
  intro x
  funext q
  rcases q with ⟨⟨⟨input,lower,i⟩,side⟩,j⟩
  by_cases ht : input && lower && decide (side = 1) && decide (i = target)
  · simp only [memberTerminalCnot, ht, if_true, h, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
    rw [add_assoc, show ∀ a : ZMod 2, a + a = 0 by decide, add_zero]
  · simp only [memberTerminalCnot, ht, Bool.false_eq_true, if_false]

theorem splitGadgetMembers_terminal {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (control target : Fin m) (h : control ≠ target) (x : cvqcPrivate7_Word w) (b : Bool) :
    splitGadgetMembers layout ((gadgetTerminalLowerCNOT layout control target h).pullback x) b =
      memberTerminalCnot control target (splitGadgetMembers layout x b) := by
  funext q
  rcases q with ⟨⟨⟨input,lower,i⟩,side⟩,j⟩
  exact gadgetTerminalLowerCNOT_at layout control target h x b input lower i side j

private theorem cvqcPrivate7_memberTerminalCnot_weight {v m : ℕ} (control target : Fin m) (h : control ≠ target)
    (f : GadgetMemberBasis v m → ℂ) :
    (∑ x, ‖f (memberTerminalCnot control target x)‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 :=
  Equiv.sum_comp (cvqcPrivate7_memberTerminalCnot_involutive (v := v) control target h).toPerm (fun x => ‖f x‖ ^ 2)

/-- The usual physical X/Z pad applied in the selected member's coordinates. -/
noncomputable def wordGadgetMemberPad {v m : ℕ} (kx kz : GadgetMemberBasis v m)
    (f : GadgetMemberBasis v m → ℂ) (x : GadgetMemberBasis v m) : ℂ :=
  sign (kz ⬝ᵥ (x + kx)) * f (x + kx)

private theorem cvqcPrivate7_wordGadgetMemberPad_weight {v m : ℕ} (kx kz : GadgetMemberBasis v m)
    (f : GadgetMemberBasis v m → ℂ) :
    (∑ x, ‖wordGadgetMemberPad kx kz f x‖ ^ 2) = ∑ x, ‖f x‖ ^ 2 := by
  have hs (t : ZMod 2) : ‖sign t‖ = 1 := by
    unfold sign
    split <;> simp
  simp only [wordGadgetMemberPad, norm_mul, hs, one_mul]
  exact Equiv.sum_comp (Equiv.addRight kx) (fun x => ‖f x‖ ^ 2)

/-- The literal selected member stays normalized after the terminal
lower-track CNOT and arbitrary physical pad. -/
theorem gadgetMemberDecoratedPad_weight {v m : ℕ} (control target : Fin m) (h : control ≠ target)
    (routeBit targetH : Bool) (kx kz : GadgetMemberBasis v m) :
    (∑ x, ‖wordGadgetMemberPad kx kz
      (gadgetMemberPhysicalAmplitudes routeBit targetH ∘ memberTerminalCnot control target) x‖ ^ 2) = 1 := by
  rw [cvqcPrivate7_wordGadgetMemberPad_weight]
  exact (cvqcPrivate7_memberTerminalCnot_weight control target h
    (gadgetMemberPhysicalAmplitudes routeBit targetH)).trans (gadgetMemberPhysical_weight routeBit targetH)

private def cvqcPrivate7_memberSlotLayout (v m : ℕ) :
    Bool × (GadgetMemberEndpoint m × Fin (cvqcPrivate7_Block v)) ≃ GadgetEndpoint m × Fin (cvqcPrivate7_Block v) where
  toFun | (b,((slot,side),j)) => (((b,slot),side),j)
  invFun | (((b,slot),side),j) => (b,((slot,side),j))
  left_inv := by rintro ⟨b,⟨⟨s,i⟩,j⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨b,s⟩,i⟩,j⟩; rfl

private theorem cvqcPrivate7_splitGadgetMembers_dot {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (q x : cvqcPrivate7_Word w) : q ⬝ᵥ x = ∑ b : Bool, splitGadgetMembers layout q b ⬝ᵥ splitGadgetMembers layout x b := by
  unfold dotProduct
  rw [← Equiv.sum_comp ((cvqcPrivate7_memberSlotLayout v m).trans layout), Fintype.sum_prod_type]
  rfl

private theorem cvqcPrivate7_splitGadgetMembers_add {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (x y : cvqcPrivate7_Word w) (b : Bool) : splitGadgetMembers layout (x+y) b =
      splitGadgetMembers layout x b + splitGadgetMembers layout y b := by
  funext p
  rcases p with ⟨⟨s,side⟩,j⟩
  rfl

theorem wordPad_splitGadgetMembers {v m w : ℕ} (layout : GadgetEndpoint m × Fin (cvqcPrivate7_Block v) ≃ Fin w)
    (k : cvqcPrivate7_Word w × cvqcPrivate7_Word w) (f : cvqcPrivate7_Word w → ℂ) (g : Bool → GadgetMemberBasis v m → ℂ)
    (h : ∀ x, f x = ∏ b : Bool, g b (splitGadgetMembers layout x b)) (x : cvqcPrivate7_Word w) :
    (wordPadMatrix k *ᵥ f) x = ∏ b : Bool,
      wordGadgetMemberPad (splitGadgetMembers layout k.1 b) (splitGadgetMembers layout k.2 b)
        (g b) (splitGadgetMembers layout x b) := by
  rw [wordPadMatrix_apply,h,cvqcPrivate7_splitGadgetMembers_dot]
  simp only [wordGadgetMemberPad, Fintype.sum_bool, Fintype.prod_bool,
    cvqcPrivate7_splitGadgetMembers_add, PauliBinary.sign_add]
  ring

end QSampVerif.Distillation

namespace QSampVerif

open Distillation
open scoped Classical

/-- One physically selected member of the honestly distilled ordered pair,
under the original root pads, including the real terminal CNOT decoration. -/
noncomputable def Section11GadgetTrial.memberTarget {v : ℕ} (g : Section11GadgetTrial v) (b : Bool) :
    GadgetMemberBasis v g.arity → ℂ :=
  match g.kind with
  | .hadamard =>
    let key := (distillationTreePadEquiv (gadgetPublicPattern g.layout true) g.depth g.keys).1
    wordGadgetMemberPad (splitGadgetMembers g.layout key.1 b) (splitGadgetMembers g.layout key.2 b)
      (gadgetMemberPhysicalAmplitudes (b ^^ g.order) true)
  | .cnot control target h =>
    let bareKey := (distillationTreePadEquiv (gadgetPublicPattern g.layout false) g.depth g.keys).1
    let key := (gadgetTerminalLowerCNOT g.layout control target h).padUpdate bareKey
    wordGadgetMemberPad (splitGadgetMembers g.layout key.1 b) (splitGadgetMembers g.layout key.2 b)
      (gadgetMemberPhysicalAmplitudes (b ^^ g.order) false ∘ memberTerminalCnot control target)

theorem Section11GadgetTrial.memberTarget_weight {v : ℕ} (g : Section11GadgetTrial v) (b : Bool) :
    (∑ x, ‖g.memberTarget b x‖ ^ 2) = 1 := by
  unfold Section11GadgetTrial.memberTarget
  cases g.kind with
  | hadamard => rw [cvqcPrivate7_wordGadgetMemberPad_weight, gadgetMemberPhysical_weight]
  | cnot control target h =>
    rw [cvqcPrivate7_wordGadgetMemberPad_weight]
    simp only [Function.comp_apply]
    rw [cvqcPrivate7_memberTerminalCnot_weight control target h, gadgetMemberPhysical_weight]

theorem Section11GadgetTrial.target_memberFactors {v : ℕ} (g : Section11GadgetTrial v) (x : Fin g.width → ZMod 2) :
    g.target x = ∏ b : Bool, g.memberTarget b (splitGadgetMembers g.layout x b) := by
  unfold Section11GadgetTrial.target Section11GadgetTrial.memberTarget
  cases g.kind with
  | hadamard => exact wordPad_splitGadgetMembers _ _ _ _ (gadgetWholePairPhysical_memberFactors _ _ _) _
  | cnot control target h =>
    apply wordPad_splitGadgetMembers _ _ _ _
    intro z
    simp only [Function.comp_apply, gadgetWholePairPhysical_memberFactors, splitGadgetMembers_terminal]

private def cvqcPrivate7_joinSelectedGadgetMember {v m w : ℕ} (layout : GadgetEndpoint m × Fin (3 * 7 ^ v) ≃ Fin w)
    (b : Bool) (chosen unused : GadgetMemberBasis v m) : Fin w → ZMod 2 :=
  (splitGadgetMembers layout).symm (fun key => if key = b then chosen else unused)

private theorem Section11GadgetTrial.cvqcPrivate7_target_joinSelected {v : ℕ} (g : Section11GadgetTrial v) (b : Bool)
    (chosen unused : GadgetMemberBasis v g.arity) :
    g.target (cvqcPrivate7_joinSelectedGadgetMember g.layout b chosen unused) =
      g.memberTarget b chosen * g.memberTarget (!b) unused := by
  rw [g.target_memberFactors,cvqcPrivate7_joinSelectedGadgetMember,Equiv.apply_symm_apply,Fintype.prod_bool]
  cases b <;> simp [mul_comm]

/-- The masked selector reads the designated physical member of the actual
ordered gadget trial. Tracing the other member leaves its exact ciphertext
dyad and the original aggregate over raw distillation outcomes. -/
theorem Section11GadgetTrial.maskedMember_density {v : ℕ} (g : Section11GadgetTrial v) (control : Bool)
    (a b : GadgetMemberBasis v g.arity) :
    let selector := control ^^ g.order
    (∑ u, ∑ raw, g.branch raw (cvqcPrivate7_joinSelectedGadgetMember g.layout selector a u) *
      star (g.branch raw (cvqcPrivate7_joinSelectedGadgetMember g.layout selector b u))) =
      g.memberTarget selector a * star (g.memberTarget selector b) := by
  dsimp only
  simp only [g.output.2, g.cvqcPrivate7_target_joinSelected]
  let f := g.memberTarget (!(control ^^ g.order))
  let c := g.memberTarget (control ^^ g.order) a * star (g.memberTarget (control ^^ g.order) b)
  have hNorm (u : GadgetMemberBasis v g.arity) : f u * star (f u) = ((‖f u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  calc
    _ = ∑ u, c * (f u * star (f u)) := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [f,c,star_mul]
      ring
    _ = c := by
      rw [← Finset.mul_sum]
      simp only [hNorm, ← Complex.ofReal_sum, show (∑ u, ‖f u‖ ^ 2) = 1 from g.memberTarget_weight _,
        Complex.ofReal_one, mul_one]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetNativeResourceChart


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary Distillation
open scoped Classical

/-- The basis column used by the authenticated evaluator is precisely the
physical flat trap-code column used by distillation, with the original pad
phase and both physical permutations in the same convention. -/
theorem cipherBasis_frame_flat (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (b : Bool) (a : Report v) :
    cipherBasis v π p b a = sign (p.z ⬝ᵥ (a + p.x)) *
      framedTrapLogical v 1 b (flatTrapReport (rawZIndex π p a)) := by
  unfold cipherBasis encrypt encodeWithTraps framedTrapLogical
  let x := rawZIndex π p a
  have hData : trapBlock (flatTrapReport x) 0 = dataPart x := by
    funext j
    change x ((finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm (finProdFinEquiv (0,j))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hZero : trapBlock (flatTrapReport x) 1 = 0 ↔ zeroTraps x := by
    rw [funext_iff]
    apply forall_congr'
    intro j
    change x ((finProdFinEquiv : Positions v ≃ Fin (3 * 7 ^ v)).symm (finProdFinEquiv (1,j))) = 0 ↔ x (1,j) = 0
    rw [Equiv.symm_apply_apply]
  have hScale : plusTrapScale (Fin (7 ^ v)) = plusTrapAmplitude (7 ^ v) := by
    simp [plusTrapScale,plusTrapAmplitude]
  change sign (p.z ⬝ᵥ (a + p.x)) * (if zeroTraps x then _ else _) =
    sign (p.z ⬝ᵥ (a + p.x)) * (_ * (if trapBlock (flatTrapReport x) 1 = 0 then 1 else 0) * _)
  rw [hData,hScale]
  by_cases h : zeroTraps x
  · simp only [if_pos h,if_pos (hZero.mpr h),mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · simp only [if_neg h,if_neg (fun hz => h (hZero.mp hz)),mul_zero,zero_mul]

/-- Logical amplitudes of a normalized Bell pair. -/
noncomputable def bellPairLogical (a b : Bool) : ℂ :=
  if a = b then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The bare Bell slot in the original distillation program is the same
trap-encoded two-qubit basis vector used by the physical Bell evaluator. -/
theorem trapPairAmplitudes_eq_pairKernel (v : ℕ) (a b : Report v) :
    trapPairAmplitudes v false (pairJoin ![flatTrapReport a,flatTrapReport b]) =
      ∑ n : Bool, ∑ m : Bool, bellPairLogical n m *
        framedTrapLogical v 1 n (flatTrapReport a) * framedTrapLogical v 1 m (flatTrapReport b) := by
  simp only [trapPairAmplitudes, pairBlock_pairJoin, Matrix.cons_val_zero, Matrix.cons_val_one,
    Bool.false_eq_true, if_false, bellPairLogical, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The normalized H slot prepared by distillation is exactly the native H
resource amplitude, after translating the two original flat coordinates to
unpermuted native trap blocks and reinstating their independent pad phases. -/
theorem encryptedHadamardResource_pairChart (v : ℕ) (π : Equiv.Perm (Positions v))
    (p q : Pad (Positions v)) (a b : Report v) :
    encryptedHadamardResource v π p q a b =
      sign (p.z ⬝ᵥ (a+p.x) + q.z ⬝ᵥ (b+q.x)) * trapHadamardAmplitudes v
        (pairJoin ![flatTrapReport (rawZIndex π p a),flatTrapReport (rawZIndex π q b)]) := by
  let ψ : Bool × Bool → Unit → ℂ := fun x _ => hadamardPair x.1 x.2
  change encodedPair v π p q ψ a b () = _
  rw [encodedPair_as_kernel,trapHadamardAmplitudes_eq_encoded,Fintype.sum_prod_type]
  simp only [pairBlock_pairJoin,Matrix.cons_val_zero,Matrix.cons_val_one,Finset.mul_sum,ψ]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro m _
  rw [encodedPairKernel_eq_tensor, cipherBasis_frame_flat, cipherBasis_frame_flat, sign_add]
  ring

end QSampVerif.TrapCode

namespace QSampVerif.GardenHose

open PauliBinary TrapCode
open scoped Matrix Classical

/-- The computational amplitude for one Bell pair in its two original
endpoint coordinates. -/
noncomputable def bellEndpointValue (a b : ZMod 2) : ℂ :=
  if a = b then (Real.sqrt 2 : ℂ)⁻¹ else 0

private theorem cvqcPrivate8_bellEndpointValue_prod {ι : Type*} [Fintype ι] (a b : BinaryWord ι) :
    (∏ i, bellEndpointValue (a i) (b i)) = if a = b then plusTrapScale ι else 0 := by
  by_cases h : a = b
  · subst b
    simp [bellEndpointValue, plusTrapScale]
  · have hn : ∃ i, a i ≠ b i := by
      simpa only [funext_iff, not_forall] using h
    obtain ⟨i,hi⟩ := hn
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (show bellEndpointValue (a i) (b i) = 0 from if_neg hi)).trans
      (if_neg h).symm

/-- An undecorated layer uses exactly two bundles of independent routed
Bell endpoints, in the same orientation as the Bell measurement inputs. -/
theorem resourceLayer_identity_bellEndpoints {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : Bool) (first second : Tracks ι) :
    resourceLayer c (1 : Matrix (BinaryWord ι) (BinaryWord ι) ℂ) second first =
      (∏ i, bellEndpointValue ((route c first).1 i) (second.1 i)) *
      (∏ i, bellEndpointValue ((route c first).2 i) (second.2 i)) := by
  rw [cvqcPrivate8_bellEndpointValue_prod,cvqcPrivate8_bellEndpointValue_prod]
  unfold resourceLayer
  simp only [Matrix.one_apply]
  by_cases h₁ : (route c first).1 = second.1 <;> by_cases h₂ : (route c first).2 = second.2 <;>
    simp [eq_comm (a := second.1),eq_comm (a := second.2),h₁,h₂,pow_two]

private theorem cvqcPrivate8_bundleCNOTWord_twice (a : BinaryWord (Fin 2)) : bundleCNOTWord (bundleCNOTWord a) = a := by
  funext i
  have h (x y : ZMod 2) : x + y + y = x := by decide +revert
  fin_cases i <;> simp [bundleCNOTWord,h]

/-- The physical lower-input-track terminal CNOT decorates the first layer
by pulling back its second endpoints, exactly as `bundleCNOT` in the native
route-specific gadget. -/
theorem resourceLayer_cnot_bellEndpoints (c : Bool) (first second : Tracks (Fin 2)) :
    resourceLayer c bundleCNOT second first =
      (∏ i, bellEndpointValue ((route c first).1 i) (second.1 i)) *
      (∏ i, bellEndpointValue ((route c first).2 i) (bundleCNOTWord second.2 i)) := by
  rw [cvqcPrivate8_bellEndpointValue_prod,cvqcPrivate8_bellEndpointValue_prod]
  unfold resourceLayer bundleCNOT
  have hCnot : bundleCNOTWord (route c first).2 = second.2 ↔ (route c first).2 = bundleCNOTWord second.2 := by
    constructor
    · intro h
      rw [← h,cvqcPrivate8_bundleCNOTWord_twice]
    · intro h
      rw [h,cvqcPrivate8_bundleCNOTWord_twice]
  simp only [hCnot]
  by_cases h₁ : (route c first).1 = second.1 <;> by_cases h₂ : (route c first).2 = bundleCNOTWord second.2 <;>
    simp [eq_comm (a := second.1),h₁,h₂,pow_two]

/-- The actual native input amplitude is the live data and lower zero
product, times exactly the selected member's two routed Bell layers. -/
theorem gadgetInputs_bundleCNOT_endpointValues {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (control : Bool)
    (ψ : Tracks (Fin 2) → Ref → ℂ) (l : Fin 8 → BellLabel)
    (out : Tracks (Fin 2)) (r : Ref) :
    let i := (splitLayerLabels split l).1
    let o := (splitLayerLabels split l).2
    let first := route control (endpoints tracks i)
    let second := controls tracks o
    let next := route control (endpoints tracks o)
    gadgetInputs split tracks control bundleCNOT ψ l (out,r) =
      (ψ (controls tracks i) r *
        ((∏ j, bellEndpointValue (first.1 j) (second.1 j)) *
          (∏ j, bellEndpointValue (first.2 j) (bundleCNOTWord second.2 j)))) *
        ((∏ j, bellEndpointValue (next.1 j) (out.1 j)) *
          (∏ j, bellEndpointValue (next.2 j) (out.2 j))) := by
  simp only [gadgetInputs,layerInputs,controls,endpoints,resourceLayer_cnot_bellEndpoints,
    resourceLayer_identity_bellEndpoints]

end QSampVerif.GardenHose

namespace QSampVerif.GardenHose

open TrapCode Distillation

/-- The consumed Bell-block addresses and live second endpoints of the
second layer, before the data and lower zero blocks are split out. -/
abbrev NativeControlledEndpoint := (Fin 8 × Bool) ⊕ Fin 4

/-- The three original disjoint input groups of an arity-two controlled call. -/
abbrev OrderedControlledEndpoint := Fin 2 ⊕ (GadgetMemberEndpoint 2 ⊕ Fin 2)

private def cvqcPrivate8_countControlledEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeControlledEndpoint → OrderedControlledEndpoint
  | .inr endpoint => .inr (.inl ((false,tracks endpoint),1))
  | .inl (packet,side) => match split packet with
    | .inl i =>
      if side then .inr (.inl ((true,tracks i),0)) else
        let (lower,j) := tracks i
        if lower then .inr (.inr j) else .inl j
    | .inr i =>
      if side then .inr (.inl ((false,tracks i),0)) else .inr (.inl ((true,tracks i),1))

private def cvqcPrivate8_locateControlledEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    OrderedControlledEndpoint → NativeControlledEndpoint
  | .inl i => .inl (split.symm (.inl (tracks.symm (false,i))),false)
  | .inr (.inr i) => .inl (split.symm (.inl (tracks.symm (true,i))),false)
  | .inr (.inl ((layer,lower,i),side)) =>
    if layer then
      if side = 0 then .inl (split.symm (.inl (tracks.symm (lower,i))),true)
      else .inl (split.symm (.inr (tracks.symm (lower,i))),false)
    else
      if side = 0 then .inl (split.symm (.inr (tracks.symm (lower,i))),true)
      else .inr (tracks.symm (lower,i))

/-- The original physical Bell and leftover output coordinates are exactly
2 data blocks, the selected 16-endpoint member and 2 lower zero blocks. -/
def controlledEndpointEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeControlledEndpoint ≃ OrderedControlledEndpoint where
  toFun := cvqcPrivate8_countControlledEndpoint split tracks
  invFun := cvqcPrivate8_locateControlledEndpoint split tracks
  left_inv x := by
    rcases x with ⟨a,s⟩ | i
    · obtain ⟨b,rfl⟩ := split.symm.surjective a
      rcases b with i | i
      · obtain ⟨⟨lower,j⟩,rfl⟩ := tracks.symm.surjective i
        cases lower <;> cases s <;> simp [cvqcPrivate8_countControlledEndpoint,cvqcPrivate8_locateControlledEndpoint]
      · cases s <;> simp [cvqcPrivate8_countControlledEndpoint,cvqcPrivate8_locateControlledEndpoint]
    · simp [cvqcPrivate8_countControlledEndpoint,cvqcPrivate8_locateControlledEndpoint]
  right_inv x := by
    rcases x with i | (⟨⟨layer,lower,j⟩,side⟩ | i)
    · simp [cvqcPrivate8_locateControlledEndpoint,cvqcPrivate8_countControlledEndpoint]
    · cases layer <;> fin_cases side <;> simp [cvqcPrivate8_locateControlledEndpoint,cvqcPrivate8_countControlledEndpoint]
    · simp [cvqcPrivate8_locateControlledEndpoint,cvqcPrivate8_countControlledEndpoint]

@[simp] theorem controlledEndpointEquiv_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (j : Fin 2) :
    controlledEndpointEquiv split tracks (.inl (controlledInputSites split tracks j)) = .inl j := by
  change cvqcPrivate8_countControlledEndpoint split tracks (.inl (split.symm (.inl (tracks.symm (false,j))),false)) = _
  simp [cvqcPrivate8_countControlledEndpoint]

@[simp] theorem controlledEndpointEquiv_dummy (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (j : Fin 2) :
    controlledEndpointEquiv split tracks (.inl (split.symm (.inl (tracks.symm (true,j))),false)) = .inr (.inr j) := by
  simp [controlledEndpointEquiv,cvqcPrivate8_countControlledEndpoint]

@[simp] theorem controlledEndpointEquiv_output (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 4) :
    controlledEndpointEquiv split tracks (.inr i) = .inr (.inl ((false,tracks i),1)) := rfl

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetIndexedEncoding


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Classical

/-- Physical tensor encoding with the original endpoint labels as the finite
index type. This has the same `cipherBasis` kernels as `encodeRegister`. -/
noncomputable def indexedCipherColumn {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : I → Pad (Positions v)) (ψ : (I → Bool) → ℂ) (a : I → Report v) : ℂ :=
  ∑ b : I → Bool, (∏ i, cipherBasis v π (k i) (b i) (a i)) * ψ b

theorem indexedCipherColumn_reindex {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {v : ℕ}
    (e : I ≃ J) (π : Equiv.Perm (Positions v)) (k : J → Pad (Positions v))
    (ψ : (J → Bool) → ℂ) (a : J → Report v) :
    indexedCipherColumn π (k ∘ e) (fun b => ψ (b ∘ e.symm)) (a ∘ e) = indexedCipherColumn π k ψ a := by
  unfold indexedCipherColumn
  let E := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← Equiv.sum_comp E (fun b => (∏ j, cipherBasis v π (k j) (b j) (a j)) * ψ b)]
  apply Finset.sum_congr rfl
  intro b _
  change (∏ i, cipherBasis v π (k (e i)) (b i) (a (e i))) * ψ (b ∘ e.symm) =
    (∏ j, cipherBasis v π (k j) ((b ∘ e.symm) j) (a j)) * ψ (b ∘ e.symm)
  rw [← Equiv.prod_comp e (fun j => cipherBasis v π (k j) ((b ∘ e.symm) j) (a j))]
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem indexedCipherColumn_product {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k : I × J → Pad (Positions v))
    (ψ : I → (J → Bool) → ℂ) (a : I × J → Report v) :
    indexedCipherColumn π k (fun b => ∏ i, ψ i (fun j => b (i,j))) a =
      ∏ i, indexedCipherColumn π (fun j => k (i,j)) (ψ i) (fun j => a (i,j)) := by
  unfold indexedCipherColumn
  dsimp only
  let E := Equiv.curry I J Bool
  rw [← Equiv.sum_comp E.symm (fun b : I × J → Bool =>
    (∏ u, cipherBasis v π (k u) (b u) (a u)) * ∏ i, ψ i (fun j => b (i,j)))]
  simp only [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => (∏ j, cipherBasis v π (k (i,j)) (b j) (a (i,j))) * ψ i b)).symm

/-- The indexed two-endpoint encoding is the physical pair encoding. -/
theorem indexedCipherColumn_pair {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : Fin 2 → Pad (Positions v)) (a : Fin 2 → Report v) (P : Bool → Bool → ℂ) :
    indexedCipherColumn π k (fun b => P (b 0) (b 1)) a =
      encodedPair v π (k 0) (k 1) (fun b (_ : Unit) => P b.1 b.2) (a 0) (a 1) () := by
  rw [indexedCipherColumn,encodedPair_as_kernel, ← Equiv.sum_comp (finTwoArrowEquiv Bool)]
  apply Finset.sum_congr rfl
  intro b _
  rw [encodedPairKernel_eq_tensor,Fin.prod_univ_two]
  rfl

end QSampVerif.TrapCode

namespace QSampVerif.Distillation

open QAlgorithms TrapCode PauliBinary
open scoped Classical

private abbrev cvqcPrivate9_Block (v : ℕ) := 3 * 7 ^ v

noncomputable def slotLogical (isH : Bool) : Bool → Bool → ℂ :=
  if isH then hadamardPair else bellPairLogical

/-- The bare logical member at its actual private cross/straight routing. -/
noncomputable def bareRoutedMember (m : ℕ) (routeBit targetH : Bool) (z : GadgetMemberEndpoint m → Bool) : ℂ :=
  ∏ s : GadgetMemberSlot m, slotLogical (targetH && s.1 && s.2.1)
    (z (memberSwapEndpoint routeBit (s,0))) (z (memberSwapEndpoint routeBit (s,1)))

private theorem cvqcPrivate9_slot_pair_chart (v : ℕ) (π : Equiv.Perm (Positions v)) (p q : Pad (Positions v))
    (a b : Report v) (isH : Bool) :
    encodedPair v π p q (fun y (_ : Unit) => slotLogical isH y.1 y.2) a b () =
      sign (p.z ⬝ᵥ (a+p.x) + q.z ⬝ᵥ (b+q.x)) *
        (if isH then trapHadamardAmplitudes v else trapPairAmplitudes v false)
          (pairJoin ![flatTrapReport (rawZIndex π p a),flatTrapReport (rawZIndex π q b)]) := by
  cases isH with
  | true => exact encryptedHadamardResource_pairChart v π p q a b
  | false =>
    change encodedPair v π p q (fun y (_ : Unit) => bellPairLogical y.1 y.2) a b () =
      sign (p.z ⬝ᵥ (a+p.x) + q.z ⬝ᵥ (b+q.x)) * trapPairAmplitudes v false _
    rw [encodedPair_as_kernel,trapPairAmplitudes_eq_pairKernel,Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [encodedPairKernel_eq_tensor,cipherBasis_frame_flat,cipherBasis_frame_flat, sign_add]
    ring

/-- Put each native physical word in the original distillation layout,
whose within-block coordinates are unpermuted. -/
def nativeGadgetMemberBasis {v m : ℕ} (π : Equiv.Perm (Positions v)) (a : GadgetMemberEndpoint m → Report v) :
    GadgetMemberBasis v m :=
  fun (e,j) => flatTrapReport (a e ∘ π) j

private theorem cvqcPrivate9_gadgetMember_slotCoordinates {v m : ℕ} (c : Bool) (s : GadgetMemberSlot m)
    (i : Fin 2) (j : Fin (cvqcPrivate9_Block v)) :
    memberSlotCoordinates v m c (s,finProdFinEquiv (i,j)) = (memberSwapEndpoint c (s,i),j) := by
  simp [memberSlotCoordinates]

private theorem cvqcPrivate9_memberNativePair_at {v m : ℕ} (c : Bool) (s : GadgetMemberSlot m)
    (p : GadgetMemberEndpoint m → Pad (Positions v)) (a : GadgetMemberEndpoint m → Report v)
    (π : Equiv.Perm (Positions v)) :
    let L := memberSwapEndpoint c (s,0)
    let R := memberSwapEndpoint c (s,1)
    (fun j => (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (p e).x))
        (memberSlotCoordinates v m c (s,j))) =
      pairJoin ![flatTrapReport (rawZIndex π (p L) (a L)),flatTrapReport (rawZIndex π (p R) (a R))] := by
  dsimp only
  funext j
  obtain ⟨⟨i,l⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate9_Block v) ≃ _).surjective j
  rw [cvqcPrivate9_gadgetMember_slotCoordinates]
  have h := congrFun (pairBlock_pairJoin
    (![flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,0))) (a (memberSwapEndpoint c (s,0)))),
      flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,1))) (a (memberSwapEndpoint c (s,1))))] :
      Fin 2 → Fin (cvqcPrivate9_Block v) → ZMod 2) i) l
  change _ = pairBlock (pairJoin
    ![flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,0))) (a (memberSwapEndpoint c (s,0)))),
      flatTrapReport (rawZIndex π (p (memberSwapEndpoint c (s,1))) (a (memberSwapEndpoint c (s,1))))]) i l
  rw [h]
  fin_cases i <;> rfl

private theorem cvqcPrivate9_sign_sum_slots {I : Type*} [Fintype I] (f : I → ZMod 2) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.prod_insert hx,sign_add,ih]

/-- Before the terminal decoration, the actual selected member (including all
Pauli phases) is the same indexed trap encoding used inside the native circuit. -/
theorem indexedCipherColumn_bareRoutedMember {v m : ℕ} (routeBit targetH : Bool)
    (π : Equiv.Perm (Positions v)) (p : GadgetMemberEndpoint m → Pad (Positions v))
    (a : GadgetMemberEndpoint m → Report v) :
    indexedCipherColumn π p (bareRoutedMember m routeBit targetH) a =
      wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (p e).x))
        (nativeGadgetMemberBasis π (fun e => (p e).z)) (gadgetMemberPhysicalAmplitudes routeBit targetH)
        (nativeGadgetMemberBasis π a) := by
  let E := memberSwapEndpoint (m := m) routeBit
  let ω (e : GadgetMemberEndpoint m) := (p e).z ⬝ᵥ (a e + (p e).x)
  have h := indexedCipherColumn_reindex E π p (bareRoutedMember m routeBit targetH) a
  have hPlain (b : GadgetMemberEndpoint m → Bool) : bareRoutedMember m routeBit targetH (b ∘ E.symm) =
      ∏ s : GadgetMemberSlot m, slotLogical (targetH && s.1 && s.2.1) (b (s,0)) (b (s,1)) := by
    simp only [bareRoutedMember,Function.comp_apply,show memberSwapEndpoint routeBit = E from rfl,
      Equiv.symm_apply_apply]
  simp only [hPlain] at h
  have hProd := indexedCipherColumn_product π (p ∘ E)
    (fun s : GadgetMemberSlot m => fun b : Fin 2 → Bool => slotLogical (targetH && s.1 && s.2.1) (b 0) (b 1))
    (a ∘ E)
  rw [hProd] at h
  simp only [indexedCipherColumn_pair,Function.comp_apply] at h
  rw [← h]
  have hDot : nativeGadgetMemberBasis π (fun e => (p e).z) ⬝ᵥ
      (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (p e).x)) =
      ∑ s : GadgetMemberSlot m, (ω (E (s,0)) + ω (E (s,1))) := by
    unfold dotProduct
    rw [Fintype.sum_prod_type]
    have he (e : GadgetMemberEndpoint m) :
        (∑ j : Fin (cvqcPrivate9_Block v), nativeGadgetMemberBasis π (fun e => (p e).z) (e,j) *
          (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (p e).x)) (e,j)) = ω e :=
      Equiv.sum_comp ((finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate9_Block v)).symm.trans π)
        (fun j => (p e).z j * (a e + (p e).x) j)
    simp only [he]
    rw [← Equiv.sum_comp E ω, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
  rw [wordGadgetMemberPad,hDot,cvqcPrivate9_sign_sum_slots]
  unfold gadgetMemberPhysicalAmplitudes
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  rw [cvqcPrivate9_slot_pair_chart,cvqcPrivate9_memberNativePair_at]
  cases targetH && s.1 && s.2.1 <;> simp [E, ω]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetIndexedCNOT


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Classical Matrix

private def cvqcPrivate10_zeroTrapPad {ι : Type*} : Pad ι := ⟨0,0⟩

/-- Strip the exact product of the endpoint pads off the indexed encoding,
retaining the original authenticated computational-coordinate pulls. -/
theorem indexedCipherColumn_removePads {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (pads : I → Pad (Positions v)) (ψ : (I → Bool) → ℂ) (a : I → Report v) :
    indexedCipherColumn π pads ψ a =
      (∏ i, sign ((pads i).z ⬝ᵥ (a i + (pads i).x))) *
        indexedCipherColumn (Equiv.refl _) (fun _ => cvqcPrivate10_zeroTrapPad) ψ (fun i => rawZIndex π (pads i) (a i)) := by
  unfold indexedCipherColumn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have h (i : I) : cipherBasis v π (pads i) (b i) (a i) =
      sign ((pads i).z ⬝ᵥ (a i + (pads i).x)) *
        cipherBasis v (Equiv.refl _) cvqcPrivate10_zeroTrapPad (b i) (rawZIndex π (pads i) (a i)) := by
    rw [cipherBasis_frame_flat,cipherBasis_frame_flat]
    simp [rawZIndex,cvqcPrivate10_zeroTrapPad,zero_dotProduct]
  simp only [h,Finset.prod_mul_distrib,mul_assoc]

private def cvqcPrivate10_twoWireEmbedding {n : ℕ} (control target : Fin n) (h : control ≠ target) : Fin 2 ↪ Fin n where
  toFun := ![control,target]
  inj' i j he := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl

private theorem cvqcPrivate10_registerCNOTKeys_zero {v n : ℕ} (select : Fin 2 ↪ Fin n) :
    registerCNOTKeys (v := v) select (fun _ => cvqcPrivate10_zeroTrapPad) = fun _ => cvqcPrivate10_zeroTrapPad := by
  apply (selectedRegister select (Pad (Positions v))).injective
  unfold registerCNOTKeys
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    rw [selectedRegister_apply_used]
    fin_cases j <;> simp [cnotPadUpdate,cvqcPrivate10_zeroTrapPad]
  · rfl

/-- Aligned physical CNOT on any two indexed zero-padded ciphertexts, in a
joint register of arbitrary shape, is the exact logical CNOT pullback. -/
theorem indexedCipherColumn_zero_cnot {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ}
    (control target : I) (hNe : control ≠ target) (ψ : (I → Bool) → ℂ) (a : I → Report v) :
    indexedCipherColumn (v := v) (Equiv.refl _) (fun _ => cvqcPrivate10_zeroTrapPad) ψ
      (Function.update a target (a target + a control)) =
    indexedCipherColumn (Equiv.refl _) (fun _ => cvqcPrivate10_zeroTrapPad)
      (fun b => ψ (Function.update b target (b control ^^ b target))) a := by
  let e := Fintype.equivFin I
  let s := cvqcPrivate10_twoWireEmbedding (e control) (e target) (e.injective.ne hNe)
  let k : RegisterKeys v (Fintype.card I) := fun _ => cvqcPrivate10_zeroTrapPad
  let φ : Qubits (Fintype.card I) → Unit → ℂ := fun b _ => ψ (b ∘ e)
  let a' := a ∘ e.symm
  rw [← indexedCipherColumn_reindex e.symm, ← indexedCipherColumn_reindex e.symm]
  change encodeRegister v _ _ k φ ((Function.update a target (a target + a control)) ∘ e.symm) () =
    encodeRegister v _ _ k (fun b (_ : Unit) => ψ (Function.update (b ∘ e) target
      ((b ∘ e) control ^^ (b ∘ e) target))) a' ()
  rw [Function.update_comp_equiv]
  have hDec := physicalCNOTAt_factor s (Equiv.refl (Positions v)) k φ a' ()
  rw [cvqcPrivate10_registerCNOTKeys_zero] at hDec
  have hf : logicalCNOTAt s φ =
      fun b (_ : Unit) => ψ (Function.update (b ∘ e) target ((b ∘ e) control ^^ (b ∘ e) target)) := by
    funext b r
    unfold logicalCNOTAt φ
    rw [Function.update_comp_equiv]
    change ψ (Function.update (b ∘ e) (e.symm (e target)) (b (e control) ^^ b (e target))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [hf] at hDec
  unfold physicalCNOTAt at hDec
  have ha (i : I) : a' (e i) = a i := congrArg a (e.symm_apply_apply i)
  change encodeRegister v _ _ k φ (Function.update a' (s 1) (a' (e target) + a' (e control))) () = _ at hDec
  rw [ha target,ha control] at hDec
  change encodeRegister v _ _ k φ (Function.update a' (s 1) (a target + a control)) () = _
  exact hDec

end QSampVerif.TrapCode

namespace QSampVerif.Distillation

open QAlgorithms TrapCode PauliBinary
open scoped Classical Matrix

private abbrev cvqcPrivate10_Block (v : ℕ) := 3 * 7 ^ v

def lowerInputSecond {m : ℕ} (j : Fin m) : GadgetMemberEndpoint m := ((true,true,j),1)

/-- The logical CNOT decoration of one routed member at precisely the lower
input layer's two second-endpoint addresses. -/
noncomputable def decoratedRoutedMember {m : ℕ} (routeBit : Bool) (control target : Fin m)
    (b : GadgetMemberEndpoint m → Bool) : ℂ :=
  bareRoutedMember m routeBit false (Function.update b (lowerInputSecond target)
    (b (lowerInputSecond control) ^^ b (lowerInputSecond target)))

private theorem cvqcPrivate10_memberTerminalCnot_native {v m : ℕ} (control target : Fin m) (π : Equiv.Perm (Positions v))
    (a : GadgetMemberEndpoint m → Report v) :
    memberTerminalCnot control target (nativeGadgetMemberBasis π a) =
      nativeGadgetMemberBasis π (Function.update a (lowerInputSecond target)
        (a (lowerInputSecond target) + a (lowerInputSecond control))) := by
  funext p
  rcases p with ⟨⟨⟨input,lower,i⟩,side⟩,j⟩
  let ep : GadgetMemberEndpoint m := ((input,lower,i),side)
  have h : (input && lower && decide (side = 1) && decide (i = target)) = true ↔ ep = lowerInputSecond target := by
    simp [ep,lowerInputSecond,Bool.and_eq_true,and_assoc,and_left_comm,and_comm]
  by_cases he : ep = lowerInputSecond target
  · have hc := h.mpr he
    have hctrl : (((input,lower,control),side) : GadgetMemberEndpoint m) = lowerInputSecond control := by
      simpa [ep,lowerInputSecond] using congrArg (fun (e : GadgetMemberEndpoint m) => ((e.1.1,e.1.2.1,control),e.2)) he
    change _ = flatTrapReport ((Function.update a (lowerInputSecond target)
      (a (lowerInputSecond target) + a (lowerInputSecond control))) ep ∘ π) j
    simp only [memberTerminalCnot,if_pos hc]
    change flatTrapReport (a ep ∘ π) j + flatTrapReport (a (((input,lower,control),side)) ∘ π) j = _
    rw [he,hctrl,Function.update_self]
    rfl
  · change _ = flatTrapReport ((Function.update a (lowerInputSecond target)
      (a (lowerInputSecond target) + a (lowerInputSecond control))) ep ∘ π) j
    rw [Function.update_of_ne he]
    simp only [memberTerminalCnot,if_neg (fun hh => he (h.mp hh))]
    rfl

private theorem cvqcPrivate10_nativeGadgetMemberBasis_dot {v m : ℕ} (π : Equiv.Perm (Positions v))
    (z x : GadgetMemberEndpoint m → Report v) :
    nativeGadgetMemberBasis π z ⬝ᵥ nativeGadgetMemberBasis π x = ∑ e, z e ⬝ᵥ x e := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  exact Equiv.sum_comp ((finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate10_Block v)).symm.trans π)
    (fun i => z e i * x e i)

private theorem cvqcPrivate10_sign_sum_slots {I : Type*} [Fintype I] (f : I → ZMod 2) : sign (∑ i, f i) = ∏ i, sign (f i) := by
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.prod_insert hx,sign_add,ih]

/-- The actual ordered member following its terminal physical CNOT is
exactly the ordered, originally padded trap encoding of the corresponding
logical routed member and lower-input CNOT. -/
theorem indexedCipherColumn_decoratedRoutedMember {v m : ℕ} (routeBit : Bool)
    (control target : Fin m) (h : control ≠ target)
    (π : Equiv.Perm (Positions v)) (pads : GadgetMemberEndpoint m → Pad (Positions v))
    (a : GadgetMemberEndpoint m → Report v) :
    indexedCipherColumn π pads (decoratedRoutedMember routeBit control target) a =
      wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (pads e).x))
        (nativeGadgetMemberBasis π (fun e => (pads e).z))
        (gadgetMemberPhysicalAmplitudes routeBit false ∘ memberTerminalCnot control target)
        (nativeGadgetMemberBasis π a) := by
  let b := fun e => rawZIndex π (pads e) (a e)
  have hNe : lowerInputSecond control ≠ lowerInputSecond target := by
    intro he
    exact h (congrArg (fun (e : GadgetMemberEndpoint m) => e.1.2.2) he)
  have hCnot := indexedCipherColumn_zero_cnot (v := v) (lowerInputSecond control) (lowerInputSecond target)
    hNe (bareRoutedMember m routeBit false) b
  unfold decoratedRoutedMember
  rw [indexedCipherColumn_removePads, ← hCnot, indexedCipherColumn_bareRoutedMember]
  let idπ := Equiv.refl (Positions v)
  have hPads : nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (pads e).x) =
      nativeGadgetMemberBasis idπ b := by funext x; rcases x with ⟨e,j⟩; rfl
  have hDot : nativeGadgetMemberBasis π (fun e => (pads e).z) ⬝ᵥ
      (nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (pads e).x)) =
      ∑ e, (pads e).z ⬝ᵥ (a e + (pads e).x) := by
    have he : nativeGadgetMemberBasis π a + nativeGadgetMemberBasis π (fun e => (pads e).x) =
        nativeGadgetMemberBasis π (fun e => a e + (pads e).x) := by funext x; rcases x with ⟨e,j⟩; rfl
    rw [he,cvqcPrivate10_nativeGadgetMemberBasis_dot]
  have hZero : nativeGadgetMemberBasis idπ (fun _ : GadgetMemberEndpoint m => (0 : Report v)) = 0 := by
    funext x
    rcases x with ⟨e,j⟩
    rfl
  simp only [wordGadgetMemberPad,Function.comp_apply,cvqcPrivate10_zeroTrapPad]
  rw [hDot,cvqcPrivate10_sign_sum_slots,hPads]
  change _ * (sign ((nativeGadgetMemberBasis idπ (fun _ : GadgetMemberEndpoint m => (0 : Report v))) ⬝ᵥ _) * _) = _
  dsimp only [idπ] at hZero ⊢
  simp only [hZero,zero_dotProduct,sign_zero,one_mul,add_zero,cvqcPrivate10_memberTerminalCnot_native]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetResourceEndpoints


set_option autoImplicit false

namespace QSampVerif.GardenHose

open TrapCode Distillation
open scoped Classical

abbrev NativeCNOTResourceEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :=
  BellResourceSite (controlledInputSites split tracks) ⊕ Fin 4

/-- Embed a resource endpoint at its original physical packet location. -/
def includeResourceEndpoint (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    NativeCNOTResourceEndpoint split tracks → NativeControlledEndpoint
  | .inl q => .inl q.1
  | .inr j => .inr j

private noncomputable def cvqcPrivate11_nativeRoleSplit (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    Fin 2 ⊕ NativeCNOTResourceEndpoint split tracks ≃ NativeControlledEndpoint :=
  let sel := controlledInputSites split tracks
  let U := ((Equiv.ofInjective sel sel.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range sel)
  (Equiv.sumAssoc _ _ _).symm.trans (U.sumCongr (Equiv.refl _))

private theorem cvqcPrivate11_nativeRoleSplit_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (i : Fin 2) :
    cvqcPrivate11_nativeRoleSplit split tracks (.inl i) = .inl (controlledInputSites split tracks i) := rfl

private theorem cvqcPrivate11_nativeRoleSplit_resource (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeCNOTResourceEndpoint split tracks) :
    cvqcPrivate11_nativeRoleSplit split tracks (.inr x) = includeResourceEndpoint split tracks x := by cases x <;> rfl

private def cvqcPrivate11_removeLeftGroup {A B C : Type*} (E : A ⊕ B ≃ A ⊕ C) (h : ∀ a, E (.inl a) = .inl a) (b : B) : C :=
  match he : E (.inr b) with
  | .inr c => c
  | .inl a => False.elim (Sum.inr_ne_inl (E.injective (he.trans (h a).symm)))

private theorem cvqcPrivate11_removeLeftGroup_apply {A B C : Type*} (E : A ⊕ B ≃ A ⊕ C)
    (h : ∀ a, E (.inl a) = .inl a) (b : B) : Sum.inr (cvqcPrivate11_removeLeftGroup E h b) = E (.inr b) := by
  unfold cvqcPrivate11_removeLeftGroup
  split
  · symm; assumption
  · rename_i a he
    exact (Sum.inr_ne_inl (E.injective (he.trans (h a).symm))).elim

private noncomputable def cvqcPrivate11_removeLeftEquiv {A B C : Type*} (E : A ⊕ B ≃ A ⊕ C)
    (h : ∀ a, E (.inl a) = .inl a) : B ≃ C :=
  Equiv.ofBijective (cvqcPrivate11_removeLeftGroup E h) ⟨fun x y he => Sum.inr.inj (E.injective
    ((cvqcPrivate11_removeLeftGroup_apply E h x).symm.trans ((congrArg Sum.inr he).trans (cvqcPrivate11_removeLeftGroup_apply E h y)))), by
    intro c
    obtain ⟨p,hp⟩ := E.surjective (Sum.inr c)
    rcases p with a | b
    · rw [h] at hp
      cases hp
    · exact ⟨b,Sum.inr.inj ((cvqcPrivate11_removeLeftGroup_apply E h b).trans hp)⟩⟩

private theorem cvqcPrivate11_nativeToOrdered_data (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (a : Fin 2) : ((cvqcPrivate11_nativeRoleSplit split tracks).trans (controlledEndpointEquiv split tracks)) (.inl a) = .inl a := by
  rw [Equiv.trans_apply,cvqcPrivate11_nativeRoleSplit_data,controlledEndpointEquiv_data]

/-- All 18 native resource endpoints excluding live data are exactly the 16
selected gadget endpoints plus the two original lower-track dummy blocks. -/
noncomputable def controlledResourceEndpointEquiv (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) : NativeCNOTResourceEndpoint split tracks ≃ GadgetMemberEndpoint 2 ⊕ Fin 2 :=
  cvqcPrivate11_removeLeftEquiv ((cvqcPrivate11_nativeRoleSplit split tracks).trans (controlledEndpointEquiv split tracks)) (cvqcPrivate11_nativeToOrdered_data split tracks)

theorem controlledResourceEndpointEquiv_apply (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (x : NativeCNOTResourceEndpoint split tracks) :
    Sum.inr (controlledResourceEndpointEquiv split tracks x) =
      controlledEndpointEquiv split tracks (includeResourceEndpoint split tracks x) := by
  change Sum.inr (cvqcPrivate11_removeLeftGroup ((cvqcPrivate11_nativeRoleSplit split tracks).trans (controlledEndpointEquiv split tracks))
    (cvqcPrivate11_nativeToOrdered_data split tracks) x) = _
  rw [cvqcPrivate11_removeLeftGroup_apply,Equiv.trans_apply,cvqcPrivate11_nativeRoleSplit_resource]

/-- Read a physical gadget or dummy endpoint from the original resource
packets, in the member layout used by the distillation theorem. -/
noncomputable def controlledResourceReindex {A : Type*} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (packets : BellResourceSite (controlledInputSites split tracks) → A)
    (out : Fin 4 → A) : GadgetMemberEndpoint 2 ⊕ Fin 2 → A :=
  Sum.elim packets out ∘ (controlledResourceEndpointEquiv split tracks).symm

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetRoutedLayers


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode Distillation
open scoped Matrix Classical

/-- The four endpoint bundles of one member, retaining the two logical
upper/lower tracks used by native teleportation. -/
def memberLayerEndpoints (b : GadgetMemberEndpoint 2 → Bool) (layer : Bool) (side : Fin 2) : Tracks (Fin 2) :=
  ((bitsEquiv 2).symm (fun j => b ((layer,false,j),side)),
    (bitsEquiv 2).symm (fun j => b ((layer,true,j),side)))

private theorem cvqcPrivate12_bellPairLogical_endpoint (a b : Bool) :
    bellPairLogical a b = bellEndpointValue (if a then 1 else 0) (if b then 1 else 0) := by
  cases a <;> cases b <;> simp [bellPairLogical,bellEndpointValue,Complex.ofReal_inv]

private theorem cvqcPrivate12_bitsEquiv_symm_at {n : ℕ} (b : Qubits n) (i : Fin n) :
    (bitsEquiv n).symm b i = if b i then 1 else 0 := rfl

/-- A bare logical ordered member is exactly its two routed native layers. -/
theorem bareRoutedMember_layers (c : Bool) (b : GadgetMemberEndpoint 2 → Bool) :
    bareRoutedMember 2 c false b =
      resourceLayer c 1 (memberLayerEndpoints b true 1) (memberLayerEndpoints b true 0) *
        resourceLayer c 1 (memberLayerEndpoints b false 1) (memberLayerEndpoints b false 0) := by
  rw [resourceLayer_identity_bellEndpoints,resourceLayer_identity_bellEndpoints]
  cases c <;>
    simp only [bareRoutedMember,Fintype.prod_prod_type,Fintype.prod_bool,slotLogical,
      Bool.false_and,Bool.false_eq_true,if_false,memberSwapEndpoint,Equiv.coe_fn_mk,
      show ¬(1 : Fin 2) = 0 by decide,Bool.xor_false,Bool.xor_true,Bool.not_true,Bool.not_false,
      route,if_true,Prod.swap,memberLayerEndpoints,cvqcPrivate12_bitsEquiv_symm_at,cvqcPrivate12_bellPairLogical_endpoint] <;> ring

private theorem cvqcPrivate12_memberLayerEndpoints_cnot_other (b : GadgetMemberEndpoint 2 → Bool) (layer : Bool) (side : Fin 2)
    (h : (layer,side) ≠ (true,(1 : Fin 2))) :
    memberLayerEndpoints (Function.update b (lowerInputSecond 1)
      (b (lowerInputSecond 0) ^^ b (lowerInputSecond 1))) layer side = memberLayerEndpoints b layer side := by
  have hOff (lower : Bool) (k : Fin 2) : (((layer,lower,k),side) : GadgetMemberEndpoint 2) ≠ lowerInputSecond 1 :=
    fun e => h (congrArg (fun (p : GadgetMemberEndpoint 2) => (p.1.1,p.2)) e)
  unfold memberLayerEndpoints
  simp only [Function.update_of_ne (hOff false _), Function.update_of_ne (hOff true _)]

private theorem cvqcPrivate12_memberLayerEndpoints_cnot_input (b : GadgetMemberEndpoint 2 → Bool) :
    let p := memberLayerEndpoints b true 1
    memberLayerEndpoints (Function.update b (lowerInputSecond 1)
      (b (lowerInputSecond 0) ^^ b (lowerInputSecond 1))) true 1 = (p.1,bundleCNOTWord p.2) := by
  dsimp only [memberLayerEndpoints]
  apply Prod.ext
  · apply congrArg (bitsEquiv 2).symm
    funext j
    apply Function.update_of_ne
    intro h
    exact Bool.false_ne_true (congrArg (fun (p : GadgetMemberEndpoint 2) => p.1.2.1) h)
  · funext j
    fin_cases j
    · rfl
    · change (if b (lowerInputSecond 0) ^^ b (lowerInputSecond 1) then (1 : ZMod 2) else 0) =
        (if b (lowerInputSecond 1) then (1 : ZMod 2) else 0) + (if b (lowerInputSecond 0) then 1 else 0)
      cases b (lowerInputSecond 0) <;> cases b (lowerInputSecond 1) <;> rfl

/-- The member selected by the original masked control has exactly a routed
CNOT input layer followed by an undecorated routed output layer. -/
theorem decoratedRoutedMember_layers (c : Bool) (b : GadgetMemberEndpoint 2 → Bool) :
    decoratedRoutedMember c 0 1 b =
      resourceLayer c bundleCNOT (memberLayerEndpoints b true 1) (memberLayerEndpoints b true 0) *
        resourceLayer c 1 (memberLayerEndpoints b false 1) (memberLayerEndpoints b false 0) := by
  unfold decoratedRoutedMember
  rw [bareRoutedMember_layers,cvqcPrivate12_memberLayerEndpoints_cnot_input,
    cvqcPrivate12_memberLayerEndpoints_cnot_other b true 0 (by decide),
    cvqcPrivate12_memberLayerEndpoints_cnot_other b false 1 (by decide),
    cvqcPrivate12_memberLayerEndpoints_cnot_other b false 0 (by decide)]
  rw [resourceLayer_identity_bellEndpoints,resourceLayer_cnot_bellEndpoints]

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetResourceAssembly


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TrapCode

open scoped Classical

/-- Tensor encoding distributes over physically disjoint input groups. -/
theorem indexedCipherColumn_sum {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {v : ℕ} (π : Equiv.Perm (Positions v)) (k : I ⊕ J → Pad (Positions v)) (a : I ⊕ J → Report v)
    (f : (I → Bool) → ℂ) (g : (J → Bool) → ℂ) :
    indexedCipherColumn π k (fun b => f (b ∘ Sum.inl) * g (b ∘ Sum.inr)) a =
      indexedCipherColumn π (k ∘ Sum.inl) f (a ∘ Sum.inl) *
        indexedCipherColumn π (k ∘ Sum.inr) g (a ∘ Sum.inr) := by
  unfold indexedCipherColumn
  dsimp only
  let e := Equiv.sumArrowEquivProdArrow I J Bool
  rw [← Equiv.sum_comp e.symm (fun b : I ⊕ J → Bool =>
    (∏ s, cipherBasis v π (k s) (b s) (a s)) * (f (b ∘ Sum.inl) * g (b ∘ Sum.inr))),
    Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Fintype.prod_sum_type]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hL : e.symm (b,s) ∘ Sum.inl = b := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inl b s)
  have hR : e.symm (b,s) ∘ Sum.inr = s := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inr b s)
  simp only [hL,hR,Equiv.sumArrowEquivProdArrow_symm_apply_inl,Equiv.sumArrowEquivProdArrow_symm_apply_inr,e,Function.comp_apply]
  ac_rfl

end QSampVerif.TrapCode

namespace QSampVerif.GardenHose

open QAlgorithms PauliBinary TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate13_Sites (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) :=
  BellResourceSite (controlledInputSites s t)

private noncomputable def cvqcPrivate13_augmentedLabels (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2) (b : cvqcPrivate13_Sites s t → Bool) :
    Fin 8 → BellLabel := (bellPacketSplit (controlledInputSites s t)).symm ((fun _ => false),b)

/-- The clear logical resource on the original combined CNOT endpoint index. -/
noncomputable def cnotResourcePlain (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (c : Bool) (w : NativeCNOTResourceEndpoint s t → Bool) : ℂ :=
  gadgetInputs s t c bundleCNOT (tensorTracks (fun _ (_ : Unit) => 1) (fun y _ => cnotLowerTrack y))
    (cvqcPrivate13_augmentedLabels s t (w ∘ Sum.inl)) ((trackBitsEquiv t).symm (w ∘ Sum.inr),())

private theorem cvqcPrivate13_augmentedLabels_site (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (b : cvqcPrivate13_Sites s t → Bool) (q : cvqcPrivate13_Sites s t) : bellPacketBits 8 (cvqcPrivate13_augmentedLabels s t b) q.1 = b q := by
  let e := bellPacketSplit (controlledInputSites s t)
  exact congrArg (fun (p : Qubits 2 × (cvqcPrivate13_Sites s t → Bool)) => p.2 q) (e.apply_symm_apply ((fun _ => false),b))

/-- Reindex the literal selected CNOT resource as one authenticated column. -/
theorem controlledResourceCipher_indexed {v : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (a : cvqcPrivate13_Sites split tracks → Report v) (tail : Fin 4 → Report v) :
    controlledResourceCipher split tracks π p q output c a tail =
      indexedCipherColumn π (Sum.elim (packetData p q ∘ Subtype.val) output)
        (cnotResourcePlain split tracks c) (Sum.elim a tail) := by
  let E := Equiv.sumArrowEquivProdArrow (cvqcPrivate13_Sites split tracks) (Fin 4) Bool
  unfold controlledResourceCipher indexedCipherColumn selectedCNOTResource controlledBellInput encodeTracks
  rw [← Equiv.sum_comp E.symm (fun w : NativeCNOTResourceEndpoint split tracks → Bool =>
    (∏ i, cipherBasis v π ((Sum.elim (packetData p q ∘ Subtype.val) output) i) (w i) ((Sum.elim a tail) i)) *
      cnotResourcePlain split tracks c w), Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Equiv.sum_comp (trackBitsEquiv tracks).symm]
  apply Finset.sum_congr rfl
  intro z _
  have hL : E.symm (u,z) ∘ Sum.inl = u := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inl u z)
  have hR : E.symm (u,z) ∘ Sum.inr = z := funext (Equiv.sumArrowEquivProdArrow_symm_apply_inr u z)
  simp only [Fintype.prod_sum_type,cnotResourcePlain,hL,hR,E,Equiv.sumArrowEquivProdArrow_symm_apply_inl,
    Equiv.sumArrowEquivProdArrow_symm_apply_inr,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
    outputKernel,cipherBasis,cvqcPrivate13_augmentedLabels,Equiv.apply_symm_apply]
  ac_rfl

private def cvqcPrivate13_allLogicalEndpoints (l : Fin 8 → BellLabel) (out : Fin 4 → Bool) :
    NativeControlledEndpoint → Bool := Sum.elim (bellPacketBits 8 l) out

private theorem cvqcPrivate13_chart_site (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (w : NativeCNOTResourceEndpoint s t → Bool) (q : GadgetMemberEndpoint 2 ⊕ Fin 2) :
    (w ∘ (controlledResourceEndpointEquiv s t).symm) q =
      cvqcPrivate13_allLogicalEndpoints (cvqcPrivate13_augmentedLabels s t (w ∘ Sum.inl)) (w ∘ Sum.inr)
        ((controlledEndpointEquiv s t).symm (.inr q)) := by
  let e := controlledResourceEndpointEquiv s t
  have h := controlledResourceEndpointEquiv_apply s t (e.symm q)
  rw [e.apply_symm_apply] at h
  rw [show (controlledEndpointEquiv s t).symm (.inr q) = includeResourceEndpoint s t (e.symm q) from
    (congrArg (controlledEndpointEquiv s t).symm h).trans (Equiv.symm_apply_apply _ _)]
  change w (e.symm q) = _
  generalize hq : e.symm q = b
  rcases b with site | j
  · exact (cvqcPrivate13_augmentedLabels_site s t (w ∘ Sum.inl) site).symm
  · rfl

private theorem cvqcPrivate13_trackBits_symm (t : Fin 4 ≃ Bool × Fin 2) (b : Fin 4 → Bool) :
    (trackBitsEquiv t).symm b =
      ((bitsEquiv 2).symm (fun i => b (t.symm (false,i))), (bitsEquiv 2).symm (fun i => b (t.symm (true,i)))) := rfl

private theorem cvqcPrivate13_cnotResourcePlain_components (s : Fin 8 ≃ Fin 4 ⊕ Fin 4) (t : Fin 4 ≃ Bool × Fin 2)
    (c : Bool) (w : NativeCNOTResourceEndpoint s t → Bool) :
    let y := w ∘ (controlledResourceEndpointEquiv s t).symm
    cnotResourcePlain s t c w = decoratedRoutedMember c 0 1 (y ∘ Sum.inl) *
      cnotLowerTrack ((bitsEquiv 2).symm (y ∘ Sum.inr)) := by
  dsimp only
  let E := controlledResourceEndpointEquiv s t
  let y := w ∘ E.symm
  let m := y ∘ Sum.inl
  let l := cvqcPrivate13_augmentedLabels s t (w ∘ Sum.inl)
  let out : Fin 4 → Bool := w ∘ Sum.inr
  let i := (splitLayerLabels s l).1
  let o := (splitLayerLabels s l).2
  have hChart (q : GadgetMemberEndpoint 2 ⊕ Fin 2) : y q =
      cvqcPrivate13_allLogicalEndpoints l out ((controlledEndpointEquiv s t).symm (.inr q)) := cvqcPrivate13_chart_site s t w q
  have hI0 : memberLayerEndpoints m true 0 = endpoints t i := by
    unfold memberLayerEndpoints endpoints
    rw [cvqcPrivate13_trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hI1 : memberLayerEndpoints m true 1 = controls t o := by
    unfold memberLayerEndpoints controls
    rw [cvqcPrivate13_trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hO0 : memberLayerEndpoints m false 0 = endpoints t o := by
    unfold memberLayerEndpoints endpoints
    rw [cvqcPrivate13_trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hO1 : memberLayerEndpoints m false 1 = (trackBitsEquiv t).symm out := by
    unfold memberLayerEndpoints
    rw [cvqcPrivate13_trackBits_symm]
    apply Prod.ext <;> apply congrArg (bitsEquiv 2).symm <;> funext j <;>
      change y (.inl _) = _ <;> rw [hChart] <;> rfl
  have hDummy : (bitsEquiv 2).symm (y ∘ Sum.inr) = (controls t i).2 := by
    unfold controls
    rw [cvqcPrivate13_trackBits_symm]
    apply congrArg (bitsEquiv 2).symm
    funext j
    change y (.inr j) = _
    rw [hChart]
    rfl
  change cnotResourcePlain s t c w = decoratedRoutedMember c 0 1 m * cnotLowerTrack ((bitsEquiv 2).symm (y ∘ Sum.inr))
  rw [decoratedRoutedMember_layers,hI0,hI1,hO0,hO1,hDummy]
  unfold cnotResourcePlain gadgetInputs layerInputs tensorTracks
  simp only [one_mul]
  change (cnotLowerTrack (controls t i).2 * resourceLayer c bundleCNOT (controls t o) (endpoints t i)) *
    resourceLayer c 1 ((trackBitsEquiv t).symm out) (endpoints t o) = _
  ring

/-- The literal CNOT packet kernel is the actual decorated selected member
with the two independently authenticated lower-track zero blocks adjoined. -/
theorem controlledResourceCipher_selected_member {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (a : cvqcPrivate13_Sites split tracks → Report v) (out : Fin 4 → Report v) :
    let pads := controlledResourceReindex split tracks (packetData p q ∘ Subtype.val) output
    let word := controlledResourceReindex split tracks a out
    let member := word ∘ Sum.inl
    let mPads := pads ∘ Sum.inl
    controlledResourceCipher split tracks π p q output c a out =
      wordGadgetMemberPad (nativeGadgetMemberBasis π (fun j => (mPads j).x))
        (nativeGadgetMemberBasis π (fun j => (mPads j).z))
        (gadgetMemberPhysicalAmplitudes c false ∘ memberTerminalCnot 0 1)
        (nativeGadgetMemberBasis π member) *
      indexedCipherColumn π (pads ∘ Sum.inr) (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) (word ∘ Sum.inr) := by
  dsimp only
  rw [controlledResourceCipher_indexed]
  let E := (controlledResourceEndpointEquiv split tracks).symm
  rw [← indexedCipherColumn_reindex E]
  have h (b : GadgetMemberEndpoint 2 ⊕ Fin 2 → Bool) :
      cnotResourcePlain split tracks c (b ∘ E.symm) =
        decoratedRoutedMember c 0 1 (b ∘ Sum.inl) * cnotLowerTrack ((bitsEquiv 2).symm (b ∘ Sum.inr)) := by
    rw [cvqcPrivate13_cnotResourcePlain_components]
    have hComp : (b ∘ E.symm) ∘ E = b := by funext j; simp only [Function.comp_apply,Equiv.symm_apply_apply]
    change decoratedRoutedMember c 0 1 (((b ∘ E.symm) ∘ E) ∘ Sum.inl) *
      cnotLowerTrack ((bitsEquiv 2).symm (((b ∘ E.symm) ∘ E) ∘ Sum.inr)) = _
    rw [hComp]
  rw [show (fun b => cnotResourcePlain split tracks c (b ∘ E.symm)) = _ from funext h,
    indexedCipherColumn_sum π (Sum.elim (packetData p q ∘ Subtype.val) output ∘ E) (Sum.elim a out ∘ E)
      (decoratedRoutedMember c 0 1) (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)),
    indexedCipherColumn_decoratedRoutedMember c 0 1 (by decide)]
  rfl

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetDistilledSupply


set_option autoImplicit false
set_option maxHeartbeats 800000

namespace QSampVerif.GardenHose

open QAlgorithms TrapCode Distillation PauliBinary
open scoped Classical

private abbrev cvqcPrivate14_Block (v : ℕ) := 3 * 7 ^ v

/-- The private common trap permutation relates the original within-endpoint
source coordinates to the evaluator's physical report basis. -/
def nativeGadgetBasisEquiv {v m : ℕ} (π : Equiv.Perm (Positions v)) :
    (GadgetMemberEndpoint m → Report v) ≃ GadgetMemberBasis v m where
  toFun := nativeGadgetMemberBasis π
  invFun member ep j := member (ep, finProdFinEquiv (π.symm j))
  left_inv a := by
    funext ep j
    change a ep (π ((finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate14_Block v)).symm (finProdFinEquiv (π.symm j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv b := by
    funext i
    rcases i with ⟨ep,j⟩
    change b (ep,finProdFinEquiv (π.symm (π ((finProdFinEquiv : Positions v ≃ Fin (cvqcPrivate14_Block v)).symm j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]

private def cvqcPrivate14_cnotTrial {v w : ℕ} (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w)
    (order : Bool) (depth : ℕ) (leaves : LeafPads w depth) : Section11GadgetTrial v :=
  ⟨2,w,depth,layout,order,.cnot 0 1 (by decide),leaves⟩

private def cvqcPrivate14_cnotTrialRootPad {v w : ℕ} (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w)
    (depth : ℕ) (leaves : LeafPads w depth) : (Fin w → ZMod 2) × (Fin w → ZMod 2) :=
  (gadgetTerminalLowerCNOT layout 0 1 (by decide)).padUpdate
    (distillationTreePadEquiv (gadgetPublicPattern layout false) depth leaves).1

/-- Original root pads of the selected physical member in native packet
coordinates. Both masks are transported by the same endpoint chart. -/
def distilledCnotMemberPads {v w : ℕ} (π : Equiv.Perm (Positions v))
    (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w) (selected : Bool)
    (depth : ℕ) (leaves : LeafPads w depth) : GadgetMemberEndpoint 2 → Pad (Positions v) :=
  let key := cvqcPrivate14_cnotTrialRootPad layout depth leaves
  let e := nativeGadgetBasisEquiv π
  fun j => ⟨e.symm (splitGadgetMembers layout key.1 selected) j,e.symm (splitGadgetMembers layout key.2 selected) j⟩

/-- The native wire-key table after loading the two original data blocks,
selected sixteen-endpoint gadget and two independent zero blocks. -/
def distilledCnotPacketPads {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w) (control order : Bool)
    (depth : ℕ) (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v)) :
    NativeControlledEndpoint → Pad (Positions v) :=
  let member := distilledCnotMemberPads π layout (control ^^ order) depth leaves
  Sum.elim live (Sum.elim member dummy) ∘ controlledEndpointEquiv split tracks

theorem distilledCnotPacketPads_data {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w) (control order : Bool) (depth : ℕ)
    (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v)) :
    let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
    packetData (fun i => k (.inl (i,false))) (fun i => k (.inl (i,true))) ∘ controlledInputSites split tracks = live := by
  dsimp only
  funext i
  let m := distilledCnotMemberPads π layout (control ^^ order) depth leaves
  change Sum.elim live (Sum.elim m dummy) ((controlledEndpointEquiv split tracks) (.inl (controlledInputSites split tracks i))) = _
  rw [controlledEndpointEquiv_data]
  rfl

private theorem cvqcPrivate14_distilledResourcePads {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w) (control order : Bool) (depth : ℕ)
    (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v)) :
    let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
    controlledResourceReindex split tracks (packetData (fun i => k (.inl (i,false)))
      (fun i => k (.inl (i,true))) ∘ Subtype.val) (fun i => k (.inr i)) =
        Sum.elim (distilledCnotMemberPads π layout (control ^^ order) depth leaves) dummy := by
  dsimp only
  let e := controlledResourceEndpointEquiv split tracks
  let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
  let m := distilledCnotMemberPads π layout (control ^^ order) depth leaves
  funext x
  let onPacket := packetData (fun i => k (.inl (i,false))) (fun i => k (.inl (i,true)))
  change (Sum.elim (onPacket ∘ Subtype.val) (fun i => k (.inr i))) (e.symm x) = _
  have h := controlledResourceEndpointEquiv_apply split tracks (e.symm x)
  rw [e.apply_symm_apply] at h
  have hTuple (i : NativeCNOTResourceEndpoint split tracks) :
      (Sum.elim (onPacket ∘ Subtype.val) (fun j => k (.inr j))) i = k (includeResourceEndpoint split tracks i) := by
    rcases i with p | j
    · rcases p with ⟨⟨j,side⟩,h⟩
      cases side <;> rfl
    · rfl
  rw [hTuple]
  change Sum.elim live (Sum.elim m dummy) ((controlledEndpointEquiv split tracks) (includeResourceEndpoint split tracks (e.symm x))) = _
  rw [← h]
  rfl

/-- The actual native packet amplitude consumes the masked selected output
of the honest ordered distillation trial, with precisely its surviving pad
keys, and tensors the original independently prepared two lower zeros. -/
theorem controlledResourceCipher_from_distilled_member {v w : ℕ} (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (layout : GadgetEndpoint 2 × Fin (cvqcPrivate14_Block v) ≃ Fin w) (control order : Bool) (depth : ℕ)
    (leaves : LeafPads w depth) (live dummy : Fin 2 → Pad (Positions v))
    (a : BellResourceSite (controlledInputSites split tracks) → Report v) (out : Fin 4 → Report v) :
    let k := distilledCnotPacketPads π split tracks layout control order depth leaves live dummy
    let all := controlledResourceReindex split tracks a out
    controlledResourceCipher split tracks π (fun i => k (.inl (i,false))) (fun i => k (.inl (i,true)))
      (fun i => k (.inr i)) control a out =
      (cvqcPrivate14_cnotTrial layout order depth leaves).memberTarget (control ^^ order) (nativeGadgetMemberBasis π (all ∘ Sum.inl)) *
        indexedCipherColumn π dummy (fun b => cnotLowerTrack ((bitsEquiv 2).symm b)) (all ∘ Sum.inr) := by
  dsimp only
  rw [controlledResourceCipher_selected_member]
  simp only [cvqcPrivate14_distilledResourcePads,Function.comp_apply,Sum.elim_inl]
  let root := cvqcPrivate14_cnotTrialRootPad layout depth leaves
  let j := control ^^ order
  let e := nativeGadgetBasisEquiv (m := 2) π
  have hX : nativeGadgetMemberBasis π (fun i => (distilledCnotMemberPads π layout j depth leaves i).x) =
      splitGadgetMembers layout root.1 j := by
    change e (e.symm (splitGadgetMembers layout root.1 j)) = _
    exact e.apply_symm_apply _
  have hZ : nativeGadgetMemberBasis π (fun i => (distilledCnotMemberPads π layout j depth leaves i).z) =
      splitGadgetMembers layout root.2 j := by
    change e (e.symm (splitGadgetMembers layout root.2 j)) = _
    exact e.apply_symm_apply _
  rw [hX,hZ]
  unfold cvqcPrivate14_cnotTrial Section11GadgetTrial.memberTarget
  change _ * _ = wordGadgetMemberPad (splitGadgetMembers layout root.1 j) (splitGadgetMembers layout root.2 j)
    (gadgetMemberPhysicalAmplitudes (j ^^ order) false ∘ memberTerminalCnot 0 1) _ * _
  rw [show (j ^^ order) = control from maskedRoute control order]
  rfl

end QSampVerif.GardenHose

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestBasicHadamardSupply


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.TrapCode

open QAlgorithms Distillation PauliBinary
open scoped Matrix

private abbrev cvqcPrivate15_FlatTrapWidth (v : ℕ) := 3 * 7 ^ v
private abbrev cvqcPrivate15_Word (w : ℕ) := Fin w → ZMod 2

/-- Express an ordinary pair of native physical words in the basic source's
unpermuted two-block coordinate convention. -/
def basicPairChart {v : ℕ} (π : Equiv.Perm (Positions v)) (a b : Report v) : cvqcPrivate15_Word (2 * cvqcPrivate15_FlatTrapWidth v) :=
  pairJoin ![flatTrapReport (a ∘ π), flatTrapReport (b ∘ π)]

/-- The native evaluation resource keys are the two original surviving
endpoint pads from the basic H tree, transported through its private chart. -/
noncomputable def basicHadamardRootPads (v h : ℕ) (k : LeafPads (2 * cvqcPrivate15_FlatTrapWidth v) h)
    (π : Equiv.Perm (Positions v)) (j : Fin 2) : Pad (Positions v) :=
  let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
  let e : Positions v ≃ Fin (cvqcPrivate15_FlatTrapWidth v) := finProdFinEquiv
  ⟨pairBlock key.1 j ∘ e ∘ π.symm, pairBlock key.2 j ∘ e ∘ π.symm⟩

private theorem cvqcPrivate15_basicPairChart_coordinate {v : ℕ} (π : Equiv.Perm (Positions v))
    (a b : Report v) (s : Fin 2) (j : Fin (cvqcPrivate15_FlatTrapWidth v)) :
    basicPairChart π a b (finProdFinEquiv (s,j)) =
      (![flatTrapReport (a ∘ π),flatTrapReport (b ∘ π)] : Fin 2 → cvqcPrivate15_Word (cvqcPrivate15_FlatTrapWidth v)) s j :=
  congrFun (pairBlock_pairJoin _ s) j

private theorem cvqcPrivate15_basicPairChart_add {v : ℕ} (π : Equiv.Perm (Positions v)) (a b c d : Report v) :
    basicPairChart π a b + basicPairChart π c d = basicPairChart π (a+c) (b+d) := by
  funext l
  obtain ⟨⟨s,j⟩,rfl⟩ := (finProdFinEquiv : Fin 2 × Fin (cvqcPrivate15_FlatTrapWidth v) ≃ _).surjective l
  rw [Pi.add_apply,cvqcPrivate15_basicPairChart_coordinate,cvqcPrivate15_basicPairChart_coordinate,cvqcPrivate15_basicPairChart_coordinate]
  fin_cases s <;> rfl

private theorem cvqcPrivate15_basicPairChart_dot {v : ℕ} (π : Equiv.Perm (Positions v)) (a b c d : Report v) :
    basicPairChart π a b ⬝ᵥ basicPairChart π c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  unfold dotProduct
  let e : Fin 2 × Fin (cvqcPrivate15_FlatTrapWidth v) ≃ Fin (2 * cvqcPrivate15_FlatTrapWidth v) := finProdFinEquiv
  let f : Fin (cvqcPrivate15_FlatTrapWidth v) ≃ Positions v := finProdFinEquiv.symm.trans π
  rw [← Equiv.sum_comp e (fun j => basicPairChart π a b j * basicPairChart π c d j),Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [e,cvqcPrivate15_basicPairChart_coordinate,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrArg₂ (· + ·) (Equiv.sum_comp f (fun i => a i * c i)) (Equiv.sum_comp f (fun i => b i * d i))

private theorem cvqcPrivate15_basicPairChart_restore {v : ℕ} (π : Equiv.Perm (Positions v)) (w : cvqcPrivate15_Word (2 * cvqcPrivate15_FlatTrapWidth v)) :
    let e : Positions v ≃ Fin (cvqcPrivate15_FlatTrapWidth v) := finProdFinEquiv
    basicPairChart π (pairBlock w 0 ∘ e ∘ π.symm) (pairBlock w 1 ∘ e ∘ π.symm) = w := by
  dsimp only
  funext l
  let e : Positions v ≃ Fin (cvqcPrivate15_FlatTrapWidth v) := finProdFinEquiv
  let f : Fin 2 × Fin (cvqcPrivate15_FlatTrapWidth v) ≃ Fin (2 * cvqcPrivate15_FlatTrapWidth v) := finProdFinEquiv
  obtain ⟨⟨s,j⟩,rfl⟩ := f.surjective l
  rw [cvqcPrivate15_basicPairChart_coordinate]
  have h (i : Fin 2) : flatTrapReport ((pairBlock w i ∘ e ∘ π.symm) ∘ π) j = pairBlock w i j := by
    change pairBlock w i (e (π.symm (π (e.symm j)))) = _
    rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  fin_cases s <;> exact h _

/-- The actual accepted native-address root of the ordinary H tree has
exactly the resource amplitude consumed by the evaluator. -/
theorem honestBasicHadamardTree_native_resource (v h : ℕ) (k : LeafPads (2 * cvqcPrivate15_FlatTrapWidth v) h)
    (π : Equiv.Perm (Positions v)) (a b : Report v) :
    let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
    let p := basicHadamardRootPads v h k π
    (wordPadMatrix key *ᵥ trapHadamardAmplitudes v) (basicPairChart π a b) =
      encryptedHadamardResource v π (p 0) (p 1) a b := by
  dsimp only
  let key := (distillationTreePadEquiv (basicHadamardPattern v) h k).1
  let p := basicHadamardRootPads v h k π
  have hX : basicPairChart π (p 0).x (p 1).x = key.1 := cvqcPrivate15_basicPairChart_restore π key.1
  have hZ : basicPairChart π (p 0).z (p 1).z = key.2 := cvqcPrivate15_basicPairChart_restore π key.2
  change (wordPadMatrix key *ᵥ trapHadamardAmplitudes v) (basicPairChart π a b) = _
  rw [wordPadMatrix_apply,← hX,← hZ,cvqcPrivate15_basicPairChart_add,cvqcPrivate15_basicPairChart_dot,encryptedHadamardResource_pairChart]
  rfl

/-- Summing the original raw preparation reports leaves the exact native H
resource density with no probabilistic loss. -/
theorem honestBasicHadamardTree_native_density (v h : ℕ) (k : LeafPads (2 * cvqcPrivate15_FlatTrapWidth v) h)
    (π : Equiv.Perm (Positions v)) (a b a' b' : Report v) :
    let out := honestBasicHadamardTree v h k
    let p := basicHadamardRootPads v h k π
    (∑ r, out r (basicPairChart π a b) * star (out r (basicPairChart π a' b'))) =
      encryptedHadamardResource v π (p 0) (p 1) a b * star (encryptedHadamardResource v π (p 0) (p 1) a' b') := by
  have hOut := (honestBasicHadamardTree_output v h k).2 (basicPairChart π a b) (basicPairChart π a' b')
  rw [honestBasicHadamardTree_native_resource, honestBasicHadamardTree_native_resource] at hOut
  exact hOut

end QSampVerif.TrapCode

end


