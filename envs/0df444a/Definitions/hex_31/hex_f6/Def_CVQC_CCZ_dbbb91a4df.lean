-- Prove2me | Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
-- name    : CVQC_CCZ_dbbb91a4df
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:21:30.226859+00:00
-- url     : https://prove2.me/theorems/31f63af2-622e-5488-b58b-ae4a38dcd41b
-- title:
--   CCZ Use Active Keys
-- statement:
--   - **CCZ Use Active Keys.** The physical register drops measured suffix blocks. The verifier keeps these and the consumed resource pads in virtual slots for later auditing.
--   - **CCZ Use Honest Stages.** One physical step with exact current-prefix encoding and verifier update. The state dimension decreases only on literal trailing-block readout.
--   - **CCZ Use Honest Program.** The typed native chronological schedule. The checked primitive keeps track of its input/output dimensions, while the raw indices remain indexed by the exact original instruction list.
--   - **CCZ Use Logical Program.** The literal schedule that drops each measured wire immediately has the same logical branch as the parked-wire formulation of the injection proof.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZUseActiveKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseActiveKeys.lean), [Lem_QSampVerif_CCZUseHonestStages](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestStages.lean), [Lem_QSampVerif_CCZUseHonestProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseHonestProgram.lean), [Lem_QSampVerif_CCZUseLogicalProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseLogicalProgram.lean), [Lem_QSampVerif_CCZPhysicalOuterBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalOuterBudget.lean), [Lem_QSampVerif_TriorthogonalHonestCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestCNOT.lean), [Lem_QSampVerif_TriorthogonalHonestOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestOutput.lean), [Lem_QSampVerif_CCZRegisterPadTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZRegisterPadTransport.lean), [Lem_QSampVerif_CCZNativeControlledPauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeControlledPauliHistory.lean), [Lem_QSampVerif_CCZNativeControlledTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeControlledTwirl.lean), [Lem_QSampVerif_CCZNativeTreePreparation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeTreePreparation.lean), [Lem_QSampVerif_CCZNativeLoadedRounds](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLoadedRounds.lean), [Lem_QSampVerif_CCZNativeRosterLookup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeRosterLookup.lean), [Lem_QSampVerif_CCZNativeGroupedVerifier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeGroupedVerifier.lean), [Lem_QSampVerif_CCZNativeMeasuredPadTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeMeasuredPadTransport.lean), [Lem_QSampVerif_CCZLoadedPacketRouting](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZLoadedPacketRouting.lean), [Lem_QSampVerif_CCZNativeLoadedBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLoadedBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUseActiveKeys.lean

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

import Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9
import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseActiveKeys


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose
open TriorthogonalCCZ (absorbLogicalFrameEquiv)

/-- The physical register drops measured suffix blocks. The verifier keeps
these and the consumed resource pads in virtual slots for later auditing. -/
def activeUseKeys {v n : ℕ} (hn : n ≤ 6) (k : NativeUseKeys v) : RegisterKeys v n :=
  fun i => k (useWire (Fin.castLE hn i))

/-- The addressed pair in every instruction remains in the live prefix. -/
def useAddressPair {n : ℕ} (a b : Fin n) (h : a ≠ b) : Fin 2 ↪ Fin n where
  toFun := ![a,b]
  inj' i j e := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h e).elim
    · exact (h e.symm).elim
    · rfl

private theorem cvqcPrivate1_wire_castLE_ne {n : ℕ} (hn : n ≤ 6) {a b : Fin n} (h : a ≠ b) :
    useWire (Fin.castLE hn a) ≠ useWire (Fin.castLE hn b) :=
  fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) (Sum.inl.inj e)))

theorem activeUseKeys_cnot {v n : ℕ} (hn : n ≤ 6) (a b : Fin n) (h : a ≠ b)
    (k : NativeUseKeys v) :
    activeUseKeys hn (useCNOTKeys (Fin.castLE hn a) (Fin.castLE hn b)
      (fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))) k) =
      registerCNOTKeys (useAddressPair a b h) (activeUseKeys hn k) := by
  funext j
  let select := useAddressPair a b h
  let A := Fin.castLE hn a
  let B := Fin.castLE hn b
  have hab : A ≠ B := fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))
  let kk := activeUseKeys hn k
  let p := cnotPadUpdate (kk (select 0)) (kk (select 1))
  change useCNOTKeys A B hab k (useWire (Fin.castLE hn j)) =
    (selectedRegister select (Pad (Positions v))).symm (![p.1,p.2],fun u => kk u.1) j
  by_cases ha : j = a
  · subst j
    rw [show a = select 0 by rfl, selectedRegister_symm_used]
    exact useCNOTKeys_left A B hab k
  by_cases hb : j = b
  · subst j
    rw [show b = select 1 by rfl, selectedRegister_symm_used]
    exact useCNOTKeys_right A B hab k
  have hOff : j ∉ Set.range select := by
    rintro ⟨i,e⟩
    fin_cases i
    · exact ha e.symm
    · exact hb e.symm
  rw [show j = (⟨j,hOff⟩ : {i // i ∉ Set.range select}).1 by rfl, selectedRegister_symm_unused]
  exact useCNOTKeys_away A B hab k _ (cvqcPrivate1_wire_castLE_ne hn ha) (cvqcPrivate1_wire_castLE_ne hn hb)

theorem activeUseKeys_hadamard {v n : ℕ} (hn : n ≤ 6) (π : Equiv.Perm (Positions v))
    (i : Fin n) (g : Fin 4) (lab : BellLabel) (k : NativeUseKeys v) :
    activeUseKeys hn (useHKeys π (Fin.castLE hn i) g lab k) =
      Function.update (activeUseKeys hn k) i (absorbLogicalFrame π (k (useHadamardEndpoint g)) lab.1 lab.2) := by
  funext j
  by_cases hij : j = i
  · subst j
    rw [Function.update_self]
    exact useHKeys_live _ _ _ _ _
  rw [Function.update_of_ne hij]
  exact useHKeys_away _ _ _ _ _ _ (cvqcPrivate1_wire_castLE_ne hn hij) (by simp [useWire,useHadamardEndpoint])

theorem activeUseKeys_controlled_live {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (aux : ControlledUseAuxiliaryPads (Pad (Positions v))) (k : NativeUseKeys v)
    (a b : Fin n) (h : a ≠ b) :
    let pq := nativeControlledReadKeys split tr aux k (Fin.castLE hn a) (Fin.castLE hn b)
    packetData pq.1 pq.2 ∘ controlledInputSites split tr = activeUseKeys hn k ∘ useAddressPair a b h := by
  funext j
  change (nativeControlledReadKeys split tr aux k (Fin.castLE hn a) (Fin.castLE hn b)).1
    (split.symm (.inl (tr.symm (false,j)))) = activeUseKeys hn k (useAddressPair a b h j)
  simp only [nativeControlledReadKeys, Equiv.apply_symm_apply, Bool.false_eq_true, if_false]
  fin_cases j <;> rfl

theorem activeUseKeys_controlled {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (g : Fin 3) (k : NativeUseKeys v) (a b : Fin n) (h : a ≠ b) (c : Bool) (lab : Fin 8 → BellLabel) :
    activeUseKeys hn (useControlledCNOTKeys split tr π g (Fin.castLE hn a) (Fin.castLE hn b) c lab k) =
      controlledRegisterKeys (useAddressPair a b h) split tr π (activeUseKeys hn k)
        (fun j => k (useControlledEndpoint g j)) c lab := by
  funext j
  let select := useAddressPair a b h
  let A := Fin.castLE hn a
  let B := Fin.castLE hn b
  have hab : A ≠ B := fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))
  let out := updateOutputKeys tr π (fun x => k (useControlledEndpoint g x))
    (gadgetOutputFrames cnotFrameUpdate c (layerReports tr (splitLayerLabels split lab).1)
      (layerReports tr (splitLayerLabels split lab).2))
  change useControlledCNOTKeys split tr π g A B c lab k (useWire (Fin.castLE hn j)) =
    (selectedRegister select (Pad (Positions v))).symm (trackKeys tr out false,fun t => activeUseKeys hn k t.1) j
  have hLive := useControlledCNOTKeys_live split tr π g A B hab c lab k
  by_cases ha : j = a
  · subst j
    rw [show a = select 0 by rfl, selectedRegister_symm_used]
    exact congrArg Prod.fst hLive
  by_cases hb : j = b
  · subst j
    rw [show b = select 1 by rfl, selectedRegister_symm_used]
    exact congrArg Prod.snd hLive
  have hOff : j ∉ Set.range select := by
    rintro ⟨i,e⟩
    fin_cases i
    · exact ha e.symm
    · exact hb e.symm
  rw [show j = (⟨j,hOff⟩ : {i // i ∉ Set.range select}).1 by rfl, selectedRegister_symm_unused]
  exact useControlledCNOTKeys_away split tr π g A B c lab k _
    (cvqcPrivate1_wire_castLE_ne hn ha) (cvqcPrivate1_wire_castLE_ne hn hb) (fun j => by simp [useWire,useControlledEndpoint])

theorem activeUseKeys_drop {v n : ℕ} (hn : n+1 ≤ 6) (k : NativeUseKeys v) :
    (fun j : Fin n => activeUseKeys hn k j.castSucc) = activeUseKeys (by omega : n ≤ 6) k := rfl


theorem activeUseKeys_pauli {v n : ℕ} (hn : n ≤ 6) (π : Equiv.Perm (Positions v))
    (i : Fin n) (x z : Bool) (k : NativeUseKeys v) :
    activeUseKeys hn (usePauliKeys π (Fin.castLE hn i) x z k) =
      Function.update (activeUseKeys hn k) i (absorbLogicalFrame π (activeUseKeys hn k i) x z) := by
  funext j
  by_cases e : j = i
  · subst j
    rw [Function.update_self]
    unfold activeUseKeys usePauliKeys
    change (if useWire (Fin.castLE hn i) = useWire (Fin.castLE hn i) then
      absorbLogicalFrameEquiv π x z else Equiv.refl _) (k (useWire (Fin.castLE hn i))) = _
    rw [if_pos rfl]
    rfl
  rw [Function.update_of_ne e]
  exact usePauliKeys_away _ _ _ _ _ _ (cvqcPrivate1_wire_castLE_ne hn e)

end QSampVerif.CCZInjection

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

private theorem cvqcPrivate1_logicalFrameAt_single_axis_involutive {Ref : Type*} {n : ℕ} (i : Fin n) (x z : Bool)
    (h : (x && z) = false) (ψ : Qubits n → Ref → ℂ) :
    logicalFrameAt i x z (logicalFrameAt i x z ψ) = ψ := by
  funext a r
  cases x <;> cases z
  · simp [logicalFrameAt, Function.update_eq_self]
  · cases hai : a i <;> simp [logicalFrameAt, hai] <;> rw [← hai, Function.update_eq_self]
  · simp [logicalFrameAt, Function.update_self, Function.update_idem, Function.update_eq_self]
  · cases h

/-- In the native use each in-place Pauli correction has at most one axis.
The physical operation is the identity, with exact updated keys and phase. -/
theorem encodeRegister_frameUpdate {Ref : Type*} {v n : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (i : Fin n) (x z : Bool) (h : (x && z) = false) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ a r =
      sign ((k i).z ⬝ᵥ logicalPhysicalMask π x) *
        encodeRegister v n π (Function.update k i (absorbLogicalFrame π (k i) x z))
          (logicalFrameAt i x z ψ) a r := by
  have hf := encodeRegister_absorbFrame π k i x z (logicalFrameAt i x z ψ) a r
  rwa [cvqcPrivate1_logicalFrameAt_single_axis_involutive i x z h ψ] at hf

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestStages


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Matrix

abbrev UseCipher (v n : ℕ) (Ref : Type*) := RegisterBasis v n → Ref → ℂ
abbrev UsePlain (n : ℕ) (Ref : Type*) := Qubits n → Ref → ℂ

/-- One physical step with exact current-prefix encoding and verifier update.
The state dimension decreases only on literal trailing-block readout. -/
structure HonestUseStage (v : ℕ) (Ref : Type*) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    {n m : ℕ} (hn : n ≤ 6) (hm : m ≤ 6) (op : NativeUseInstruction) where
  logical : UsePlain n Ref → UsePlain m Ref
  physical : NativeUseKeys v → UseInstructionBranch v op → UseCipher v n Ref →ₗ[ℂ] UseCipher v m Ref
  factor : ∀ key raw next coeff, op.branchFactor split tr π aux reports key raw = some (next,coeff) →
    ∀ f, physical key raw (encodeRegister v n π (activeUseKeys hn key) f) =
      coeff • encodeRegister v m π (activeUseKeys hm next) (logical f)

noncomputable def cnotUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (a b : Fin n) (hab : a ≠ b) :
    HonestUseStage v Ref split tr π aux reports hn hn (.cnot (Fin.castLE hn a) (Fin.castLE hn b)
      (fun e => hab (Fin.ext (congrArg (fun j : Fin 6 => j.val) e)))) where
  logical := logicalCNOTAt (useAddressPair a b hab)
  physical _ _ :=
    { toFun := physicalCNOTAt (useAddressPair a b hab)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  factor key raw next coeff h f := by
    change some (_, (1 : ℂ)) = some (next,coeff) at h
    cases h
    funext x r
    change physicalCNOTAt (useAddressPair a b hab) (encodeRegister v n π (activeUseKeys hn key) f) x r =
      (1 : ℂ) * _
    rw [physicalCNOTAt_factor, one_mul, activeUseKeys_cnot]

noncomputable def hadamardUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) (i : Fin n) (g : Fin 4) :
    HonestUseStage v Ref split tr π aux reports hn hn (.hadamard (Fin.castLE hn i) g) where
  logical := logicalHadamardAt i
  physical key raw := (honestHadamardStep v n π i (aux.1 g) (key (useHadamardEndpoint g))).physical (activeUseKeys hn key) raw
  factor key raw next coeff h f := by
    let k := activeUseKeys hn key
    let a := aux.1 g
    let b := key (useHadamardEndpoint g)
    let d := decodeBell v π (k i) a raw
    change d.map (fun t => (_,authenticatedHadamardCoeff v π (k i) a b raw t)) = some (next,coeff) at h
    cases hd : d with
    | none => rw [hd] at h; cases h
    | some label =>
      rw [hd] at h
      cases h
      have hf := (honestHadamardStep (Ref := Ref) v n π i a b).factor k raw f
      unfold honestHadamardStep at hf
      simp only [← show d = decodeBell v π (k i) a raw by rfl, authenticatedHadamardScale, hd, Option.map_some] at hf
      rw [activeUseKeys_hadamard]
      exact hf

private noncomputable def cvqcPrivate2_readUseLinear {Ref : Type*} {v n : ℕ} (basis : MeasurementBasis)
    (raw : Report v) : UseCipher v (n+1) Ref →ₗ[ℂ] UseCipher v n Ref where
  toFun := physicalReadLast basis raw
  map_add' f g := by
    funext a r
    cases basis <;> simp [physicalReadLast,readAuthenticatedBlock,TrapCode.fourier,Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a r
    cases basis with
    | z => rfl
    | x =>
      simp only [physicalReadLast,readAuthenticatedBlock,TrapCode.fourier,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp only [mul_left_comm _ c, ← Finset.mul_sum]

noncomputable def measureUseStage {Ref : Type*} {v n : ℕ} (hn : n+1 ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) (basis : MeasurementBasis) (j : Fin 3) :
    HonestUseStage v Ref split tr π aux reports hn (by omega : n ≤ 6)
      (.measure (Fin.castLE hn (Fin.last n)) basis j) where
  logical := logicalReadLast basis (useDecodedBit reports j)
  physical _ raw := cvqcPrivate2_readUseLinear basis raw
  factor key raw next coeff h f := by
    let k := activeUseKeys hn key
    let b := useDecodedBit reports j
    cases basis with
    | x =>
      let d := decodeRawX (strictDecX (Steane.checks v)) π (k (Fin.last n)) raw
      change (if d = some b then some (key,xBranchScale v (k (Fin.last n)) raw) else none) = some (next,coeff) at h
      by_cases hD : d = some b
      · rw [if_pos hD] at h
        cases h
        funext a r
        change physicalReadLast .x raw (encodeRegister v (n+1) π k f) a r = _
        rw [physicalReadLast_x]
        change (match d with | none => _ | some _ => _) = _
        rw [hD]
        rfl
      · rw [if_neg hD] at h
        cases h
    | z =>
      let d := decodeRawZ (strictDecZ (Steane.checks v)) π (k (Fin.last n)) raw
      change (if d = some b then some (key,zBranchScale v (k (Fin.last n)) raw) else none) = some (next,coeff) at h
      by_cases hD : d = some b
      · rw [if_pos hD] at h
        cases h
        funext a r
        change physicalReadLast .z raw (encodeRegister v (n+1) π k f) a r = _
        rw [physicalReadLast_z]
        change (match d with | none => _ | some _ => _) = _
        rw [hD]
        rfl
      · rw [if_neg hD] at h
        cases h

private noncomputable def cvqcPrivate2_controlledUseLinear {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (raw : Fin 8 → BellRecord v) (down : Fin 2 → Report v) : UseCipher v n Ref →ₗ[ℂ] UseCipher v n Ref where
  toFun f a r := physicalControlledCNOTAt select split tr π p q output c f raw down a r
  map_add' f g := by
    funext a r
    simp [physicalControlledCNOTAt,measureRawPairs,Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a r
    simp only [physicalControlledCNOTAt,measureRawPairs,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl

noncomputable def controlledUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (a b : Fin n) (hab : a ≠ b) (g j : Fin 3) :
    HonestUseStage v Ref split tr π aux reports hn hn (.controlledCNOT g (Fin.castLE hn a) (Fin.castLE hn b)
      (fun e => hab (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))) j) where
  logical f := if useDecodedBit reports j then logicalCNOTAt (useAddressPair a b hab) f else f
  physical key raw :=
    let pq := nativeControlledReadKeys split tr (aux.2 g) key (Fin.castLE hn a) (Fin.castLE hn b)
    let out := fun i => key (useControlledEndpoint g i)
    cvqcPrivate2_controlledUseLinear (useAddressPair a b hab) split tr π pq.1 pq.2 out (useDecodedBit reports j) raw.1 raw.2
  factor key raw next coeff h f := by
    let k := activeUseKeys hn key
    let p := nativeControlledReadKeys split tr (aux.2 g) key (Fin.castLE hn a) (Fin.castLE hn b)
    let out := fun i => key (useControlledEndpoint g i)
    let c := useDecodedBit reports j
    let d := decodeBellPairs v 8 π p.1 p.2 raw.1
    change d.map (fun lab => (_,controlledCNOTRawScalar split tr π p.1 p.2 out c raw.1 lab raw.2)) =
      some (next,coeff) at h
    cases hD : d with
    | none => rw [hD] at h; cases h
    | some lab =>
      rw [hD] at h
      cases h
      funext x r
      change physicalControlledCNOTAt (useAddressPair a b hab) split tr π p.1 p.2 out c
        (encodeRegister v n π k f) raw.1 raw.2 x r = _
      have hc := physicalControlledCNOTAt_factor (useAddressPair a b hab) split tr π k p.1 p.2 out c
        (activeUseKeys_controlled_live hn split tr (aux.2 g) key a b hab) f raw.1 lab hD x raw.2 r
      rw [hc, activeUseKeys_controlled hn split tr π g key a b hab c lab]
      rfl

noncomputable def pauliUseStage {Ref : Type*} {v n : ℕ} (hn : n ≤ 6)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports)
    (i : Fin n) (x z : Bool) (hAxis : (x && z) = false) (j : Fin 3) :
    HonestUseStage v Ref split tr π aux reports hn hn (.pauli (Fin.castLE hn i) x z j) where
  logical := logicalFrameAt i (x && useDecodedBit reports j) (z && useDecodedBit reports j)
  physical _ _ := LinearMap.id
  factor key raw next coeff h f := by
    change some (_,PauliBinary.sign _) = some (next,coeff) at h
    cases h
    funext a r
    simp only [LinearMap.id_apply, activeUseKeys_pauli]
    exact encodeRegister_frameUpdate π (activeUseKeys hn key) i _ _ (by
      rw [Bool.and_assoc, Bool.and_left_comm (useDecodedBit reports j), ← Bool.and_assoc, hAxis]
      rfl) f a r

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseHonestProgram


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose

/-- The typed native chronological schedule. The checked primitive keeps
track of its input/output dimensions, while the raw indices remain indexed
by the exact original instruction list. -/
inductive HonestUseProgram (v : ℕ) (Ref : Type*) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (reports : Reports) :
    {n m : ℕ} → (n ≤ 6) → (m ≤ 6) → List NativeUseInstruction → Type _
  | nil {n : ℕ} (hn : n ≤ 6) : HonestUseProgram v Ref split tr π aux reports hn hn []
  | cons {n k m : ℕ} {hn : n ≤ 6} {hk : k ≤ 6} {hm : m ≤ 6}
      {op : NativeUseInstruction} {ops : List NativeUseInstruction}
      (stage : HonestUseStage v Ref split tr π aux reports hn hk op)
      (tail : HonestUseProgram v Ref split tr π aux reports hk hm ops) :
      HonestUseProgram v Ref split tr π aux reports hn hm (op :: ops)

/-- The literal physical stages of Figure 10, including its decreasing live
register sizes and each checked single-axis verifier update. -/
noncomputable def nativeHonestUseProgram {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (t : Reports) :
    HonestUseProgram v Ref split tr π aux t (by decide : 6 ≤ 6) (by decide : 3 ≤ 6) nativeUseInstructions :=
  .cons (cnotUseStage (by decide : 6 ≤ 6) split tr π aux t 0 3 (by decide)) <|
  .cons (cnotUseStage (by decide : 6 ≤ 6) split tr π aux t 1 4 (by decide)) <|
  .cons (hadamardUseStage (by decide : 6 ≤ 6) split tr π aux t 5 0) <|
  .cons (cnotUseStage (by decide : 6 ≤ 6) split tr π aux t 5 2 (by decide)) <|
  .cons (measureUseStage (by decide : 5+1 ≤ 6) split tr π aux t .x 0) <|
  .cons (hadamardUseStage (by decide : 5 ≤ 6) split tr π aux t 1 1) <|
  .cons (controlledUseStage (by decide : 5 ≤ 6) split tr π aux t 0 1 (by decide) 0 0) <|
  .cons (hadamardUseStage (by decide : 5 ≤ 6) split tr π aux t 1 2) <|
  .cons (pauliUseStage (by decide : 5 ≤ 6) split tr π aux t 2 false true (by decide) 0) <|
  .cons (measureUseStage (by decide : 4+1 ≤ 6) split tr π aux t .z 1) <|
  .cons (controlledUseStage (by decide : 4 ≤ 6) split tr π aux t 0 2 (by decide) 1 1) <|
  .cons (pauliUseStage (by decide : 4 ≤ 6) split tr π aux t 1 true false (by decide) 1) <|
  .cons (measureUseStage (by decide : 3+1 ≤ 6) split tr π aux t .z 2) <|
  .cons (controlledUseStage (by decide : 3 ≤ 6) split tr π aux t 1 2 (by decide) 2 2) <|
  .cons (pauliUseStage (by decide : 3 ≤ 6) split tr π aux t 0 true false (by decide) 2) <|
  .cons (hadamardUseStage (by decide : 3 ≤ 6) split tr π aux t 2 3) <|
  .nil _

variable {v : ℕ} {Ref : Type*} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tr : Fin 4 ≃ Bool × Fin 2}
    {π : Equiv.Perm (Positions v)} {aux : UseAuxiliaryPads (Pad (Positions v))} {t : Reports}

/-- Apply the decoded logical schedule in real chronological order, dropping
the measured suffix coordinates at their original positions. -/
noncomputable def HonestUseProgram.logical :
    {n m : ℕ} → {hn : n ≤ 6} → {hm : m ≤ 6} → {ops : List NativeUseInstruction} →
    HonestUseProgram v Ref split tr π aux t hn hm ops → UsePlain n Ref → UsePlain m Ref
  | _,_,_,_,_,.nil _, f => f
  | _,_,_,_,_,.cons op tail, f => tail.logical (op.logical f)

/-- Compose the actual physical maps in order after applying the acceptance
conditions. Both the original raw report and the internal discarded basis
labels are passed to each addressed stage unchanged. -/
noncomputable def HonestUseProgram.physical :
    {n m : ℕ} → {hn : n ≤ 6} → {hm : m ≤ 6} → {ops : List NativeUseInstruction} →
    HonestUseProgram v Ref split tr π aux t hn hm ops →
      NativeUseKeys v → UseInstructionBranches v ops → UseCipher v n Ref →ₗ[ℂ] UseCipher v m Ref
  | _,_,_,_,_,.nil _, _, _ => LinearMap.id
  | _,_,_,_,_ :: _,.cons op tail, key, raw =>
    match NativeUseInstruction.branchFactor split tr π aux t _ key raw.1 with
    | none => 0
    | some (next,_) => (tail.physical next raw.2).comp (op.physical key raw.1)

theorem HonestUseProgram.physical_factor {n m : ℕ} {hn : n ≤ 6} {hm : m ≤ 6}
    {ops : List NativeUseInstruction} (P : HonestUseProgram v Ref split tr π aux t hn hm ops)
    (key : NativeUseKeys v) (raw : UseInstructionBranches v ops) (ψ : UsePlain n Ref) :
    P.physical key raw (encodeRegister v n π (activeUseKeys hn key) ψ) =
      match nativeUseFactors split tr π aux t ops raw key with
      | none => 0
      | some (next,c) => c • encodeRegister v m π (activeUseKeys hm next) (P.logical ψ) := by
  induction P generalizing key with
  | nil hn => simp [HonestUseProgram.physical, HonestUseProgram.logical, nativeUseFactors]
  | @cons n k m hn hk hm op ops head tail ih =>
    cases h : op.branchFactor split tr π aux t key raw.1 with
    | none => simp [HonestUseProgram.physical, nativeUseFactors, h]
    | some p =>
      rcases p with ⟨next,coeff⟩
      simp only [HonestUseProgram.physical, HonestUseProgram.logical, nativeUseFactors, h, LinearMap.comp_apply]
      rw [head.factor key raw.1 next coeff h ψ, map_smul, ih]
      cases hc : nativeUseFactors split tr π aux t ops raw.2 next with
      | none => simp [hc]
      | some q =>
        rcases q with ⟨k,c⟩
        simp only [Option.bind_some, hc, Option.map_some, mul_smul]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUseLogicalProgram


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open QAlgorithms QAlgorithms.Complexity TrapCode
open scoped Matrix

private def cvqcPrivate4_extendUse {n : ℕ} (d : Qubits 6) (a : Qubits n) : Qubits 6 :=
  fun i => if h : i.val < n then a ⟨i.val,h⟩ else d i

private def cvqcPrivate4_sliceUse {Ref : Type*} {n : ℕ} (d : Qubits 6) (f : UsePlain 6 Ref) : UsePlain n Ref :=
  fun a r => f (cvqcPrivate4_extendUse d a) r

private theorem cvqcPrivate4_extendUse_wire {n : ℕ} (hn : n ≤ 6) (d : Qubits 6) (a : Qubits n) (i : Fin n) :
    cvqcPrivate4_extendUse d a (Fin.castLE hn i) = a i := dif_pos i.isLt

private theorem cvqcPrivate4_extendUse_update {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (a : Qubits n) (j : Fin n) (b : Bool) :
    cvqcPrivate4_extendUse d (Function.update a j b) = Function.update (cvqcPrivate4_extendUse d a) (Fin.castLE hn j) b := by
  funext i
  by_cases he : i = Fin.castLE hn j
  · rw [he, cvqcPrivate4_extendUse_wire, Function.update_self, Function.update_self]
  rw [Function.update_of_ne he]
  unfold cvqcPrivate4_extendUse
  split
  · have hne : (⟨i.val, ‹i.val < n›⟩ : Fin n) ≠ j := fun e => he (Fin.ext (congrArg (fun i : Fin n => i.val) e))
    rw [Function.update_of_ne hne]
  · rfl

private theorem cvqcPrivate4_extendUse_snoc {n : ℕ} (hn : n+1 ≤ 6) (d : Qubits 6) (a : Qubits n) (b : Bool) :
    cvqcPrivate4_extendUse d (Fin.snoc a b) =
      Function.update (cvqcPrivate4_extendUse d a) (Fin.castLE hn (Fin.last n)) b := by
  funext i
  classical
  by_cases he : i = Fin.castLE hn (Fin.last n)
  · rw [he, cvqcPrivate4_extendUse_wire, Function.update_self, Fin.snoc_last]
  rw [Function.update_of_ne he]
  by_cases hi : i.val < n
  · have hp : i.val < n+1 := by omega
    simp only [cvqcPrivate4_extendUse, dif_pos hi, dif_pos hp]
    exact Fin.snoc_castSucc (α := fun _ => Bool) b a ⟨i.val,hi⟩
  · have hi' : ¬i.val < n+1 := by
      have hne : i.val ≠ n := fun e => he (Fin.ext e)
      omega
    simp only [cvqcPrivate4_extendUse, dif_neg hi, dif_neg hi']

private theorem cvqcPrivate4_sliceUse_cnot {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (a b : Fin n) (h : a ≠ b) (f : UsePlain 6 Ref) :
    logicalCNOTAt (useAddressPair a b h) (cvqcPrivate4_sliceUse d f) =
      cvqcPrivate4_sliceUse d (fun y r => (Instr.cnot (Fin.castLE hn a) (Fin.castLE hn b)
        (fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e)))).apply (fun x => f x r) y) := by
  funext x r
  change f (cvqcPrivate4_extendUse d (Function.update x b (xor (x a) (x b)))) r =
    f (Function.update (cvqcPrivate4_extendUse d x) (Fin.castLE hn b)
      (xor (cvqcPrivate4_extendUse d x (Fin.castLE hn b)) (cvqcPrivate4_extendUse d x (Fin.castLE hn a)))) r
  rw [cvqcPrivate4_extendUse_update hn, cvqcPrivate4_extendUse_wire hn, cvqcPrivate4_extendUse_wire hn, Bool.xor_comm]

private theorem cvqcPrivate4_hadamard_eq_hMat (a b : Bool) : hadamard a b = hMat a b := by
  cases a <;> cases b <;> simp [hadamard,hMat]

private theorem cvqcPrivate4_sliceUse_h {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (i : Fin n) (f : UsePlain 6 Ref) :
    logicalHadamardAt i (cvqcPrivate4_sliceUse d f) =
      cvqcPrivate4_sliceUse d (fun y r => (Instr.h (Fin.castLE hn i)).apply (fun x => f x r) y) := by
  funext x r
  unfold logicalHadamardAt cvqcPrivate4_sliceUse Instr.apply apply1
  simp only [cvqcPrivate4_extendUse_update hn, cvqcPrivate4_extendUse_wire hn, cvqcPrivate4_hadamard_eq_hMat]

private theorem cvqcPrivate4_sliceUse_controlled {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (a b : Fin n) (h : a ≠ b) (g j : Fin 3) (t : Reports) (f : UsePlain 6 Ref) :
    (if useDecodedBit t j then logicalCNOTAt (useAddressPair a b h) (cvqcPrivate4_sliceUse d f) else cvqcPrivate4_sliceUse d f) =
      cvqcPrivate4_sliceUse d (fun y r =>
        (NativeUseInstruction.controlledCNOT g (Fin.castLE hn a) (Fin.castLE hn b)
          (fun e => h (Fin.ext (congrArg (fun i : Fin 6 => i.val) e))) j).apply t (fun x => f x r) y) := by
  cases hd : useDecodedBit t j
  · simp only [hd, Bool.false_eq_true, if_false, NativeUseInstruction.apply, id_eq]
  · simp only [hd, if_true, NativeUseInstruction.apply]
    exact cvqcPrivate4_sliceUse_cnot hn d a b h f

private theorem cvqcPrivate4_sliceUse_measure {Ref : Type*} {n : ℕ} (hn : n+1 ≤ 6) (d : Qubits 6)
    (basis : MeasurementBasis) (j : Fin 3) (t : Reports) (f : UsePlain 6 Ref)
    (hd : d (Fin.castLE hn (Fin.last n)) = useDecodedBit t j) :
    logicalReadLast (n := n) basis (useDecodedBit t j) (cvqcPrivate4_sliceUse d f) =
      cvqcPrivate4_sliceUse d (fun y r => (NativeUseInstruction.measure (Fin.castLE hn (Fin.last n)) basis j).apply
        t (fun x => f x r) y) := by
  funext x r
  let i := Fin.castLE hn (Fin.last n)
  let b := useDecodedBit t j
  have hb : cvqcPrivate4_extendUse d x i = b := by
    unfold i cvqcPrivate4_extendUse b
    rw [dif_neg (by simp)]
    exact hd
  cases basis with
  | x =>
    change (∑ y, hadamard b y * f (cvqcPrivate4_extendUse d (Fin.snoc x y)) r) =
      if cvqcPrivate4_extendUse d x i = b then (Instr.h i).apply (fun y => f y r) (cvqcPrivate4_extendUse d x) else 0
    rw [if_pos hb]
    simp only [cvqcPrivate4_extendUse_snoc hn, Instr.apply, apply1, hb, cvqcPrivate4_hadamard_eq_hMat]
    rfl
  | z =>
    change f (cvqcPrivate4_extendUse d (Fin.snoc x b)) r =
      if cvqcPrivate4_extendUse d x i = b then f (cvqcPrivate4_extendUse d x) r else 0
    rw [if_pos hb, cvqcPrivate4_extendUse_snoc hn, ← hb]
    exact congrArg (fun y => f y r) (Function.update_eq_self i (cvqcPrivate4_extendUse d x))

private theorem cvqcPrivate4_x_at_apply (i : Fin 6) (f : QState 6) (a : Qubits 6) :
    (Instr.x i).apply f a = f (Function.update a i (!a i)) := by
  cases h : a i <;> simp [Instr.apply, apply1, xMat, h]

private theorem cvqcPrivate4_s_once_apply (i : Fin 6) (f : QState 6) (a : Qubits 6) :
    (Instr.s i).apply f a = (if a i then Complex.I else 1) * f a := by
  have hu (b : Bool) (h : a i = b) : Function.update a i b = a := by
    rw [← h, Function.update_eq_self]
  cases ha : a i <;> simp [Instr.apply, apply1, sMat, ha, hu _ ha]

private theorem cvqcPrivate4_s_twice_apply (i : Fin 6) (f : QState 6) (a : Qubits 6) :
    (Instr.s i).apply ((Instr.s i).apply f) a = (if a i then -1 else 1) * f a := by
  rw [cvqcPrivate4_s_once_apply, cvqcPrivate4_s_once_apply]
  cases a i <;> simp [← mul_assoc, Complex.I_mul_I]

private theorem cvqcPrivate4_sliceUse_pauli {Ref : Type*} {n : ℕ} (hn : n ≤ 6) (d : Qubits 6)
    (i : Fin n) (x z : Bool) (hAxis : (x && z) = false) (j : Fin 3) (t : Reports) (f : UsePlain 6 Ref) :
    logicalFrameAt i (x && useDecodedBit t j) (z && useDecodedBit t j) (cvqcPrivate4_sliceUse d f) =
      cvqcPrivate4_sliceUse d (fun y r => (NativeUseInstruction.pauli (Fin.castLE hn i) x z j).apply t (fun a => f a r) y) := by
  funext a r
  cases h : useDecodedBit t j <;> cases x <;> cases z <;>
    simp only [logicalFrameAt, cvqcPrivate4_sliceUse, NativeUseInstruction.apply, h, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, if_false, if_true, Bool.xor_false, Bool.xor_true,
      Function.update_eq_self, cvqcPrivate4_extendUse_update hn, cvqcPrivate4_x_at_apply, cvqcPrivate4_s_twice_apply, cvqcPrivate4_extendUse_wire hn] <;>
    simp_all


/-- The literal schedule that drops each measured wire immediately has the
same logical branch as the parked-wire formulation of the injection proof. -/
theorem nativeHonestUseProgram_logical_apply {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (t : Reports) (f : UsePlain 6 Ref) (x : Qubits 3) (r : Ref) :
    (nativeHonestUseProgram split tr π aux t).logical f x r =
      (nativeUseInstructions.foldl (fun g op => op.apply t g) (fun y => f y r))
        ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] := by
  let d : Qubits 6 := ![false,false,false,t.2.2,t.2.1,t.1]
  have hFull : cvqcPrivate4_sliceUse (n := 6) d f = f := by
    funext y q
    have h (i : Fin 6) : cvqcPrivate4_extendUse d y i = y i := dif_pos i.isLt
    exact congrArg (fun z => f z q) (funext h)
  have hSlice : cvqcPrivate4_extendUse d x = ![x 0,x 1,x 2,t.2.2,t.2.1,t.1] := by
    funext i
    fin_cases i <;> rfl
  have hx (g : UsePlain 6 Ref) := cvqcPrivate4_sliceUse_measure (n := 5) (by decide) d .x 0 t g rfl
  have hz4 (g : UsePlain 6 Ref) := cvqcPrivate4_sliceUse_measure (n := 4) (by decide) d .z 1 t g rfl
  have hz3 (g : UsePlain 6 Ref) := cvqcPrivate4_sliceUse_measure (n := 3) (by decide) d .z 2 t g rfl
  have hp2 (g : UsePlain 6 Ref) := cvqcPrivate4_sliceUse_pauli (n := 5) (by decide) d 2 false true rfl 0 t g
  have hp1 (g : UsePlain 6 Ref) := cvqcPrivate4_sliceUse_pauli (n := 4) (by decide) d 1 true false rfl 1 t g
  have hp0 (g : UsePlain 6 Ref) := cvqcPrivate4_sliceUse_pauli (n := 3) (by decide) d 0 true false rfl 2 t g
  have hCnot {n : ℕ} (hn : n ≤ 6) (a b : Fin n) (h : a ≠ b) (g : UsePlain 6 Ref) :=
    cvqcPrivate4_sliceUse_cnot hn d a b h g
  have hH {n : ℕ} (hn : n ≤ 6) (i : Fin n) (g : UsePlain 6 Ref) :=
    cvqcPrivate4_sliceUse_h hn d i g
  have hC {n : ℕ} (hn : n ≤ 6) (a b : Fin n) (h : a ≠ b) (e j : Fin 3) (g : UsePlain 6 Ref) :=
    cvqcPrivate4_sliceUse_controlled hn d a b h e j t g
  conv_lhs => rw [← hFull]
  simp only [nativeHonestUseProgram, HonestUseProgram.logical, cnotUseStage, hadamardUseStage,
    measureUseStage, controlledUseStage, pauliUseStage]
  rw [hCnot (by decide) 0 3 (by decide), hCnot (by decide) 1 4 (by decide),
    hH (by decide) 5, hCnot (by decide) 5 2 (by decide), hx,
    hH (by decide) 1, hC (by decide) 0 1 (by decide) 0 0, hH (by decide) 1, hp2, hz4,
    hC (by decide) 0 2 (by decide) 1 1, hp1, hz3,
    hC (by decide) 1 2 (by decide) 2 2, hp0, hH (by decide) 2]
  simp only [cvqcPrivate4_sliceUse, hSlice, nativeUseInstructions, List.foldl_cons, List.foldl_nil]
  rfl

/-- The normalized ideal CCZ action of the decoded address-level schedule,
before multiplying by its independent physical trap/gadget scalar. -/
theorem nativeHonestUseProgram_logical_ccz {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (aux : UseAuxiliaryPads (Pad (Positions v))) (t : Reports) (ψ : UsePlain 3 Ref) :
    (nativeHonestUseProgram split tr π aux t).logical
      (fun y q => (magicState (y 0,y 1,y 2) : ℂ) * ψ ![y 3,y 4,y 5] q) =
      (branchScale : ℂ) • logicalInstruction (.ccz 0 1 2) ψ := by
  funext x r
  rw [nativeHonestUseProgram_logical_apply]
  let ψ' : Bits → Ref → ℂ := fun b q => ψ ![b.1,b.2.1,b.2.2] q
  have h := nativeUseInstructions_apply_complex t ψ' x r
  have hx : ![x 0,x 1,x 2] = x := by
    funext j
    fin_cases j <;> rfl
  change _ = (branchScale : ℂ) * (if x 0 && x 1 && x 2 then -ψ x r else ψ x r)
  rw [h]
  unfold ψ'
  simp only [hx, sign, Complex.ofReal_mul]
  split <;> simp

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalOuterBudget


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev cvqcPrivate5_DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2
private abbrev cvqcPrivate5_BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private theorem cvqcPrivate5_tensorIdentity_isometry {A L : Type*} [Fintype A] [Fintype L]
    [DecidableEq A] [DecidableEq L] (U : Matrix A A ℂ) (h : Uᴴ * U = 1) :
    (U ⊗ₖ (1 : Matrix L L ℂ))ᴴ * (U ⊗ₖ (1 : Matrix L L ℂ)) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, h, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.one_kronecker_one]

/-- The exact native X/Z basis and computational report relabeling meet the
joint residual budget at a physical packet cut. The prover operation may
act on every live coordinate and its arbitrary private reference. -/
theorem nativeDirectRead_referenceBudget {L S R : Type*}
    [Fintype L] [Fintype S] [Fintype R] [DecidableEq L] [DecidableEq S]
    (v : ℕ) (basis : MeasurementBasis)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (G : Matrix ((Report v × L) × S) ((Report v × L) × S) ℂ)
    (M : Matrix (cvqcPrivate5_DirectWord v × (R × (L × S))) (cvqcPrivate5_DirectWord v × (L × S)) ℂ)
    (hM : IsKrausContraction M)
    (correction : UseTwirlWordPad v → R → Matrix L L ℂ)
    (hCorrection : ∀ q r, correction q r * (correction q r)ᴴ = 1) :
    let E := (useReportWord v).prodCongr (Equiv.refl L)
    let U := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix L L ℂ)
    let W := liveTransport (S := S) E U
    let newOp := fun q r => retainedPauliResidual (M * (W * G * Wᴴ)) q r *
      (correction q r ⊗ₖ (1 : Matrix S S ℂ))
    (∑ q : UseTwirlWordPad v, ∑ r : R, refMass (liveReference L Ω) (newOp q r)) ≤
      refMass (liveReference (Report v × L) Ω) G := by
  let U := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix L L ℂ)
  have hU : Uᴴ * U = 1 := cvqcPrivate5_tensorIdentity_isometry _ (physicalPacketBasisMatrix_unitary v basis).1
  exact corrected_live_reference_step Ω hΩ ((useReportWord v).prodCongr (Equiv.refl L))
    U hU (mul_eq_one_comm.mp hU) G M hM correction hCorrection

/-- The native Bell CNOTs, physical Pauli history, and X/Z change of basis
also satisfy the joint budget when an entire read group is gathered. -/
theorem nativeBellRead_referenceBudget {L S R : Type*}
    [Fintype L] [Fintype S] [Fintype R] [DecidableEq L] [DecidableEq S]
    (v n : ℕ) (e f : Fin n → Pad (Positions v))
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (G : Matrix (((Fin n → BellRecord v) × L) × S) (((Fin n → BellRecord v) × L) × S) ℂ)
    (M : Matrix (cvqcPrivate5_BellWord v n × (R × (L × S))) (cvqcPrivate5_BellWord v n × (L × S)) ℂ)
    (hM : IsKrausContraction M)
    (correction : (cvqcPrivate5_BellWord v n × cvqcPrivate5_BellWord v n) → R → Matrix L L ℂ)
    (hCorrection : ∀ q r, correction q r * (correction q r)ᴴ = 1) :
    let E := (packBellWords v n).prodCongr (Equiv.refl L)
    let U := bellReadMatrix v n e f ⊗ₖ (1 : Matrix L L ℂ)
    let W := liveTransport (S := S) E U
    let newOp := fun q r => retainedPauliResidual (M * (W * G * Wᴴ)) q r *
      (correction q r ⊗ₖ (1 : Matrix S S ℂ))
    (∑ q : cvqcPrivate5_BellWord v n × cvqcPrivate5_BellWord v n, ∑ r : R, refMass (liveReference L Ω) (newOp q r)) ≤
      refMass (liveReference ((Fin n → BellRecord v) × L) Ω) G := by
  let U := bellReadMatrix v n e f ⊗ₖ (1 : Matrix L L ℂ)
  have hU : Uᴴ * U = 1 := cvqcPrivate5_tensorIdentity_isometry _ (bellReadMatrix_unitary v n e f).1
  exact corrected_live_reference_step Ω hΩ ((packBellWords v n).prodCongr (Equiv.refl L))
    U hU (mul_eq_one_comm.mp hU) G M hM correction hCorrection

/-- The physical transversal CNOT at the native addressed pair is a basis
permutation even on arbitrary malformed ciphertext. -/
def nativeCNOTAtEquiv {v n : ℕ} (select : Fin 2 ↪ Fin n) : Equiv.Perm (RegisterBasis v n) := by
  let f (a : RegisterBasis v n) := Function.update a (select 1) (a (select 1) + a (select 0))
  have hn : select 0 ≠ select 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (select.injective h)
  have h : Function.Involutive f := by
    intro a
    have hx : a (select 0) + a (select 0) = 0 :=
      funext fun j => (by decide : ∀ b : ZMod 2, b + b = 0) (a (select 0) j)
    simp only [f, Function.update_self, Function.update_of_ne hn, Function.update_idem,
      add_assoc, hx, add_zero, Function.update_eq_self]
  exact Function.Involutive.toPerm f h

noncomputable def nativeCNOTAtMatrix {v n : ℕ} (select : Fin 2 ↪ Fin n) :
    Matrix (RegisterBasis v n) (RegisterBasis v n) ℂ :=
  (1 : Matrix (RegisterBasis v n) (RegisterBasis v n) ℂ).submatrix (nativeCNOTAtEquiv select) id

theorem nativeCNOTAtMatrix_apply {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    (nativeCNOTAtMatrix select *ᵥ (ψ · r)) a = physicalCNOTAt select ψ a r := by
  unfold nativeCNOTAtMatrix
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

theorem nativeCNOTAtMatrix_unitary {v n : ℕ} (select : Fin 2 ↪ Fin n) :
    let U := nativeCNOTAtMatrix (v := v) select
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have h : (nativeCNOTAtMatrix (v := v) select)ᴴ * nativeCNOTAtMatrix select = 1 := by
    unfold nativeCNOTAtMatrix
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id,
      Matrix.conjTranspose_one, Matrix.one_mul]
  exact ⟨h, mul_eq_one_comm.mp h⟩

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestCNOT


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode CCZInjection
open scoped Matrix

private theorem cvqcPrivate6_cnotRow_selfInverse (g : Fin 14 × Fin 14) (h : g.1 ≠ g.2) (a : Physical) :
    cnotRow g (cnotRow g a) = a := by
  unfold cnotRow
  simp only [Function.update_self, Function.update_of_ne h, Function.update_idem]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

private theorem cvqcPrivate6_reverseCnotRows (xs : List (Fin 14 × Fin 14)) (hd : ∀ g ∈ xs, g.1 ≠ g.2)
    (a : Physical) :
    xs.reverse.foldl (fun p g => cnotRow g p) (xs.foldl (fun p g => cnotRow g p) a) = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun p hp => hd p (by simp [hp])), cvqcPrivate6_cnotRow_selfInverse g (hd g (by simp))]

/-- Reverse exactly the public synthesized decoder's 59 CNOTs to realize
the source's completed-generator encoder. -/
theorem encoderCnots_action (a : Physical) :
    decoderCnots.reverse.foldl (fun p g => cnotRow g p) a = a ᵥ* encoderMatrix := by
  have h := cvqcPrivate6_reverseCnotRows decoderCnots decoderCnots_distinct (a ᵥ* encoderMatrix)
  rw [decoderCnots_action, Matrix.vecMul_vecMul, encoder_mul_decoder, Matrix.vecMul_one] at h
  exact h

abbrev OuterCnot := {g : Fin 14 × Fin 14 // g.1 ≠ g.2}

/-- The executable decoder word, with distinct control/target witnesses. -/
def outerDecoderGates : List OuterCnot :=
  decoderCnots.attach.map (fun g => ⟨g.1,decoderCnots_distinct g.1 g.2⟩)

theorem outerDecoderGates_erase :
    outerDecoderGates.map Subtype.val = decoderCnots := by
  simp only [outerDecoderGates, List.map_map, Function.comp_def]
  exact List.attach_map_subtype_val decoderCnots

/-- The actual preparation runs the same distinct gates in reverse. -/
def outerEncoderGates : List OuterCnot := outerDecoderGates.reverse

/-- Literal chronological CNOT execution, addressed into any live register. -/
def runAddressedCnotCipher {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (ψ : RegisterBasis v n → Ref → ℂ) : RegisterBasis v n → Ref → ℂ :=
  gs.foldl (fun f g => physicalCNOTAt (address g) f) ψ

/-- Apply the exact verifier mask updates through the same CNOT sequence. -/
noncomputable def runAddressedCnotKeys {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (k : RegisterKeys v n) : RegisterKeys v n :=
  gs.foldl (fun f g => registerCNOTKeys (address g) f) k

noncomputable def runAddressedCnotLogical {Ref G : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (ψ : Qubits n → Ref → ℂ) : Qubits n → Ref → ℂ :=
  gs.foldl (fun f g => logicalCNOTAt (address g) f) ψ

private theorem cvqcPrivate6_cnotCipher_cons {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (g : G) (gs : List G) (ψ : RegisterBasis v n → Ref → ℂ) :
    runAddressedCnotCipher address (g :: gs) ψ =
      runAddressedCnotCipher address gs (physicalCNOTAt (address g) ψ) := rfl

private theorem cvqcPrivate6_cnotKeys_cons {G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (g : G) (gs : List G) (k : RegisterKeys v n) :
    runAddressedCnotKeys address (g :: gs) k =
      runAddressedCnotKeys address gs (registerCNOTKeys (address g) k) := rfl

private theorem cvqcPrivate6_cnotPlain_cons {Ref G : Type*} {n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (g : G) (gs : List G) (ψ : Qubits n → Ref → ℂ) :
    runAddressedCnotLogical address (g :: gs) ψ =
      runAddressedCnotLogical address gs (logicalCNOTAt (address g) ψ) := rfl

/-- Exact authenticated action of an addressed CNOT sequence, retaining
an arbitrary coherent reference and the ordered physical pad updates. -/
theorem runAddressedCnotCipher_factor {Ref G : Type*} {v n : ℕ} (address : G → Fin 2 ↪ Fin n)
    (gs : List G) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) :
    runAddressedCnotCipher address gs (encodeRegister v n π k ψ) =
      encodeRegister v n π (runAddressedCnotKeys address gs k) (runAddressedCnotLogical address gs ψ) := by
  induction gs generalizing k ψ with
  | nil => rfl
  | cons g gs ih =>
    have e : physicalCNOTAt (address g) (encodeRegister v n π k ψ) =
        encodeRegister v n π (registerCNOTKeys (address g) k) (logicalCNOTAt (address g) ψ) :=
      funext fun a => funext fun r => physicalCNOTAt_factor (address g) π k ψ a r
    rw [cvqcPrivate6_cnotCipher_cons, cvqcPrivate6_cnotKeys_cons, cvqcPrivate6_cnotPlain_cons, e]
    exact ih (registerCNOTKeys (address g) k) (logicalCNOTAt (address g) ψ)

private def cvqcPrivate6_outerCnotAddress (g : OuterCnot) : Fin 2 ↪ Fin 14 :=
  useAddressPair g.1.1 g.1.2 g.2

abbrev runOuterCnotCipher {Ref : Type*} {v : ℕ} :=
  runAddressedCnotCipher (Ref := Ref) (v := v) cvqcPrivate6_outerCnotAddress

noncomputable abbrev runOuterCnotKeys {v : ℕ} :=
  runAddressedCnotKeys (v := v) cvqcPrivate6_outerCnotAddress

noncomputable abbrev runOuterCnotLogical {Ref : Type*} :=
  runAddressedCnotLogical (Ref := Ref) cvqcPrivate6_outerCnotAddress

private theorem cvqcPrivate6_logicalCnot_binary {Ref : Type*} (g : OuterCnot) (ψ : Qubits 14 → Ref → ℂ)
    (a : Physical) (r : Ref) :
    logicalCNOTAt (useAddressPair g.1.1 g.1.2 g.2) ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 (cnotRow g.1 a)) r := by
  apply congrArg (fun x => ψ x r)
  funext i
  change Function.update (bitsEquiv 14 a) g.1.2
      (xor (bitsEquiv 14 a g.1.1) (bitsEquiv 14 a g.1.2)) i =
      bitsEquiv 14 (Function.update a g.1.2 (a g.1.2 + a g.1.1)) i
  by_cases h : i = g.1.2
  · subst i
    rw [Function.update_self]
    change xor (decide (a g.1.1 = 1)) (decide (a g.1.2 = 1)) =
        decide (Function.update a g.1.2 (a g.1.2 + a g.1.1) g.1.2 = 1)
    rw [Function.update_self]
    exact (by decide : ∀ x y : ZMod 2,
      xor (decide (x = 1)) (decide (y = 1)) = decide (y+x = 1)) _ _
  rw [Function.update_of_ne h]
  change decide (a i = 1) = decide (Function.update a g.1.2 (a g.1.2 + a g.1.1) i = 1)
  rw [Function.update_of_ne h]

private theorem cvqcPrivate6_logicalCnotWord_binary {Ref : Type*} (gs : List OuterCnot) (ψ : Qubits 14 → Ref → ℂ)
    (a : Physical) (r : Ref) :
    runOuterCnotLogical gs ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 ((gs.reverse.map Subtype.val).foldl (fun p g => cnotRow g p) a)) r := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change runOuterCnotLogical gs (logicalCNOTAt (useAddressPair g.1.1 g.1.2 g.2) ψ) (bitsEquiv 14 a) r = _
    rw [ih, cvqcPrivate6_logicalCnot_binary, List.reverse_cons, List.map_append, List.foldl_append]
    rfl

/-- The viewed amplitude of the actual gate word is the decoder's matrix
pullback, with orientation reversed from its forward computational label map. -/
theorem runOuterCnotLogical_decoder {Ref : Type*} (ψ : Qubits 14 → Ref → ℂ) (a : Physical) (r : Ref) :
    runOuterCnotLogical outerDecoderGates ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 (a ᵥ* encoderMatrix)) r := by
  rw [cvqcPrivate6_logicalCnotWord_binary, List.map_reverse, outerDecoderGates_erase, encoderCnots_action]

/-- The actual preparation CNOT sequence has the expected inverse pullback. -/
theorem runOuterCnotLogical_encoder {Ref : Type*} (ψ : Qubits 14 → Ref → ℂ) (a : Physical) (r : Ref) :
    runOuterCnotLogical outerEncoderGates ψ (bitsEquiv 14 a) r =
      ψ (bitsEquiv 14 (a ᵥ* decoderMatrix)) r := by
  rw [cvqcPrivate6_logicalCnotWord_binary, outerEncoderGates, List.reverse_reverse, outerDecoderGates_erase,
    decoderCnots_action]


private theorem cvqcPrivate6_sqrtEight_eq : (Real.sqrt 8 : ℝ) = (Real.sqrt 2) ^ 3 := by
  rw [show (8 : ℝ) = 2*2*2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2*2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- The source's five independent plus states and nine zero states, before
the 59-CNOT encoder, with the untouched reference still a separate factor. -/
noncomputable def outerInitialization {Ref : Type*} (η : Ref → ℂ) (a : Qubits 14) (r : Ref) : ℂ :=
  if decoderZeros ((bitsEquiv 14).symm a) = 0 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^5 * η r else 0

/-- The literal authenticated synthesis creates an honest outer encoding
from the prepared register, with the exact chronological CNOT keys. -/
theorem initializeOuterCipher {Ref : Type*} {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 14) (η : Ref → ℂ) :
    runOuterCnotCipher outerEncoderGates (encodeRegister v 14 π k (outerInitialization η)) =
      encodeRegister v 14 π (runOuterCnotKeys outerEncoderGates k)
        (fun a r => encodeOuterBlock
          (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 * η t) ((bitsEquiv 14).symm a) r) := by
  unfold runOuterCnotCipher runOuterCnotKeys
  rw [runAddressedCnotCipher_factor]
  congr 1
  funext a r
  obtain ⟨p,rfl⟩ := (bitsEquiv 14).surjective a
  rw [show runAddressedCnotLogical cvqcPrivate6_outerCnotAddress outerEncoderGates (outerInitialization η)
      (bitsEquiv 14 p) r = _ from runOuterCnotLogical_encoder (outerInitialization η) p r,
    Equiv.symm_apply_apply]
  have hp := decoderPullback_encodeOuterBlock
    (fun (_ : Logical) t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 * η t) (p ᵥ* decoderMatrix) r
  unfold decoderPullback at hp
  rw [Matrix.vecMul_vecMul, decoder_mul_encoder, Matrix.vecMul_one] at hp
  rw [hp]
  unfold outerInitialization
  have hCoeff : (((Real.sqrt 8)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^3 := by
    rw [cvqcPrivate6_sqrtEight_eq, ← inv_pow, Complex.ofReal_pow]
  rw [Equiv.symm_apply_apply, hCoeff]
  split <;> ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestOutput


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode
open scoped Matrix Classical

/-- One candidate is formed by the same logical coordinate across the three
decoded outer blocks. -/
def logicalColumn (p : Blocks Logical) (j : Fin 2) : Qubits 3 :=
  ![decide (p.1 j = 1), decide (p.2.1 j = 1), decide (p.2.2 j = 1)]

/-- The exact phase-state column before its last Hadamard. -/
noncomputable def phaseResourceColumn (b : Qubits 3) : ℝ :=
  (RealInstr.ccz 0 1 2).apply (fun _ => (Real.sqrt 2)⁻¹ ^ 3) b

private theorem cvqcPrivate7_sign_bitTriple (a b c : ZMod 2) :
    PauliBinary.sign (a*b*c) =
      (CCZInjection.sign (decide (a = 1) && decide (b = 1) && decide (c = 1)) : ℂ) := by
  let u := decide (a = 1) && decide (b = 1) && decide (c = 1)
  have h : a*b*c = 0 ↔ u = false := by dsimp [u]; decide +revert
  change PauliBinary.sign (a*b*c) = (CCZInjection.sign u : ℂ)
  cases hu : u
  · simp [PauliBinary.sign, CCZInjection.sign, h.mpr hu]
  · have hn : a*b*c ≠ 0 := fun hz => (by decide : true ≠ false) (hu.symm.trans (h.mp hz))
    simp [PauliBinary.sign, CCZInjection.sign, hn]

/-- The first and second decoded logical triples are separate CCZ phase
states. Any untouched reference amplitude remains a common factor. -/
theorem honestLogicalColumns {Ref : Type*} (η : Ref → ℂ) (l : Blocks Logical) (r : Ref) :
    PauliBinary.sign (parity l.1 l.2.1 l.2.2) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η r) =
      (phaseResourceColumn (logicalColumn l 0) : ℂ) *
        (phaseResourceColumn (logicalColumn l 1) : ℂ) * η r := by
  have h (j : Fin 2) :
      (phaseResourceColumn (logicalColumn l j) : ℂ) =
        PauliBinary.sign (l.1 j * l.2.1 j * l.2.2 j) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 := by
    rw [cvqcPrivate7_sign_bitTriple]
    change ((if _ then -((Real.sqrt 2)⁻¹ ^ 3) else (Real.sqrt 2)⁻¹ ^ 3 : ℝ) : ℂ) = _
    cases hd : decide (l.1 j = 1) && decide (l.2.1 j = 1) && decide (l.2.2 j = 1) <;>
      simp [CCZInjection.sign, hd, logicalColumn]
  rw [h 0, h 1, parity, Fin.sum_univ_two, PauliBinary.sign_add]
  ring

private def cvqcPrivate7_allBlocks {A B : Type*} (f : A → B) (p : Blocks A) : Blocks B :=
  (f p.1, f p.2.1, f p.2.2)

/-- Honest transversal application followed by the checked literal CNOT
decoder leaves its independent ancillas and the two expected candidates. -/
theorem honestDecodedPhaseColumns {Ref : Type*} (η : Ref → ℂ) (p : Blocks Physical) (r : Ref) :
    let x := cvqcPrivate7_allBlocks (· ᵥ* encoderMatrix) p
    let l := cvqcPrivate7_allBlocks decoderLogicals p
    PauliBinary.sign (parity x.1 x.2.1 x.2.2) *
        encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) x r =
      if cvqcPrivate7_allBlocks decoderZeros p = 0 then
        ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
          ((phaseResourceColumn (logicalColumn l 0) : ℂ) *
           (phaseResourceColumn (logicalColumn l 1) : ℂ) * η r)
      else 0 := by
  have h := decodeAfterTransversalCCZ
    (fun (_ : Blocks Logical) t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η t) p r
  dsimp only
  calc
    _ = if cvqcPrivate7_allBlocks decoderZeros p = 0 then
          ((((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3) *
            (PauliBinary.sign (parity (cvqcPrivate7_allBlocks decoderLogicals p).1
              (cvqcPrivate7_allBlocks decoderLogicals p).2.1 (cvqcPrivate7_allBlocks decoderLogicals p).2.2) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 6 * η r))
        else 0 := h
    _ = _ := by rw [honestLogicalColumns]

/-- The literal final Hadamard on the target of a decoded candidate produces
the magic state consumed by the verified injection circuit. -/
theorem phaseResourceColumn_finalH (b : Qubits 3) :
    logicalHadamardAt 2 (fun x (_ : Unit) => (phaseResourceColumn x : ℂ)) b () =
      (CCZInjection.magicState (b 0,b 1,b 2) : ℂ) := by
  have h := logicalInstruction_real (.h (2 : Fin 3)) (fun x (_ : Unit) => phaseResourceColumn x) b ()
  change logicalHadamardAt 2 (fun x (_ : Unit) => (phaseResourceColumn x : ℂ)) b () =
    (((RealInstr.h (2 : Fin 3)).apply phaseResourceColumn b : ℝ) : ℂ) at h
  rw [h]
  exact congrArg (fun s : ℝ => (s : ℂ))
    (congrFun CCZInjection.magicState_eq_realCircuit b).symm

/-- Applying the two final Hadamards to the decoded columns factors as the
tensor product of two correct injection states, with arbitrary reference. -/
theorem honestCandidateMagicPair {Ref : Type*} (η : Ref → ℂ) (b₀ b₁ : Qubits 3) (r : Ref) :
    (∑ c₀ : Bool, ∑ c₁ : Bool,
      hadamard (b₀ 2) c₀ * hadamard (b₁ 2) c₁ *
      ((phaseResourceColumn (Function.update b₀ 2 c₀) : ℂ) *
       (phaseResourceColumn (Function.update b₁ 2 c₁) : ℂ) * η r)) =
     (CCZInjection.magicState (b₀ 0,b₀ 1,b₀ 2) : ℂ) *
       (CCZInjection.magicState (b₁ 0,b₁ 1,b₁ 2) : ℂ) * η r := by
  rw [← phaseResourceColumn_finalH b₀, ← phaseResourceColumn_finalH b₁]
  simp only [logicalHadamardAt, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c₀ _ => Finset.sum_congr rfl (fun c₁ _ => ?_))
  ring


/-- The exact injection resource has unit weight. -/
theorem magicColumn_weight :
    (∑ b : Qubits 3, ‖(CCZInjection.magicState (b 0,b 1,b 2) : ℂ)‖ ^ 2) = 1 := by
  change (∑ b : Qubits 3, ‖(CCZInjection.magicState (CCZInjection.wireBasis b) : ℂ)‖ ^ 2) = 1
  rw [← Equiv.sum_comp CCZInjection.wireBasis.symm]
  simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num [CCZInjection.magicState]

end QSampVerif.TriorthogonalCCZ

namespace QSampVerif.TrapCode

open QAlgorithms

/-- Summing over all physical words preserves the total encoding norm, with
each strict rejection contributing zero. -/
theorem encodeRegister_total_weight {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (r : Ref) :
    (∑ a, ‖encodeRegister v n π k ψ a r‖ ^ 2) = ∑ b, ‖ψ b r‖ ^ 2 := by
  classical
  let w (a : RegisterBasis v n) := ‖encodeRegister v n π k ψ a r‖ ^ 2
  calc
    _ = ∑ a : RegisterBasis v n, ∑ b : Qubits n,
        if decodeRegisterZ v n π k a = some b then w a else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      cases hD : decodeRegisterZ v n π k a with
      | none => simp [hD, w, encodeRegister_decodeZ_factor]
      | some b => simp [w]
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun b _ => encodeRegister_decodeZ_weight v n π k ψ b r)

end QSampVerif.TrapCode

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode

/-- A decoded ideal candidate, authenticated under its own surviving keys. -/
noncomputable def authenticatedMagicColumn {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 3) (a : RegisterBasis v 3) : ℂ :=
  encodeRegister v 3 π k (fun b (_ : Unit) => (CCZInjection.magicState (b 0,b 1,b 2) : ℂ)) a ()

theorem authenticatedMagicColumn_weight {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 3) : (∑ a, ‖authenticatedMagicColumn π k a‖ ^ 2) = 1 := by
  unfold authenticatedMagicColumn
  exact (encodeRegister_total_weight v 3 π k _ ()).trans magicColumn_weight

/-- Discard the second physical ciphertext candidate while preserving the
complete ket-bra coordinates of the first candidate and reference. -/
theorem discardSecondMagicCandidate {Ref : Type*} {v : ℕ}
    (π : Equiv.Perm (Positions v)) (k₀ k₁ : RegisterKeys v 3) (η : Ref → ℂ)
    (a a' : RegisterBasis v 3) (r s : Ref) :
    (∑ d : RegisterBasis v 3,
      (authenticatedMagicColumn π k₀ a * authenticatedMagicColumn π k₁ d * η r) *
        star (authenticatedMagicColumn π k₀ a' * authenticatedMagicColumn π k₁ d * η s)) =
      (authenticatedMagicColumn π k₀ a * η r) * star (authenticatedMagicColumn π k₀ a' * η s) := by
  let F := authenticatedMagicColumn π k₁
  let C := (authenticatedMagicColumn π k₀ a * η r) *
    star (authenticatedMagicColumn π k₀ a' * η s)
  have h (d : RegisterBasis v 3) : F d * star (F d) = ((‖F d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  have h1 : (∑ d, F d * star (F d)) = 1 := by
    simp only [h, ← Complex.ofReal_sum]
    exact congrArg (fun x : ℝ => (x : ℂ)) (authenticatedMagicColumn_weight π k₁)
  calc
    _ = ∑ d, C * (F d * star (F d)) := by
      apply Finset.sum_congr rfl
      intro d _
      simp only [C, F, star_mul]
      ring
    _ = C := by rw [← Finset.mul_sum, h1, mul_one]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZRegisterPadTransport


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary
open scoped Matrix

private noncomputable def cvqcPrivate8_packetPhase {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

/-- Apply the separately tracked Pauli pads to arbitrary jointly loaded
packets, including inputs outside every authentication code space. -/
noncomputable def applyPacketPads {Packet Ref : Type*} [Fintype Packet] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : Packet → Pad (Positions v))
    (ψ : (Packet → Report v) → Ref → ℂ) (a : Packet → Report v) (r : Ref) : ℂ :=
  (∏ j, cvqcPrivate8_packetPhase (keys j) (a j)) * ψ (fun j => rawZIndex π (keys j) (a j)) r

noncomputable abbrev applyRegisterPads {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  applyPacketPads π keys ψ a r

/-- Physical routing simply permutes the packet pad table. Arbitrary future
resources and prover workspace are carried through in the reference state. -/
theorem applyPacketPads_relabel {I J Ref : Type*} [Fintype I] [Fintype J] {v : ℕ}
    (e : I ≃ J) (π : Equiv.Perm (Positions v)) (keys : J → Pad (Positions v))
    (ψ : (J → Report v) → Ref → ℂ) (a : J → Report v) (r : Ref) :
    applyPacketPads π (keys ∘ e) (fun x => ψ (x ∘ e.symm)) (a ∘ e) r =
      applyPacketPads π keys ψ a r := by
  let phase (j : J) := cvqcPrivate8_packetPhase (keys j) (a j)
  change (∏ j : I, phase (e j)) *
      ψ ((fun i : I => rawZIndex π (keys (e i)) (a (e i))) ∘ e.symm) r =
    (∏ j : J, phase j) * ψ (fun j => rawZIndex π (keys j) (a j)) r
  rw [Equiv.prod_comp e phase]
  have h : (fun i : I => rawZIndex π (keys (e i)) (a (e i))) ∘ e.symm =
      fun j : J => rawZIndex π (keys j) (a j) := by
    funext j
    simp
  rw [h]

private theorem cvqcPrivate8_cipherBasis_eq_phase_times_clear (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (bit : Bool) (a : Report v) :
    cipherBasis v π k bit a = cvqcPrivate8_packetPhase k a *
      cipherBasis v (Equiv.refl _) ⟨0,0⟩ bit (rawZIndex π k a) := by
  simp only [cipherBasis, encrypt, cvqcPrivate8_packetPhase, rawZIndex, zero_dotProduct,
    PauliBinary.sign_zero, add_zero, Equiv.coe_refl, Function.comp_id, one_mul]

/-- The arbitrary-state pad transport acts as the usual authenticated
encryption when its input is an unpadded encoded physical register. -/
theorem applyRegisterPads_encodeRegister {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    applyRegisterPads π keys (encodeRegister v n (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ) a r =
      encodeRegister v n π keys ψ a r := by
  unfold applyRegisterPads applyPacketPads encodeRegister
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [cvqcPrivate8_cipherBasis_eq_phase_times_clear v π, Finset.prod_mul_distrib, mul_assoc]

private abbrev cvqcPrivate8_OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) := {i : Fin n // i ∉ Set.range select}

private noncomputable def cvqcPrivate8_complementPadAmplitude {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a b : Report v)
    (r : (cvqcPrivate8_OffControl select → Report v) × Ref) : ℂ :=
  (∏ j : cvqcPrivate8_OffControl select, cvqcPrivate8_packetPhase (keys j.1) (r.1 j)) *
    ψ ((selectedRegister select (Report v)).symm (![a,b],fun j =>
      rawZIndex π (keys j.1) (r.1 j))) r.2

private theorem cvqcPrivate8_applyRegisterPads_pair {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (ψ : RegisterBasis v n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    applyRegisterPads π keys ψ a r = encryptPair π (keys (select 0)) (keys (select 1))
      (cvqcPrivate8_complementPadAmplitude select π keys ψ) (a (select 0)) (a (select 1)) ((fun j => a j.1),r) := by
  unfold applyRegisterPads applyPacketPads encryptPair cvqcPrivate8_complementPadAmplitude
  rw [← Equiv.prod_comp (selectedBankSplit select), Fintype.prod_sum_type]
  simp only [selectedBankSplit_chosen, selectedBankSplit_remaining, Fin.prod_univ_two, cvqcPrivate8_packetPhase,
    PauliBinary.sign_add, mul_assoc]
  have hParts : (fun j => rawZIndex π (keys j) (a j)) =
      (selectedRegister select (Report v)).symm
        (![rawZIndex π (keys (select 0)) (a (select 0)),rawZIndex π (keys (select 1)) (a (select 1))],
          fun j => rawZIndex π (keys j.1) (a j.1)) := by
    apply (selectedRegister select (Report v)).injective
    refine Prod.ext ?_ ?_
    · funext i
      simp only [selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply]
      fin_cases i <;> rfl
    · simp only [selectedRegister_apply_unused, Equiv.apply_symm_apply]
  rw [hParts]

private theorem cvqcPrivate8_complementPadAmplitude_cnot {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (ψ : RegisterBasis v n → Ref → ℂ) :
    cvqcPrivate8_complementPadAmplitude select π (registerCNOTKeys select keys) (physicalCNOTAt select ψ) =
      cnot (cvqcPrivate8_complementPadAmplitude select π keys ψ) := by
  funext a b r
  have keyAway (j : cvqcPrivate8_OffControl select) : registerCNOTKeys select keys j.1 = keys j.1 := by
    simp [registerCNOTKeys]
  simp only [cvqcPrivate8_complementPadAmplitude, physicalCNOTAt, cnot, keyAway]
  congr 1
  apply congrArg (fun x => ψ x r.2)
  apply (selectedRegister select (Report v)).injective
  refine Prod.ext ?_ ?_
  · funext i
    simp only [selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply]
    fin_cases i
    · simp
    · simp
  · funext j
    have hne : j.1 ≠ select 1 := fun h => j.2 ⟨1,h.symm⟩
    simp [Function.update_of_ne hne]

/-- The literal physical CNOT transports the full-register pad according to
the same verifier update even on a malformed input or entangled reference. -/
theorem physicalCNOTAt_applyRegisterPads {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n) (ψ : RegisterBasis v n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalCNOTAt select (applyRegisterPads π keys ψ) a r =
      applyRegisterPads π (registerCNOTKeys select keys) (physicalCNOTAt select ψ) a r := by
  have neq : select (0 : Fin 2) ≠ select 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (select.injective h)
  let x := Function.update a (select 1) (a (select 1) + a (select 0))
  change applyRegisterPads π keys ψ x r = _
  rw [cvqcPrivate8_applyRegisterPads_pair select, cvqcPrivate8_applyRegisterPads_pair select, cvqcPrivate8_complementPadAmplitude_cnot]
  have hS : (fun j : cvqcPrivate8_OffControl select => x j.1) = (fun j => a j.1) := by
    funext j
    exact Function.update_of_ne (fun h => j.2 ⟨1,h.symm⟩) _ _
  simp only [hS, x, Function.update_of_ne neq, Function.update_self]
  have hKey0 : registerCNOTKeys select keys (select 0) =
      (cnotPadUpdate (keys (select 0)) (keys (select 1))).1 := by simp [registerCNOTKeys]
  have hKey1 : registerCNOTKeys select keys (select 1) =
      (cnotPadUpdate (keys (select 0)) (keys (select 1))).2 := by simp [registerCNOTKeys]
  rw [hKey0, hKey1]
  exact cnot_encryptPair π (keys (select 0)) (keys (select 1)) (cvqcPrivate8_complementPadAmplitude select π keys ψ)
    (a (select 0)) (a (select 1)) ((fun j => a j.1),r)


end QSampVerif.TrapCode

namespace QSampVerif.CCZInjection

open TrapCode

/-- Each transversal CNOT preceding a loaded cut pushes exactly the virtual
verifier key update through an arbitrary physical state. -/
theorem nativeUseCNOTAt_applyRegisterPads {Ref : Type*} {v n : ℕ}
    (hn : n ≤ 6) (i j : Fin n) (h : i ≠ j)
    (π : Equiv.Perm (Positions v)) (keys : NativeUseKeys v)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) :
    let select := useAddressPair i j h
    let after := useCNOTKeys (Fin.castLE hn i) (Fin.castLE hn j) (fun e => h (Fin.ext (congrArg (fun j : Fin 6 => j.val) e))) keys
    physicalCNOTAt select (applyRegisterPads π (activeUseKeys hn keys) ψ) a r =
      applyRegisterPads π (activeUseKeys hn after) (physicalCNOTAt select ψ) a r := by
  dsimp only
  rw [activeUseKeys_cnot]
  exact physicalCNOTAt_applyRegisterPads (useAddressPair i j h) π (activeUseKeys hn keys) ψ a r

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeControlledPauliHistory


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Matrix Classical

/-- The actual controlled invocation with a fixed post-CNOT physical Pauli
history across its two Bell layers. The original verifier report is kept
and only the physical amplitude is evaluated at the translated word. -/
noncomputable def attackedNativeControlledCNOTAt {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (inState : RegisterBasis v n → Ref → ℂ)
    (raw : Fin 8 → BellRecord v) (down : Fin 2 → Report v) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (e i).x) * PauliBinary.sign ((f i).z ⬝ᵥ ((raw i).2 + (f i).x))) *
    physicalControlledCNOTAt select split tr π p q output c inState (shiftBellFaultReports e f raw) down a r

/-- The attacked native amplitude is exactly the physical transversal CNOT and
X/Z read of its own resource packet product, even on malformed input packets. -/
theorem attackedNativeControlledCNOTAt_eq_physicalPackets {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (inState : RegisterBasis v n → Ref → ℂ)
    (raw : Fin 8 → BellRecord v) (down : Fin 2 → Report v) (a : RegisterBasis v n) (r : Ref) :
    attackedNativeControlledCNOTAt select split tr π p q e f output c inState raw down a r =
      attackedPhysicalBellPackets v 8 e f (fun u (t : (Fin 4 → Report v) × Ref) =>
        let packet := packetData (fun i => (u i).1) (fun i => (u i).2)
        inState ((selectedRegister select (Report v)).symm
          (packet ∘ controlledInputSites split tr, fun j => a j.1)) t.2 *
          controlledResourceCipher split tr π p q output c (fun i => packet i.1) t.1)
        raw (joinCipherTracks tr (a ∘ select) down,r) := by
  rw [attackedPhysicalBellPackets_shiftReports]
  rfl

/-- Every actual raw and lower-track result of the controlled-gadget Pauli term
matches the checked encoded logical Bell packet formula with the same fault. -/
theorem attackedNativeControlledCNOTAt_eq_attackedBellPairs {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    attackedNativeControlledCNOTAt select split tr π p q e f output c (encodeRegister v n π k ψ) raw down a r =
      attackedBellPairs v 8 π p q e f (controlledBellInput split tr π output c bundleCNOT
        (fun z t => focusSelectedRegister select π k ψ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z))
        raw (joinCipherTracks tr (a ∘ select) down,(fun j => a j.1,r)) := by
  unfold attackedNativeControlledCNOTAt
  rw [physicalControlledCNOTAt_eq_measure select split tr π k p q output c hkeys,
    attackedBellPairs_shiftReports]

private abbrev cvqcPrivate9_Spectators {n : ℕ} (select : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range select}

/-- Obtain the actual two consumed data keys from their addressed Bell packet
slots while retaining every live spectator key. -/
noncomputable def controlledNativeInputKeys {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (p q : Fin 8 → Pad (Positions v)) (other : cvqcPrivate9_Spectators select → Pad (Positions v)) : RegisterKeys v n :=
  (selectedRegister select (Pad (Positions v))).symm
    (packetData p q ∘ controlledInputSites split tr, other)

private theorem cvqcPrivate9_controlledNativeInputKeys_used {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (p q : Fin 8 → Pad (Positions v)) (other : cvqcPrivate9_Spectators select → Pad (Positions v)) :
    packetData p q ∘ controlledInputSites split tr = controlledNativeInputKeys select split tr p q other ∘ select := by
  funext i
  exact (selectedRegister_symm_used select _ _ i).symm

/-- The actual spectator encoding is independent of the two selected input pads. -/
noncomputable def controlledNativeFocusedState {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (other : cvqcPrivate9_Spectators select → Pad (Positions v))
    (ψ : Qubits n → Ref → ℂ) : BinaryWord (Fin 2) → ((cvqcPrivate9_Spectators select → Report v) × Ref) → ℂ :=
  fun z => focusSelectedRegister select π
    ((selectedRegister select (Pad (Positions v))).symm (fun _ => ⟨0,0⟩, other)) ψ (bitsEquiv 2 z)

private theorem cvqcPrivate9_focusSelectedRegister_controlledNativeInputKeys {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (other : cvqcPrivate9_Spectators select → Pad (Positions v)) (ψ : Qubits n → Ref → ℂ) :
    (fun z => focusSelectedRegister select π (controlledNativeInputKeys select split tr p q other)
      ψ (bitsEquiv 2 z)) = controlledNativeFocusedState select π other ψ := by
  funext z s
  simp only [controlledNativeFocusedState, controlledNativeInputKeys, focusSelectedRegister,
    selectedRegister_symm_unused]

/-- In the literal controlled invocation, hold the live and lower endpoint
keys fixed and average only the consumed physical packet keys. -/
noncomputable def controlledNativeRawDensity {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (other : cvqcPrivate9_Spectators select → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (ψ : Qubits n → Ref → ℂ)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (a a' : RegisterBasis v n) (down down' : Fin 2 → Report v) (r s : Ref) : ℂ :=
  (Fintype.card (BellPads v 8) : ℂ)⁻¹ * ∑ P : BellPads v 8,
    let K := bellPads v 8 P
    let p j := (K j).1
    let q j := (K j).2
    let k := controlledNativeInputKeys select split tr p q other
    let F := attackedNativeControlledCNOTAt select split tr π p q e f output c
      (encodeRegister v n π k ψ) raw
    if decodeBellPairs v 8 π p q raw = some b then F down a r * star (F down' a' s) else 0

/-- The original controlled-CNOT report average removes each fixed low-weight
physical history or rejects. Both output tracks and all spectator coherences
are still present for a joint ciphertext residual. -/
theorem controlledNativeRawDensity_lowWeight {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (other : cvqcPrivate9_Spectators select → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (ψ : Qubits n → Ref → ℂ)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (a a' : RegisterBasis v n) (down down' : Fin 2 → Report v) (r s : Ref)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (f j)).card < 3 ^ v) :
    controlledNativeRawDensity select split tr π other output c ψ e f raw b a a' down down' r s =
      if bellPairHistoryPasses v 8 π e f then
        let I := layerReports tr (splitLayerLabels split b).1
        let J := layerReports tr (splitLayerLabels split b).2
        let k' := updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c I J)
        let φ := idealControlledGadget c bundleCNOT (controlledNativeFocusedState select π other ψ)
          (fun z _ => cnotLowerTrack z)
        let σ := plusTrapScale (Fin 2) ^ 8
        (Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ * ((σ * star σ) *
          (encodeTracks tr v π k' φ (joinCipherTracks tr (a ∘ select) down) ((fun j => a j.1),r) *
            star (encodeTracks tr v π k' φ (joinCipherTracks tr (a' ∘ select) down') ((fun j => a' j.1),s))))
      else 0 := by
  let φ := controlledNativeFocusedState select π other ψ
  have hPhysical (p q : Fin 8 → Pad (Positions v)) (a : RegisterBasis v n)
      (down : Fin 2 → Report v) (r : Ref) :
      attackedNativeControlledCNOTAt select split tr π p q e f output c
        (encodeRegister v n π (controlledNativeInputKeys select split tr p q other) ψ) raw down a r =
      attackedBellPairs v 8 π p q e f (controlledBellInput split tr π output c bundleCNOT
        φ (fun z _ => cnotLowerTrack z)) raw (joinCipherTracks tr (a ∘ select) down,((fun j => a j.1),r)) := by
    rw [attackedNativeControlledCNOTAt_eq_attackedBellPairs select split tr π
        (controlledNativeInputKeys select split tr p q other) p q e f output c
        (cvqcPrivate9_controlledNativeInputKeys_used select split tr p q other),
      cvqcPrivate9_focusSelectedRegister_controlledNativeInputKeys]
  simp only [controlledNativeRawDensity, hPhysical]
  exact controlledGadgetRawDensity_eq split tr π output c bundleCNOT cnotFrameUpdate
    (fun _ => 1) (fun p ψ a t => by simpa only [one_mul] using bundleCNOT_frame p ψ a t)
    (fun _ => by simp) φ (fun z _ => cnotLowerTrack z) e f he hf raw b
      (joinCipherTracks tr (a ∘ select) down,((fun j => a j.1),r))
      (joinCipherTracks tr (a' ∘ select) down',((fun j => a' j.1),s))

/-- The unused controlled-gadget output is a normalized encrypted copy of
its fixed zero track under the actual updated lower keys. -/
noncomputable def encodedCNOTLowerTrack (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : Fin 4 → Pad (Positions v)) (down : Fin 2 → Report v) : ℂ :=
  encodeSingleTrack v π (trackKeys tr key true) (fun z (_ : Unit) => cnotLowerTrack z) down ()

theorem encodedCNOTLowerTrack_weight (v : ℕ) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : Fin 4 → Pad (Positions v)) :
    (∑ down, star (encodedCNOTLowerTrack v tr π key down) * encodedCNOTLowerTrack v tr π key down) = 1 := by
  simp only [mul_comm (star _), encodedCNOTLowerTrack, encodeSingleTrack_weight, cnotLowerTrack,
    apply_ite (star : ℂ → ℂ), star_zero, star_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem encodeTracks_controlledCNOT_lower {Ref : Type*} {v : ℕ} (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : BinaryWord (Fin 2) → Ref → ℂ) (up down : Fin 2 → Report v) (r : Ref) :
    encodeTracks tr v π key (idealControlledGadget c bundleCNOT ψ (fun z _ => cnotLowerTrack z))
        (joinCipherTracks tr up down) r =
      encodeSingleTrack v π (trackKeys tr key false) (if c then trackGate bundleCNOT ψ else ψ) up r *
        encodedCNOTLowerTrack v tr π key down := by
  cases c <;> simp only [idealControlledGadget, controlledCNOT_keepsLower, Bool.false_eq_true,
    if_false, if_true, encodeTracks_tensor, encodedCNOTLowerTrack] <;> rfl

/-- Complete low-weight native controlled output. Its upper register has the
literal verifier keys and logical gate. Its independent lower packet remains
available, including off-diagonal entries, for any later ciphertext action. -/
theorem controlledNativeRawDensity_lowWeight_register {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (key : RegisterKeys v n)
    (output : Fin 4 → Pad (Positions v)) (c : Bool) (ψ : Qubits n → Ref → ℂ)
    (e f : Fin 8 → Pad (Positions v)) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (a a' : RegisterBasis v n) (down down' : Fin 2 → Report v) (r s : Ref)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (e j)).card < 3 ^ v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (f j)).card < 3 ^ v) :
    controlledNativeRawDensity select split tr π (fun j => key j.1) output c ψ e f raw b a a' down down' r s =
      if bellPairHistoryPasses v 8 π e f then
        let I := layerReports tr (splitLayerLabels split b).1
        let J := layerReports tr (splitLayerLabels split b).2
        let k' := updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c I J)
        let L := encodedCNOTLowerTrack v tr π k'
        let U := encodeRegister v n π (controlledRegisterKeys select split tr π key output c b)
          (if c then logicalCNOTAt select ψ else ψ)
        let σ := plusTrapScale (Fin 2) ^ 8
        (Fintype.card (Fin 8 → BellRecord v) : ℂ)⁻¹ *
          ((σ * star σ) * ((U a r * L down) * star (U a' s * L down')))
      else 0 := by
  rw [controlledNativeRawDensity_lowWeight select split tr π _ output c ψ e f raw b a a' down down' r s he hf]
  by_cases h : bellPairHistoryPasses v 8 π e f
  · rw [if_pos h, if_pos h]
    have hFocus : controlledNativeFocusedState select π (fun j => key j.1) ψ =
        fun z => focusSelectedRegister select π key ψ (bitsEquiv 2 z) := by
      funext z t
      simp only [controlledNativeFocusedState, focusSelectedRegister, selectedRegister_symm_unused]
    simp only [encodeTracks_controlledCNOT_lower, hFocus, controlledCNOT_upper_eq_register]
  · rw [if_neg h, if_neg h]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeControlledTwirl


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate10_OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range select}
private abbrev cvqcPrivate10_CipherBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref
private abbrev cvqcPrivate10_ControlledBasis (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n) (Ref : Type*) :=
  (Fin 4 → Report v) × ((cvqcPrivate10_OffControl select → Report v) × Ref)

private noncomputable def cvqcPrivate10_packetPadPhase {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

private theorem cvqcPrivate10_cipherBasis_separatePad (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (b : Bool) (x : Report v) :
    cipherBasis v π p b x = cvqcPrivate10_packetPadPhase p x *
      cipherBasis v (Equiv.refl _) ⟨0,0⟩ b (rawZIndex π p x) := by
  simp only [cipherBasis, encrypt, cvqcPrivate10_packetPadPhase, rawZIndex, zero_dotProduct,
    PauliBinary.sign_zero, add_zero, Equiv.coe_refl, Function.comp_id, one_mul]

/-- The initialized controlled resource before pads on its measured packets.
The lower and upper live endpoint keys are already part of the state. -/
noncomputable def controlledResourceBeforePads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v) (out : Fin 4 → Report v) : ℂ :=
  ∑ z, (∏ i : BellResourceSite (controlledInputSites split tr),
    cipherBasis v (Equiv.refl _) ⟨0,0⟩ (z i) (a i)) * selectedCNOTResource split tr π output c z out

private theorem cvqcPrivate10_controlledResourceCipher_separatePads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v) (out : Fin 4 → Report v) :
    controlledResourceCipher split tr π p q output c a out =
      (∏ i : BellResourceSite (controlledInputSites split tr), cvqcPrivate10_packetPadPhase (packetData p q i.1) (a i)) *
        controlledResourceBeforePads split tr π output c (fun i => rawZIndex π (packetData p q i.1) (a i)) out := by
  unfold controlledResourceCipher controlledResourceBeforePads
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [cvqcPrivate10_cipherBasis_separatePad v π, Finset.prod_mul_distrib, mul_assoc]

private theorem cvqcPrivate10_controlled_packetPhases_split {v : ℕ}
    (slots : Fin 2 ↪ Fin 8 × Bool) (p q : Fin 8 → Pad (Positions v)) (w : Fin 8 → BellRecord v) :
    let k := packetData p q
    let a := packetData (fun i => (w i).1) (fun i => (w i).2)
    (∏ i, PauliBinary.sign ((p i).z ⬝ᵥ ((w i).1 + (p i).x) + (q i).z ⬝ᵥ ((w i).2 + (q i).x))) =
      (∏ j, cvqcPrivate10_packetPadPhase (k (slots j)) (a (slots j))) *
        (∏ j : BellResourceSite slots, cvqcPrivate10_packetPadPhase (k j.1) (a j.1)) := by
  dsimp only
  let h (j : Fin 8 × Bool) := cvqcPrivate10_packetPadPhase (packetData p q j)
    (packetData (fun i => (w i).1) (fun i => (w i).2) j)
  let E : Fin 2 ⊕ BellResourceSite slots ≃ Fin 8 × Bool :=
    ((Equiv.ofInjective slots slots.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ Set.range slots)
  have hPairs : (∏ j, h j) = ∏ i, PauliBinary.sign
      ((p i).z ⬝ᵥ ((w i).1 + (p i).x) + (q i).z ⬝ᵥ ((w i).2 + (q i).x)) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    rw [Fintype.prod_bool, PauliBinary.sign_add]
    exact mul_comm _ _
  rw [← hPairs, ← Equiv.prod_comp E h, Fintype.prod_sum_type]
  rfl

/-- Put the two addressed incoming ciphertext packets in their physical Bell
slots, followed by the actual prepared auxiliary resource. -/
noncomputable def nativeControlledPreparation {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool) (Ref : Type*) :
    Matrix ((Fin 8 → BellRecord v) × cvqcPrivate10_ControlledBasis v select Ref) (cvqcPrivate10_CipherBasis v n Ref) ℂ :=
  Matrix.of fun row col =>
    let packet := packetData (fun i => (row.1 i).1) (fun i => (row.1 i).2)
    if col = ((selectedRegister select (Report v)).symm
        (packet ∘ controlledInputSites split tr,row.2.2.1),row.2.2.2) then
      controlledResourceBeforePads split tr π output c (fun i => packet i.1) row.2.1
    else 0

theorem nativeControlledPreparation_apply {Ref : Type*} [Fintype Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ) (w : Fin 8 → BellRecord v) (s : cvqcPrivate10_ControlledBasis v select Ref) :
    (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => ψ j.1 j.2)) (w,s) =
      let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
      ψ ((selectedRegister select (Report v)).symm
        (packet ∘ controlledInputSites split tr,s.2.1)) s.2.2 *
        controlledResourceBeforePads split tr π output c (fun i => packet i.1) s.1 := by
  simp only [nativeControlledPreparation, Matrix.of_apply, Matrix.mulVec, dotProduct, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_comm _ _

/-- Pad only the two addressed incoming data packets of this controlled cut. -/
noncomputable def padControlledInput {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (key : Fin 2 → Pad (Positions v))
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  (∏ j, cvqcPrivate10_packetPadPhase (key j) (a (select j))) *
    ψ ((selectedRegister select (Report v)).symm
      ((fun j => rawZIndex π (key j) (a (select j))),fun j => a j.1)) r

/-- Putting the original measured pads on the compiled cut yields precisely
the loaded native controlled gadget, even on arbitrary ciphertext inputs. -/
theorem nativeControlledPreparation_withPads {Ref : Type*} [Fintype Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ) (w : Fin 8 → BellRecord v) (s : cvqcPrivate10_ControlledBasis v select Ref) :
    encryptBellPackets v 8 π p q (fun u t =>
      (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => ψ j.1 j.2)) (u,t)) w s =
      let slots := controlledInputSites split tr
      let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
      padControlledInput select π (packetData p q ∘ slots) ψ
        ((selectedRegister select (Report v)).symm (packet ∘ slots,s.2.1)) s.2.2 *
        controlledResourceCipher split tr π p q output c (fun j => packet j.1) s.1 := by
  dsimp only
  let slots := controlledInputSites split tr
  let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
  have hUnpad (i : Fin 8 × Bool) :
      packetData (fun j => rawZIndex π (p j) (w j).1) (fun j => rawZIndex π (q j) (w j).2) i =
        rawZIndex π (packetData p q i) (packet i) := by
    rcases i with ⟨j,b⟩
    cases b <;> rfl
  dsimp only [encryptBellPackets]
  rw [cvqcPrivate10_controlled_packetPhases_split slots p q w, nativeControlledPreparation_apply,
    cvqcPrivate10_controlledResourceCipher_separatePads]
  have hUnpadFun : packetData (fun j => rawZIndex π (p j) (w j).1)
      (fun j => rawZIndex π (q j) (w j).2) = fun i => rawZIndex π (packetData p q i) (packet i) :=
    funext hUnpad
  rw [hUnpadFun]
  simp only [padControlledInput, selectedRegister_symm_used, selectedRegister_symm_unused,
    Function.comp_def, slots, packet]
  ring

/-- Restore the actual selected output addresses and leave the original
spectators in their same register coordinates. -/
noncomputable def controlledOutputRegister {Ref : Type*} {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (tr : Fin 4 ≃ Bool × Fin 2)
    (s : cvqcPrivate10_ControlledBasis v select Ref) : RegisterBasis v n :=
  (selectedRegister select (Report v)).symm ((fun j => s.1 (tr.symm (false,j))),s.2.1)

/-- Keep all lower-track values as a physical coordinate of the result. -/
def controlledOutputLower {Ref : Type*} {v n : ℕ} {select : Fin 2 ↪ Fin n}
    (tr : Fin 4 ≃ Bool × Fin 2) (s : cvqcPrivate10_ControlledBasis v select Ref) : Fin 2 → Report v :=
  fun j => s.1 (tr.symm (true,j))

private theorem cvqcPrivate10_controlledOutputTracks {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (s : cvqcPrivate10_ControlledBasis v select Ref) :
    joinCipherTracks tr (controlledOutputRegister select tr s ∘ select) (controlledOutputLower tr s) = s.1 := by
  funext j
  unfold joinCipherTracks controlledOutputLower controlledOutputRegister
  simp only [Function.comp_apply, selectedRegister_symm_used]
  cases h : tr j with
  | mk b k =>
    have hInv : tr.symm (b,k) = j := by rw [← h, Equiv.symm_apply_apply]
    cases b <;> simp only [Bool.false_eq_true, if_true, if_false, hInv]

/-- A compiled Pauli term has exactly the physical addressed controlled-gadget
amplitude, including both output tracks and all untouched ciphertext. -/
theorem nativeControlledPreparation_attacked {Ref : Type*} [Fintype Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q e f : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ) (raw : Fin 8 → BellRecord v) (s : cvqcPrivate10_ControlledBasis v select Ref) :
    attackedPhysicalBellPackets v 8 e f (encryptBellPackets v 8 π p q (fun u t =>
        (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => ψ j.1 j.2)) (u,t))) raw s =
      attackedNativeControlledCNOTAt select split tr π p q e f output c
        (padControlledInput select π (packetData p q ∘ controlledInputSites split tr) ψ)
        raw (controlledOutputLower tr s) (controlledOutputRegister select tr s) s.2.2 := by
  rw [attackedNativeControlledCNOTAt_eq_physicalPackets, cvqcPrivate10_controlledOutputTracks]
  unfold attackedPhysicalBellPackets
  congr 1
  funext w
  rw [nativeControlledPreparation_withPads]
  simp only [controlledOutputRegister, selectedRegister_symm_unused]

private abbrev cvqcPrivate10_ControlledPadTable (v : ℕ) :=
  (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v))
private abbrev cvqcPrivate10_ControlledWord (v : ℕ) := Fin (8 * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

private noncomputable instance cvqcPrivate10_instFintypeControlledPadTable (v : ℕ) : Fintype (cvqcPrivate10_ControlledPadTable v) :=
  Fintype.ofEquiv _ (physicalBellPadEquiv v 8).symm

/-- The full arbitrary-operator Fourier expansion of the literal native
controlled-gadget read, at each actual retained Bell report. Both tracks
and the addressed spectator registers remain available to its residual. -/
theorem nativeControlledUseRound_twirl_attackedDyads {Ref B : Type*} [Fintype Ref] [DecidableEq Ref] {v n : ℕ}
    (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (M : Matrix (cvqcPrivate10_ControlledWord v × B) (cvqcPrivate10_ControlledWord v × cvqcPrivate10_ControlledBasis v select Ref) ℂ)
    (raw : Fin 8 → BellRecord v) (decoded : Fin 8 → BellLabel)
    (ψ χ : RegisterBasis v n → Ref → ℂ) :
    let a := physicalBellUseRound v 8 π (nativeControlledPreparation select split tr π output c Ref) M raw decoded
    (∑ p : cvqcPrivate10_ControlledPadTable v,
      if decodeBellPairs v 8 π p.1 p.2 raw = some decoded then
        ∑ faults : cvqcPrivate10_ControlledPadTable v,
          let R := retainedPauliResidual a.attack (bellFaultWord v 8 faults.1 faults.2) a.raw
          let F (φ : RegisterBasis v n → Ref → ℂ) := R *ᵥ (fun s : cvqcPrivate10_ControlledBasis v select Ref =>
            attackedNativeControlledCNOTAt select split tr π p.1 p.2 faults.1 faults.2 output c
              (padControlledInput select π (packetData p.1 p.2 ∘ controlledInputSites split tr) φ)
              raw (controlledOutputLower tr s) (controlledOutputRegister select tr s) s.2.2)
          Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (cvqcPrivate10_ControlledWord v) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw
          (Matrix.vecMulVec (fun x => ψ x.1 x.2) (star (fun x => χ x.1 x.2))) := by
  dsimp only
  have h := physicalBellUseRound_twirl_attackedPackets v 8 π
    (nativeControlledPreparation select split tr π output c Ref) M raw decoded
      (fun x => ψ x.1 x.2) (fun x => χ x.1 x.2)
  dsimp only at h
  have hVector (p q e f : Fin 8 → Pad (Positions v)) (φ : RegisterBasis v n → Ref → ℂ) :
    attackedPhysicalBellPackets v 8 e f (encryptBellPackets v 8 π p q (fun u t =>
      (nativeControlledPreparation select split tr π output c Ref *ᵥ (fun j => φ j.1 j.2)) (u,t))) raw =
      (fun s : cvqcPrivate10_ControlledBasis v select Ref => attackedNativeControlledCNOTAt select split tr π p q e f output c
        (padControlledInput select π (packetData p q ∘ controlledInputSites split tr) φ)
        raw (controlledOutputLower tr s) (controlledOutputRegister select tr s) s.2.2) := by
    funext s
    exact nativeControlledPreparation_attacked select split tr π p q e f output c φ raw s
  simpa only [hVector] using h

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeTreePreparation


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

namespace QSampVerif.TriorthogonalCCZ

open Distillation

/-- The auxiliary jobs of a Section 10 node in the existing preparation
roster, with the packet address within each selected output. -/
abbrev CCZPreparedAuxPacket := Fin 138 ⊕ (Fin 24 ⊕ ((Fin 67 × Fin 2) ⊕ (Fin 42 × GadgetEndpoint 2)))

private def cvqcPrivate11_outerSplit : Fin 14 ≃ Fin 5 ⊕ Fin 9 := (finSumFinEquiv : Fin 5 ⊕ Fin 9 ≃ Fin 14).symm

private abbrev cvqcPrivate11_ZeroSource := (Fin 3 × Fin 9) ⊕ ((Fin 3 × Fin 9) ⊕ (Fin 14 × Fin 3 × Fin 2))
private abbrev cvqcPrivate11_PlusSource := (Fin 3 × Fin 5) ⊕ (Fin 3 × Fin 3)

private def cvqcPrivate11_zeroIndex : cvqcPrivate11_ZeroSource ≃ Fin 138 :=
  (finProdFinEquiv.sumCongr ((finProdFinEquiv.sumCongr
    (((Equiv.refl (Fin 14)).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans finSumFinEquiv)).trans
    finSumFinEquiv

private def cvqcPrivate11_plusIndex : cvqcPrivate11_PlusSource ≃ Fin 24 := (finProdFinEquiv.sumCongr finProdFinEquiv).trans finSumFinEquiv

private def cvqcPrivate11_auxPacketSource : CCZNodeAuxPacket → CCZPreparedAuxPacket
  | .inl (r,i) => match cvqcPrivate11_outerSplit i with
    | .inl k => .inr (.inl (cvqcPrivate11_plusIndex (.inl (r,k))))
    | .inr k => .inl (cvqcPrivate11_zeroIndex (.inl (r,k)))
  | .inr (.inl p) => .inr (.inl (cvqcPrivate11_plusIndex (.inr p)))
  | .inr (.inr (.inl p)) => .inl (cvqcPrivate11_zeroIndex (.inr (.inl p)))
  | .inr (.inr (.inr (.inl p))) => .inr (.inr (.inl p))
  | .inr (.inr (.inr (.inr (.inl (i,g,e))))) => .inr (.inr (.inr (finProdFinEquiv (i,g),e)))
  | .inr (.inr (.inr (.inr (.inr p)))) => .inl (cvqcPrivate11_zeroIndex (.inr (.inr p)))

private def cvqcPrivate11_sourceAuxPacket : CCZPreparedAuxPacket → CCZNodeAuxPacket
  | .inl i => match cvqcPrivate11_zeroIndex.symm i with
    | .inl (r,k) => CCZNodeAuxPacket.outer r (cvqcPrivate11_outerSplit.symm (.inr k))
    | .inr (.inl (r,c)) => CCZNodeAuxPacket.checkZ r c
    | .inr (.inr (i,g,j)) => CCZNodeAuxPacket.lower i g j
  | .inr (.inl i) => match cvqcPrivate11_plusIndex.symm i with
    | .inl (r,k) => CCZNodeAuxPacket.outer r (cvqcPrivate11_outerSplit.symm (.inl k))
    | .inr (r,c) => CCZNodeAuxPacket.checkX r c
  | .inr (.inr (.inl (g,s))) => CCZNodeAuxPacket.hadamard g s
  | .inr (.inr (.inr (g,e))) =>
    let p := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).symm g
    CCZNodeAuxPacket.gadget p.1 p.2 e

/-- Every fresh packet is read from exactly one of the existing jobs.
The decomposition proves the 138 zero, 24 plus, 67 H-pair, and 42
ordered gadget-pair counts together with the within-resource indices. -/
def cczPreparedAuxPacketEquiv : CCZNodeAuxPacket ≃ CCZPreparedAuxPacket where
  toFun := cvqcPrivate11_auxPacketSource
  invFun := cvqcPrivate11_sourceAuxPacket
  left_inv p := by
    rcases p with ⟨r,i⟩ | (⟨r,c⟩ | (⟨r,c⟩ | (⟨g,s⟩ | (⟨i,g,e⟩ | ⟨i,g,s⟩))))
    · obtain ⟨i,rfl⟩ := cvqcPrivate11_outerSplit.symm.surjective i
      cases i <;> simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.outer]
    · simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.checkX]
    · simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.checkZ]
    · rfl
    · simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.gadget]
    · simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.lower]
  right_inv s := by
    rcases s with i | (i | (⟨g,s⟩ | ⟨g,e⟩))
    · obtain ⟨i,rfl⟩ := cvqcPrivate11_zeroIndex.surjective i
      rcases i with ⟨r,k⟩ | (⟨r,c⟩ | ⟨i,g,j⟩) <;>
        simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.outer,CCZNodeAuxPacket.checkZ,CCZNodeAuxPacket.lower]
    · obtain ⟨i,rfl⟩ := cvqcPrivate11_plusIndex.surjective i
      rcases i with ⟨r,k⟩ | ⟨r,c⟩ <;>
        simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.outer,CCZNodeAuxPacket.checkX]
    · rfl
    · obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42).surjective g
      simp [cvqcPrivate11_auxPacketSource,cvqcPrivate11_sourceAuxPacket,CCZNodeAuxPacket.gadget]


/-- The original outer input positions: five plus before nine zero. -/
def cczOuterPreparationSplit : Fin 14 ≃ Fin 5 ⊕ Fin 9 := cvqcPrivate11_outerSplit

/-- The original zero-job order: outer, syndrome, and two lower tracks
for every controlled gate in every invocation. -/
def cczZeroPreparationIndex :
    ((Fin 3 × Fin 9) ⊕ ((Fin 3 × Fin 9) ⊕ (Fin 14 × Fin 3 × Fin 2))) ≃ Fin 138 := cvqcPrivate11_zeroIndex

/-- The original plus-job order: outer and syndrome resources. -/
def cczPlusPreparationIndex : ((Fin 3 × Fin 5) ⊕ (Fin 3 × Fin 3)) ≃ Fin 24 := cvqcPrivate11_plusIndex

theorem cczPreparedAuxPacket_outerPlus (r : Fin 3) (j : Fin 5) :
    cczPreparedAuxPacketEquiv.symm (.inr (.inl (cczPlusPreparationIndex (.inl (r,j))))) =
      CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inl j)) := by
  change (match cvqcPrivate11_plusIndex.symm (cvqcPrivate11_plusIndex (.inl (r,j))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (cvqcPrivate11_outerSplit.symm (.inl b))
    | .inr (a,b) => CCZNodeAuxPacket.checkX a b) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem cczPreparedAuxPacket_outerZero (r : Fin 3) (j : Fin 9) :
    cczPreparedAuxPacketEquiv.symm (.inl (cczZeroPreparationIndex (.inl (r,j)))) =
      CCZNodeAuxPacket.outer r (cczOuterPreparationSplit.symm (.inr j)) := by
  change (match cvqcPrivate11_zeroIndex.symm (cvqcPrivate11_zeroIndex (.inl (r,j))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (cvqcPrivate11_outerSplit.symm (.inr b))
    | .inr (.inl (a,b)) => CCZNodeAuxPacket.checkZ a b
    | .inr (.inr (i,g,k)) => CCZNodeAuxPacket.lower i g k) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem cczPreparedAuxPacket_syndromePlus (r j : Fin 3) :
    cczPreparedAuxPacketEquiv.symm (.inr (.inl (cczPlusPreparationIndex (.inr (r,j))))) = CCZNodeAuxPacket.checkX r j := by
  change (match cvqcPrivate11_plusIndex.symm (cvqcPrivate11_plusIndex (.inr (r,j))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (cvqcPrivate11_outerSplit.symm (.inl b))
    | .inr (a,b) => CCZNodeAuxPacket.checkX a b) = _
  rw [Equiv.symm_apply_apply]

theorem cczPreparedAuxPacket_syndromeZero (r : Fin 3) (j : Fin 9) :
    cczPreparedAuxPacketEquiv.symm (.inl (cczZeroPreparationIndex (.inr (.inl (r,j))))) = CCZNodeAuxPacket.checkZ r j := by
  change (match cvqcPrivate11_zeroIndex.symm (cvqcPrivate11_zeroIndex (.inr (.inl (r,j)))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (cvqcPrivate11_outerSplit.symm (.inr b))
    | .inr (.inl (a,b)) => CCZNodeAuxPacket.checkZ a b
    | .inr (.inr (i,g,k)) => CCZNodeAuxPacket.lower i g k) = _
  rw [Equiv.symm_apply_apply]

theorem cczPreparedAuxPacket_lowerZero (i : Fin 14) (g : Fin 3) (j : Fin 2) :
    cczPreparedAuxPacketEquiv.symm (.inl (cczZeroPreparationIndex (.inr (.inr (i,g,j))))) = CCZNodeAuxPacket.lower i g j := by
  change (match cvqcPrivate11_zeroIndex.symm (cvqcPrivate11_zeroIndex (.inr (.inr (i,g,j)))) with
    | .inl (a,b) => CCZNodeAuxPacket.outer a (cvqcPrivate11_outerSplit.symm (.inr b))
    | .inr (.inl (a,b)) => CCZNodeAuxPacket.checkZ a b
    | .inr (.inr (i,g,k)) => CCZNodeAuxPacket.lower i g k) = _
  rw [Equiv.symm_apply_apply]

namespace CCZPreparedAuxPacket

/-- The existing public preparation tree kind for each physical packet. -/
def kind : CCZPreparedAuxPacket → PreparationTreeKind
  | .inl _ => .zero
  | .inr (.inl _) => .plus
  | .inr (.inr (.inl _)) => .hadamard
  | .inr (.inr (.inr _)) => .cnotPair

theorem cczDistillationNodeJobs_length : cczDistillationNodeJobs.length = 271 := by
  simp only [cczDistillationNodeJobs,List.length_append,List.length_replicate]

def job : CCZPreparedAuxPacket → Fin cczDistillationNodeJobs.length
  | .inl i => ⟨i.val,by rw [cczDistillationNodeJobs_length]; omega⟩
  | .inr (.inl i) => ⟨138+i.val,by rw [cczDistillationNodeJobs_length]; omega⟩
  | .inr (.inr (.inl (i,_))) => ⟨162+i.val,by rw [cczDistillationNodeJobs_length]; omega⟩
  | .inr (.inr (.inr (i,_))) => ⟨229+i.val,by rw [cczDistillationNodeJobs_length]; omega⟩

def packet : (s : CCZPreparedAuxPacket) → Fin s.kind.logicalWires
  | .inl _ | .inr (.inl _) => (0 : Fin 1)
  | .inr (.inr (.inl (_,p))) => p
  | .inr (.inr (.inr (_,p))) => PreparationTreeKind.cnotGadgetEndpoints p

theorem kind_matches_job (s : CCZPreparedAuxPacket) : cczDistillationNodeJobs[s.job.val] = s.kind := by
  rcases s with i | (i | (⟨i,p⟩ | ⟨i,p⟩)) <;> fin_cases i <;> rfl

end CCZPreparedAuxPacket

/-- The actual prep compiler's repeated auxiliary job list indexes
these independently addressed nodes in their public bottom-up order. -/
theorem cczTreeNodeOrder_preparationJobs (depth : ℕ) :
    (cczTreeNodeOrder depth).flatMap (fun _ => cczDistillationNodeJobs) =
      (List.replicate (cczDistillationNodes depth) cczDistillationNodeJobs).flatten := by
  rw [cczDistillationNodes,← cczTreeNodeOrder_length]
  induction (cczTreeNodeOrder depth) with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons,List.length_cons,List.replicate_succ,List.flatten_cons,ih]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLoadedRounds


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate12_Cipher (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref

/-- The addressed magic H pair is present in the input with its two physical
endpoint coordinates. It can be entangled with the entire incoming reference. -/
abbrev LoadedHadamardBasis (v n : ℕ) (Ref : Type*) :=
  BellRecord v × cvqcPrivate12_Cipher v n Ref

/-- Reassign the three relevant ciphertext packets without reading them.
The original addressed data and resource left endpoint enter the Bell cut;
the original right endpoint takes the live data position. -/
def loadedHadamardEquiv (v n : ℕ) (i : Fin n) (Ref : Type*) :
    ((Fin 1 → BellRecord v) × cvqcPrivate12_Cipher v n Ref) ≃ LoadedHadamardBasis v n Ref where
  toFun x := (((x.1 0).2,x.2.1 i), Function.update x.2.1 i (x.1 0).1,x.2.2)
  invFun x := (fun _ => (x.2.1 i,x.1.1), Function.update x.2.1 i x.1.2,x.2.2)
  left_inv x := by
    rcases x with ⟨w,a,r⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]
    congr 1
    funext j
    rw [Subsingleton.elim j 0]
  right_inv x := by
    rcases x with ⟨⟨p,q⟩,a,r⟩
    simp only [Function.update_self, Function.update_idem, Function.update_eq_self]

private noncomputable def cvqcPrivate12_relabelMatrix {A B : Type*} (e : B ≃ A) : Matrix B A ℂ :=
  Matrix.of fun z y => if y = e z then 1 else 0

private theorem cvqcPrivate12_relabelMatrix_mulVec {A B : Type*} [Fintype A] (e : B ≃ A)
    (ψ : A → ℂ) (z : B) : (cvqcPrivate12_relabelMatrix e *ᵥ ψ) z = ψ (e z) := by
  simp only [cvqcPrivate12_relabelMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem cvqcPrivate12_relabelMatrix_unitary {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : B ≃ A) :
    (cvqcPrivate12_relabelMatrix e)ᴴ * cvqcPrivate12_relabelMatrix e = 1 ∧ cvqcPrivate12_relabelMatrix e * (cvqcPrivate12_relabelMatrix e)ᴴ = 1 := by
  constructor
  · have h : cvqcPrivate12_relabelMatrix e = (1 : Matrix A A ℂ).submatrix e id := by
      ext z y
      simp only [cvqcPrivate12_relabelMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq, eq_comm]
      by_cases he : y = e z <;> simp only [he, if_true, if_false]
    rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.conjTranspose_one, Matrix.one_mul]
  · have h : cvqcPrivate12_relabelMatrix e = (1 : Matrix B B ℂ).submatrix id e.symm := by
      ext z y
      simp only [cvqcPrivate12_relabelMatrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      rw [← e.symm_apply_eq]
      simp only [eq_comm]
    rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Key-independent preparation when the physical resource has been loaded
already. The full register is simply permuted into Bell and survivor slots. -/
noncomputable def loadedHadamardPreparation (v n : ℕ) (i : Fin n) (Ref : Type*) :
    Matrix ((Fin 1 → BellRecord v) × cvqcPrivate12_Cipher v n Ref) (LoadedHadamardBasis v n Ref) ℂ :=
  cvqcPrivate12_relabelMatrix (loadedHadamardEquiv v n i Ref)

theorem loadedHadamardPreparation_apply {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (i : Fin n) (ψ : LoadedHadamardBasis v n Ref → ℂ)
    (w : Fin 1 → BellRecord v) (a : cvqcPrivate12_Cipher v n Ref) :
    (loadedHadamardPreparation v n i Ref *ᵥ ψ) (w,a) =
      ψ (((w 0).2,a.1 i),Function.update a.1 i (w 0).1,a.2) :=
  cvqcPrivate12_relabelMatrix_mulVec (loadedHadamardEquiv v n i Ref) ψ (w,a)

theorem loadedHadamardPreparation_unitary {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (i : Fin n) :
    let P := loadedHadamardPreparation v n i Ref
    Pᴴ * P = 1 ∧ P * Pᴴ = 1 :=
  cvqcPrivate12_relabelMatrix_unitary (loadedHadamardEquiv v n i Ref)

private abbrev cvqcPrivate12_OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) :=
  {j : Fin n // j ∉ Set.range select}

abbrev LoadedControlledSurvivors (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n) (Ref : Type*) :=
  (Fin 4 → Report v) × ((cvqcPrivate12_OffControl select → Report v) × Ref)

/-- All original physical auxiliary packets are already present in the input.
The 14 measured auxiliaries are indexed by their prescribed Bell slots and
the four output endpoints keep the actual ordered controlled-gadget layout. -/
abbrev LoadedControlledBasis (v : ℕ) {n : ℕ} (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :=
  ((BellResourceSite (controlledInputSites split tr) → Report v) × (Fin 4 → Report v)) ×
    cvqcPrivate12_Cipher v n Ref

private noncomputable def cvqcPrivate12_packetSites (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Fin 2 ⊕ BellResourceSite (controlledInputSites split tr) ≃ Fin 8 × Bool :=
  ((Equiv.ofInjective (controlledInputSites split tr) (controlledInputSites split tr).injective).sumCongr
    (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range (controlledInputSites split tr))

private def cvqcPrivate12_bellRecordSites (v : ℕ) : (Fin 8 → BellRecord v) ≃ ((Fin 8 × Bool) → Report v) where
  toFun w := packetData (fun i => (w i).1) (fun i => (w i).2)
  invFun p i := (p (i,false),p (i,true))
  left_inv w := by funext i; rfl
  right_inv p := by funext x; obtain ⟨i,b⟩ := x; cases b <;> rfl

private noncomputable def cvqcPrivate12_separateControlledSites (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    (Fin 8 → BellRecord v) ≃ ((Fin 2 → Report v) × (BellResourceSite (controlledInputSites split tr) → Report v)) :=
  (cvqcPrivate12_bellRecordSites v).trans ((Equiv.piCongrLeft' (fun _ : Fin 8 × Bool => Report v)
    (cvqcPrivate12_packetSites split tr).symm).trans (Equiv.sumArrowEquivProdArrow _ _ _))

/-- The pad-independent routing of the two data inputs and fourteen fresh
auxiliary packets to their actual controlled-gadget Bell input slots. -/
noncomputable def loadedControlledEquiv (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    ((Fin 8 → BellRecord v) × LoadedControlledSurvivors v select Ref) ≃
      LoadedControlledBasis v (n := n) split tr Ref where
  toFun x :=
    let routed := cvqcPrivate12_separateControlledSites v split tr x.1
    ((routed.2,x.2.1),(selectedRegister select (Report v)).symm (routed.1,x.2.2.1),x.2.2.2)
  invFun x :=
    let data := selectedRegister select (Report v) x.2.1
    ((cvqcPrivate12_separateControlledSites v split tr).symm (data.1,x.1.1),x.1.2,data.2,x.2.2)
  left_inv x := by
    rcases x with ⟨w,out,rest,r⟩
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.eta]
  right_inv x := by
    rcases x with ⟨⟨measured,out⟩,data,r⟩
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.eta]

noncomputable def loadedControlledPreparation (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    Matrix ((Fin 8 → BellRecord v) × LoadedControlledSurvivors v select Ref)
      (LoadedControlledBasis v (n := n) split tr Ref) ℂ :=
  cvqcPrivate12_relabelMatrix (loadedControlledEquiv v select split tr Ref)

theorem loadedControlledPreparation_apply {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (ψ : LoadedControlledBasis v (n := n) split tr Ref → ℂ)
    (w : Fin 8 → BellRecord v) (a : LoadedControlledSurvivors v select Ref) :
    (loadedControlledPreparation v select split tr Ref *ᵥ ψ) (w,a) =
      let packet := packetData (fun j => (w j).1) (fun j => (w j).2)
      ψ ((fun j : BellResourceSite (controlledInputSites split tr) => packet j.1,a.1),
        (selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,a.2.1),a.2.2) :=
  cvqcPrivate12_relabelMatrix_mulVec (loadedControlledEquiv v select split tr Ref) ψ (w,a)

theorem loadedControlledPreparation_unitary {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) :
    let P := loadedControlledPreparation v select split tr Ref
    Pᴴ * P = 1 ∧ P * Pᴴ = 1 :=
  cvqcPrivate12_relabelMatrix_unitary (loadedControlledEquiv v select split tr Ref)

/-- The exact restoration of controlled output addresses, with the two lower
packets explicitly retained as an independent pair of basis coordinates. -/
noncomputable def loadedControlledOutputEquiv (v : ℕ) {n : ℕ} (select : Fin 2 ↪ Fin n)
    (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*) :
    LoadedControlledSurvivors v select Ref ≃ ((Fin 2 → Report v) × cvqcPrivate12_Cipher v n Ref) where
  toFun out := (controlledOutputLower tr out, controlledOutputRegister select tr out,out.2.2)
  invFun out := (fun j => if (tr j).1 then out.1 (tr j).2 else out.2.1 (select (tr j).2),
    (fun j => out.2.1 j.1),out.2.2)
  left_inv out := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      have h : tr.symm ((tr j).1,(tr j).2) = j := tr.symm_apply_apply j
      cases hb : (tr j).1 with
      | false => simpa [hb, controlledOutputRegister, selectedRegister_symm_used] using
          congrArg out.1 (by simpa [hb] using h)
      | true => simpa [hb, controlledOutputLower] using congrArg out.1 (by simpa [hb] using h)
    · funext j
      simp [controlledOutputRegister, selectedRegister_symm_unused]
  right_inv out := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      simp [controlledOutputLower]
    · change (selectedRegister select (Report v)).symm
        ((fun j => if (tr (tr.symm (false,j))).1 then out.1 (tr (tr.symm (false,j))).2
          else out.2.1 (select (tr (tr.symm (false,j))).2)),fun j => out.2.1 j.1) = out.2.1
      simp only [Equiv.apply_symm_apply, Bool.false_eq_true, if_false]
      have hParts : ((fun j : Fin 2 => out.2.1 (select j)),fun j : cvqcPrivate12_OffControl select => out.2.1 j.1) =
          selectedRegister select (Report v) out.2.1 := by
        ext <;> rfl
      rw [hParts, Equiv.symm_apply_apply]

/-- Native H loading applied to the literal initialized ciphertext resource,
with arbitrary already-padded incoming ciphertext amplitudes. -/
theorem loadedHadamardPreparation_initialized {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (first second : Pad (Positions v)) (ψ : RegisterBasis v n → Ref → ℂ)
    (w : Fin 1 → BellRecord v) (a : cvqcPrivate12_Cipher v n Ref) :
    (loadedHadamardPreparation v n i Ref *ᵥ
      (fun s : LoadedHadamardBasis v n Ref =>
        ψ s.2.1 s.2.2 * encryptedHadamardResource v π first second s.1.1 s.1.2)) (w,a) =
      ψ (Function.update a.1 i (w 0).1) a.2 *
        encryptedHadamardResource v π first second (w 0).2 (a.1 i) := by
  rw [loadedHadamardPreparation_apply]

/-- Native controlled-gadget loading applied to the actual initialized
auxiliary ciphertexts, with the working register kept entirely arbitrary. -/
theorem loadedControlledPreparation_initialized {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p q : Fin 8 → Pad (Positions v)) (k : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : RegisterBasis v n → Ref → ℂ)
    (w : Fin 8 → BellRecord v) (s : LoadedControlledSurvivors v select Ref) :
    (loadedControlledPreparation v select split tr Ref *ᵥ
      (fun s : LoadedControlledBasis v (n := n) split tr Ref =>
        ψ s.2.1 s.2.2 * controlledResourceCipher split tr π p q k c s.1.1 s.1.2)) (w,s) =
      let packet := packetData (fun i => (w i).1) (fun i => (w i).2)
      ψ ((selectedRegister select (Report v)).symm (packet ∘ controlledInputSites split tr,s.2.1)) s.2.2 *
        controlledResourceCipher split tr π p q k c (fun j => packet j.1) s.1 := by
  rw [loadedControlledPreparation_apply]

private def cvqcPrivate12_hadamardCount (call : Fin 4) : ℕ := ![6,5,5,3] call

private def cvqcPrivate12_hadamardAddress (call : Fin 4) : Fin (cvqcPrivate12_hadamardCount call) :=
  ⟨![5,1,1,2] call, by fin_cases call <;> decide⟩

private def cvqcPrivate12_controlledCount (call : Fin 3) : ℕ := ![5,4,3] call

private def cvqcPrivate12_controlledSelect (call : Fin 3) : Fin 2 ↪ Fin (cvqcPrivate12_controlledCount call) :=
  useAddressPair
    ⟨![0,0,1] call, by fin_cases call <;> decide⟩
    ⟨![1,2,2] call, by fin_cases call <;> decide⟩
    (by fin_cases call <;> decide)

private def cvqcPrivate12_directCount (call : Fin 3) : ℕ := 5 - call

private def cvqcPrivate12_directBasis (call : Fin 3) : MeasurementBasis := if call = 0 then .x else .z

abbrev nativeHadamardCount := cvqcPrivate12_hadamardCount
abbrev nativeHadamardAddress := cvqcPrivate12_hadamardAddress
abbrev nativeControlledCount := cvqcPrivate12_controlledCount
abbrev nativeControlledSelect := cvqcPrivate12_controlledSelect
abbrev nativeDirectCount := cvqcPrivate12_directCount
abbrev nativeDirectBasis := cvqcPrivate12_directBasis

/-- Live decoded wires just before each read, plus the addressed resource
packets already in ciphertext and any additional entangled coordinates. -/
abbrev NativeUseGroup.loadedBasis (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (Ref : Type*)
    (g : NativeUseGroup) : Type _ :=
  match g with
  | .hadamard call => LoadedHadamardBasis v (cvqcPrivate12_hadamardCount call) Ref
  | .controlled call => LoadedControlledBasis v (n := cvqcPrivate12_controlledCount call) split tr Ref
  | .direct call => cvqcPrivate12_Cipher v (cvqcPrivate12_directCount call + 1) Ref

/-- Surviving physical basis immediately after the Bell or direct cut,
including the physical controlled-gadget lower outputs. -/
abbrev NativeUseGroup.survivingBasis (v : ℕ) (Ref : Type*) (g : NativeUseGroup) : Type _ :=
  match g with
  | .hadamard call => cvqcPrivate12_Cipher v (cvqcPrivate12_hadamardCount call) Ref
  | .controlled call => LoadedControlledSurvivors v (cvqcPrivate12_controlledSelect call) Ref
  | .direct call => cvqcPrivate12_Cipher v (cvqcPrivate12_directCount call) Ref

private noncomputable instance cvqcPrivate12_instFintypeSurvivingBasis {Ref : Type*} [Fintype Ref] (v : ℕ) (g : NativeUseGroup) :
    Fintype (g.survivingBasis v Ref) := by
  cases g <;> dsimp [NativeUseGroup.survivingBasis] <;> infer_instance

private abbrev cvqcPrivate12_GroupWord (v : ℕ) (g : NativeUseGroup) := Fin (g.width v) → ZMod 2

/-- The actual native prepared cut on a complete loaded ciphertext, including
all prescribed basis changes and the strict shifted raw-report predicate.
Already loaded ciphertext is in its physical basis. The secret permutation
enters only the verifier predicate, which interprets the physical raw word. -/
noncomputable def loadedNativeUseRound {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (cvqcPrivate12_GroupWord v g × Out) (cvqcPrivate12_GroupWord v g × g.survivingBasis v Ref) ℂ) :
    UseFreshRound (g.loadedBasis v split tr Ref) (g.survivingBasis v Ref) Out
      (cvqcPrivate12_GroupWord v g) (g.width v) :=
  match g with
  | .hadamard call =>
      let P := loadedHadamardPreparation v (cvqcPrivate12_hadamardCount call) (cvqcPrivate12_hadamardAddress call) Ref
      { physicalBellUseRound v 1 π P M (fun _ => raw.1 call) (fun _ => b.1 call) with
        prepare := preparePhysicalBellRead v 1 (Equiv.refl _) P }
  | .controlled call =>
      let P := loadedControlledPreparation v (cvqcPrivate12_controlledSelect call) split tr Ref
      { physicalBellUseRound v 8 π P M (raw.2.1 call) (b.2.1 call) with
        prepare := preparePhysicalBellRead v 8 (Equiv.refl _) P }
  | .direct call =>
      let basis := cvqcPrivate12_directBasis call
      let P := lastPacketPreparation v (cvqcPrivate12_directCount call) Ref
      { physicalDirectUseRound v basis π P M (raw.2.2 call) (useDecodedBit b.2.2 call) with
        prepare := preparePhysicalDirectRead v basis (Equiv.refl _) P }

/-- The loaded physical transport can be shared by every secret permutation,
fixed decoded refinement, and original raw branch. -/
theorem loadedNativeUseRound_prepare_independent {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (g : NativeUseGroup) (π₁ π₂ : Equiv.Perm (Positions v))
    (raw₁ raw₂ : UseRawRecord v) (b₁ b₂ : UseDecodedRecord)
    (M₁ M₂ : Matrix (cvqcPrivate12_GroupWord v g × Out) (cvqcPrivate12_GroupWord v g × g.survivingBasis v Ref) ℂ) :
    (loadedNativeUseRound v split tr π₁ g raw₁ b₁ M₁).prepare =
      (loadedNativeUseRound v split tr π₂ g raw₂ b₂ M₂).prepare := by
  cases g <;> rfl

/-- With loaded ciphertext, the raw word indexes the actual physical direct
readout in the prescribed X or Z basis. -/
theorem preparePhysicalDirectRead_apply_physicalReport {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v : ℕ) (basis : MeasurementBasis) (P : Matrix (Report v × A) C ℂ)
    (ψ : C → ℂ) (raw : Report v) (a : A) :
    (preparePhysicalDirectRead v basis (Equiv.refl _) P *ᵥ ψ) (useReportWord v raw,a) =
      basis.amplitude (fun x b => (P *ᵥ ψ) (x,b)) raw a := by
  simpa only [Equiv.symm_apply_apply, Equiv.coe_refl, Function.comp_id] using
    preparePhysicalDirectRead_apply v basis (Equiv.refl _) P ψ (useReportWord v raw) a

/-- The packed raw Bell record extracts the actual sequential physical raw
Bell measurements when applied to a fully loaded state. -/
theorem preparePhysicalBellRead_apply_physicalReport {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C]
    (v n : ℕ) (P : Matrix ((Fin n → BellRecord v) × A) C ℂ)
    (ψ : C → ℂ) (raw : Fin n → BellRecord v) (a : A) :
    (preparePhysicalBellRead v n (Equiv.refl _) P *ᵥ ψ) (packBellWords v n raw,a) =
      sequentialBellReads v n (fun x b => (P *ᵥ ψ) (x,b)) raw a := by
  rw [sequentialBellReads_eq_measureRawPairs]
  simpa only [Equiv.symm_apply_apply, Equiv.coe_refl, Function.comp_id, Prod.eta] using
    preparePhysicalBellRead_apply v n (Equiv.refl _) P ψ (packBellWords v n raw) a

theorem loadedNativeUseRound_attack {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (cvqcPrivate12_GroupWord v g × Out) (cvqcPrivate12_GroupWord v g × g.survivingBasis v Ref) ℂ) :
    (loadedNativeUseRound v split tr π g raw b M).attack = keepMeasuredWord M := by
  cases g <;> rfl

/-- The original keys consumed by a single native read group, in the actual
physical packet basis before the Bell CNOTs and direct basis changes. -/
abbrev NativeUseGroup.measuredPads (v : ℕ) (g : NativeUseGroup) : Type :=
  match g with
  | .hadamard _ => Pad (Positions v) × Pad (Positions v)
  | .controlled _ => (Fin 8 → Pad (Positions v)) × (Fin 8 → Pad (Positions v))
  | .direct _ => Pad (Positions v)

noncomputable def NativeUseGroup.physicalWordPad (v : ℕ) (g : NativeUseGroup) :
    g.measuredPads v → cvqcPrivate12_GroupWord v g × cvqcPrivate12_GroupWord v g :=
  match g with
  | .hadamard _ => fun p => physicalBellWordPad v 1 (fun _ => p.1) (fun _ => p.2)
  | .controlled _ => fun p => physicalBellWordPad v 8 p.1 p.2
  | .direct call => directWordPad v (cvqcPrivate12_directBasis call)

noncomputable def NativeUseGroup.verifierAccepts (v : ℕ) (g : NativeUseGroup)
    (π : Equiv.Perm (Positions v)) (raw : UseRawRecord v) (b : UseDecodedRecord) :
    g.measuredPads v → Prop :=
  match g with
  | .hadamard call => fun p => decodeBell v π p.1 p.2 (raw.1 call) = some (b.1 call)
  | .controlled call => fun p => decodeBellPairs v 8 π p.1 p.2 (raw.2.1 call) =
      some (b.2.1 call)
  | .direct call => fun p => (cvqcPrivate12_directBasis call).decode v π p (raw.2.2 call) =
      some (useDecodedBit b.2.2 call)

/-- The original native verifier checks exactly the grouped round's shifted
raw word membership. The attack matrix does not enter this verifier check. -/
theorem loadedNativeUseRound_accept {Out Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (g : NativeUseGroup)
    (raw : UseRawRecord v) (b : UseDecodedRecord)
    (M : Matrix (cvqcPrivate12_GroupWord v g × Out) (cvqcPrivate12_GroupWord v g × g.survivingBasis v Ref) ℂ)
    (p : g.measuredPads v) :
    let a := loadedNativeUseRound v split tr π g raw b M
    a.raw + (g.physicalWordPad v p).1 ∈ a.accept a.raw ↔ g.verifierAccepts v π raw b p := by
  cases g with
  | hadamard call =>
    dsimp only [loadedNativeUseRound, physicalBellUseRound, NativeUseGroup.physicalWordPad,
      NativeUseGroup.verifierAccepts]
    refine (physicalBellWordPad_accept v 1 π (fun _ => p.1) (fun _ => p.2)
      (fun _ => raw.1 call) (fun _ => b.1 call)).trans ?_
    rw [decodeBellPairs_eq_some]
    exact ⟨fun h => h 0,fun h _ => h⟩
  | controlled call =>
    exact physicalBellWordPad_accept v 8 π p.1 p.2 (raw.2.1 call) (b.2.1 call)
  | direct call =>
    exact physicalDirectUseRound_accept v (cvqcPrivate12_directBasis call) π
      (lastPacketPreparation v (cvqcPrivate12_directCount call) Ref) M (raw.2.2 call)
      (useDecodedBit b.2.2 call) p

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeRosterLookup


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1450000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The first accepted leaf of the selected four-ary job is the physical
root address used by the subsequent CCZ node. This extracts one packet's
address slice and reads no field from the private key record. -/
theorem cczRosterPacketLookup_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (roster wireWords : List Str) (keys : Str) (tail : List Str)
      (base job row width : ℕ) (hJob : base+job < roster.length),
      roster[base+job] = tup (tup [tup wireWords,keys] :: tail) →
      row*width+width ≤ wireWords.length →
      f (tup [unary base,unary job,unary row,unary width,tup roster]) =
        tup ((wireWords.drop (row*width)).take width) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  obtain ⟨slice,hSlice,hs⟩ := framedListSlice_polytime
  obtain ⟨offset,hOffset,ho⟩ := mul (argument (0 : Fin 2)) (argument 1)
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  obtain ⟨wireField,hWireField,hw⟩ := tupField_polytime (0 : Fin 2)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let job (w : Str) := lookup (tup [field 0 w ++ field 1 w,field 4 w])
  have hJob : PolyTimeComputable job := hLookup.comp (((hField 0).append (hField 1)).tup2 (hField 4))
  let first (w : Str) := lookup (tup [zero w,job w])
  have hFirst : PolyTimeComputable first := hLookup.comp (hZero.tup2 hJob)
  let start (w : Str) := offset (tup [field 2 w,field 3 w])
  have hStart : PolyTimeComputable start := hOffset.comp ((hField 2).tup2 (hField 3))
  let req (w : Str) := tup [tup [wireField (first w),start w],field 3 w]
  have hReq : PolyTimeComputable req := ((hWireField.comp hFirst).tup2 hStart).tup2 (hField 3)
  refine ⟨slice ∘ req,hSlice.comp hReq,?_⟩
  intro roster wires keys tail base j row width hj hRoot hFit
  let args : Fin 5 → Str := ![unary base,unary j,unary row,unary width,tup roster]
  let w := tup (List.ofFn args)
  have hAt (j : Fin 5) : field j w = args j := hF j args
  have hJobAt : job w = tup (tup [tup wires,keys] :: tail) := by
    change lookup (tup [field 0 w ++ field 1 w,field 4 w]) = _
    rw [show field 0 w = unary base from hAt 0,show field 1 w = unary j from hAt 1,
      show field 4 w = tup roster from hAt 4]
    have ha : unary base ++ unary j = unary (base+j) := (List.replicate_add base j true).symm
    rw [ha,hl _ _ hj,hRoot]
  have hFirstAt : first w = tup [tup wires,keys] := by
    change lookup (tup [zero w,job w]) = _
    have hz : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
    rw [hz,hJobAt,hl _ _ (by simp)]
    rfl
  have hWire : wireField (first w) = tup wires := by
    rw [hFirstAt]
    exact hw ![tup wires,keys]
  have hStartAt : start w = unary (row*width) := by
    change offset (tup [field 2 w,field 3 w]) = _
    rw [show field 2 w = unary row from hAt 2,show field 3 w = unary width from hAt 3]
    exact ho ![row,width]
  change slice (tup [tup [wireField (first w),start w],field 3 w]) = _
  rw [hWire,hStartAt,show field 3 w = unary width from hAt 3]
  exact hs wires (row*width) width hFit

/-- Zero-based position of a node's first auxiliary job within a
full accepted preparation roster. `first` is the start of this tree's
auxiliary bank, after its separate evaluation resources. -/
def cczNodeRosterBase (first nodeIndex : ℕ) : ℕ := first+cczDistillationNodeJobs.length*nodeIndex

theorem cczNodeRosterBase_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ first j, f (tup [unary first,unary j]) = unary (cczNodeRosterBase first j) := by
  obtain ⟨f,hf,h⟩ := add (argument (0 : Fin 2)) (mul (constant cczDistillationNodeJobs.length) (argument 1))
  exact ⟨f,hf,fun first j => h ![first,j]⟩

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeGroupedVerifier


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose Distillation
open scoped Matrix Classical

/-- Position of the measuring group in the literal verifier key-update list. -/
def NativeUseGroup.keyStage : NativeUseGroup → ℕ
  | .hadamard h => ![2,4,6,12] h
  | .controlled c => ![5,8,10] c
  | .direct d => ![4,8,10] d

/-- The actual verifier's key frame just before the specified group. -/
def nativeUsePreGroupKeys {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v)
    (g : NativeUseGroup) : NativeUseKeys v :=
  (((useKeyStages split tr π b.1 b.2.1 b.2.2).take g.keyStage).foldl Equiv.trans (Equiv.refl _)) key

/-- The keys consumed by a loaded native cut, with the data pads from the
actual running key frame and the auxiliary pads from the original table. -/
def nativeUseGroupMeasuredPads {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (g : NativeUseGroup) : g.measuredPads v :=
  let before := nativeUsePreGroupKeys split tr π b key g
  match g with
  | .hadamard h => (before (useWire (![5,1,1,2] h)),aux.1 h)
  | .controlled c => nativeControlledReadKeys split tr (aux.2 c) before (![0,0,1] c) (![1,2,2] c)
  | .direct d => before (useWire (Fin.natAdd 3 d.rev))

private theorem cvqcPrivate14_nativeUseVerifierChecks_iff {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (key : NativeUseKeys v) (raw : UseRawRecord v) (b : UseDecodedRecord) :
    (∀ g : NativeUseGroup,
      g.verifierAccepts v π raw b (nativeUseGroupMeasuredPads split tr π b key aux g)) ↔
    (NativeUseGroup.hadamard 0).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 0)) ∧
    (NativeUseGroup.direct 0).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.direct 0)) ∧
    (NativeUseGroup.hadamard 1).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 1)) ∧
    (NativeUseGroup.controlled 0).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.controlled 0)) ∧
    (NativeUseGroup.hadamard 2).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 2)) ∧
    (NativeUseGroup.direct 1).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.direct 1)) ∧
    (NativeUseGroup.controlled 1).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.controlled 1)) ∧
    (NativeUseGroup.direct 2).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.direct 2)) ∧
    (NativeUseGroup.controlled 2).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.controlled 2)) ∧
    (NativeUseGroup.hadamard 3).verifierAccepts v π raw b
      (nativeUseGroupMeasuredPads split tr π b key aux (.hadamard 3)) := by
  constructor
  · intro h
    exact ⟨h _,h _,h _,h _,h _,h _,h _,h _,h _,h _⟩
  · rintro ⟨h0,hx,h1,c0,h2,hz1,c1,hz2,c2,h3⟩ g
    cases g with
    | hadamard j => fin_cases j <;> assumption
    | controlled j => fin_cases j <;> assumption
    | direct j => fin_cases j <;> assumption

private theorem cvqcPrivate14_useDecodedRecord_eta (b : UseDecodedRecord) :
    (![b.1 0,b.1 1,b.1 2,b.1 3], ![b.2.1 0,b.2.1 1,b.2.1 2], b.2.2) = b := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl

/-- All ten grouped strict read predicates hold exactly for the verifier's
successful original raw report, with the selected decoded transcript fixed. -/
theorem decodeNativeUse_eq_some_iff_groups {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (key : NativeUseKeys v) (raw : UseRawRecord v) (b : UseDecodedRecord) :
    decodeNativeUse split tr π aux key raw = some b ↔ ∀ g : NativeUseGroup,
      g.verifierAccepts v π raw b (nativeUseGroupMeasuredPads split tr π b key aux g) := by
  rw [cvqcPrivate14_nativeUseVerifierChecks_iff split tr π aux key raw b]
  dsimp only [decodeNativeUse, Option.bind_eq_bind, NativeUseGroup.verifierAccepts,
    nativeUseGroupMeasuredPads, nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages,
    decodeNativeControlledCNOT, useDecodedBit, List.take, List.foldl_cons, List.foldl_nil,
    Equiv.trans_apply, Equiv.refl_apply]
  simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨h0,hh0,u,hu,h1,hh1,c0,hc0,h2,hh2,z1,hz1,c1,hc1,z2,hz2,c2,hc2,h3,hh3,rfl⟩
    exact ⟨hh0,hu,hh1,hc0,hh2,hz1,hc1,hz2,hc2,hh3⟩
  · rintro ⟨h0,hu,h1,c0,h2,hz1,c1,hz2,c2,h3⟩
    exact ⟨b.1 0,h0,b.2.2.1,hu,b.1 1,h1,b.2.1 0,c0,b.1 2,h2,b.2.2.2.1,hz1,b.2.1 1,c1,
      b.2.2.2.2,hz2,b.2.1 2,c2,b.1 3,h3,cvqcPrivate14_useDecodedRecord_eta b⟩

private abbrev cvqcPrivate14_PacketPad (v : ℕ) := Report v × Report v

/-- Extract each native measurement group's packet pads without the Bell
propagation and basis orientation that the word matrix handles separately. -/
def NativeUseGroup.componentPads (v : ℕ) (p : UseConsumedPads (cvqcPrivate14_PacketPad v))
    (g : NativeUseGroup) : g.measuredPads v :=
  let K := padComponents (Positions v)
  match g with
  | .hadamard h => (K (p.1 h).1,K (p.1 h).2)
  | .controlled c => (fun i => K (p.2.1 c i).1,fun i => K (p.2.1 c i).2)
  | .direct d => K (p.2.2 d)

/-- The grouped coordinate equivalence supplies the exact physical word pad
used by the native cut, including its gate-specific basis orientation. -/
theorem nativeUseGroup_physicalWordPad_eq_packed (v : ℕ) (p : UseConsumedPads (cvqcPrivate14_PacketPad v))
    (g : NativeUseGroup) :
    g.physicalWordPad v (g.componentPads v p) =
      packNativeUseGroupPads v (useConsumedMeasurementBasis v p) g := by
  cases g with
  | hadamard h =>
    let K := padComponents (Positions v)
    change physicalBellWordPad v 1 (fun _ => K (p.1 h).1) (fun _ => K (p.1 h).2) =
      packBellPadCoordinates v 1 (fun _ => useBellMeasuredPad v (p.1 h))
    simpa only [K, Equiv.symm_apply_apply, Prod.eta] using
      (packBellPadCoordinates_native v 1 (fun _ => K (p.1 h).1) (fun _ => K (p.1 h).2)).symm
  | controlled c =>
    let K := padComponents (Positions v)
    change physicalBellWordPad v 8 (fun j => K (p.2.1 c j).1) (fun j => K (p.2.1 c j).2) =
      packBellPadCoordinates v 8 (fun j => useBellMeasuredPad v (p.2.1 c j))
    simpa only [K, Equiv.symm_apply_apply, Prod.eta] using
      (packBellPadCoordinates_native v 8 (fun j => K (p.2.1 c j).1) (fun j => K (p.2.1 c j).2)).symm
  | direct d =>
    let K := padComponents (Positions v)
    change ((useReportWord v).prodCongr (useReportWord v))
        (useBasisPad v (if d = 0 then .x else .z) (K.symm (K (p.2.2 d)))) =
      ((useReportWord v).prodCongr (useReportWord v))
        (useBasisPad v (if d = 0 then .x else .z) (p.2.2 d))
    rw [Equiv.symm_apply_apply]

private theorem cvqcPrivate14_directGroup_preKey_eq {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (key : NativeUseKeys v)
    (d : Fin 3) :
    useKeyTrajectory split tr π b.1 b.2.1 b.2.2 key (useWire (Fin.natAdd 3 d.rev)) =
      nativeUsePreGroupKeys split tr π b key (.direct d) (useWire (Fin.natAdd 3 d.rev)) := by
  rw [useKeyTrajectory_directChronologicalConsumed]
  fin_cases d
  · rfl
  · simp only [nativeUsePreGroupKeys, NativeUseGroup.keyStage, useKeyStages]
    change _ = (usePauliKeys π 2 false b.2.2.1
      (useHKeys π 1 2 (b.1 2)
        (useControlledCNOTKeys split tr π 0 0 1 b.2.2.1 (b.2.1 0)
          (useHKeys π 1 1 (b.1 1) _))) (useWire 4))
    repeat first | rw [usePauliKeys_away] | rw [useHKeys_away] | rw [useControlledCNOTKeys_away]
    all_goals first | rfl | decide +revert
  · have hwire : Fin.natAdd 3 ((2 : Fin 3).rev) = 3 := by decide
    let j := useWire (Fin.natAdd 3 ((2 : Fin 3).rev))
    change (((useKeyStages split tr π b.1 b.2.1 b.2.2).take 4).foldl Equiv.trans (Equiv.refl _)) key j =
      nativeUsePreGroupKeys split tr π b key (.direct 2) j
    have hj : j = useWire 3 := congrArg useWire hwire
    rw [hj]
    have hpref : (![4,8,10] (2 : Fin 3) : ℕ) = 10 := by decide
    simp only [nativeUsePreGroupKeys, NativeUseGroup.keyStage, hpref, useKeyStages]
    simp only [List.take, List.foldl_cons, List.foldl_nil, Equiv.trans_apply, Equiv.refl_apply]
    repeat first | rw [usePauliKeys_away] | rw [useHKeys_away] | rw [useControlledCNOTKeys_away]
    all_goals first | rfl | decide +revert
/-- Interpret the original sampled pad table as native physical packet keys. -/
def originalNativeUseKeys {v : ℕ} (p : OriginalUsePads v) : NativeUseKeys v :=
  fun s => padComponents (Positions v) (p.1 s)

/-- Auxiliary original samples are interpreted with the same ordering as the
literal verifier and both controlled-gadget layers. -/
def originalNativeUseAux {v : ℕ} (p : OriginalUsePads v) : UseAuxiliaryPads (Pad (Positions v)) :=
  let K := padComponents (Positions v)
  (fun h => K (p.2.1 h), fun c => {
    lowerInput := fun j => K ((p.2.2 c).lowerInput j)
    firstLeft := fun j => K ((p.2.2 c).firstLeft j)
    firstRight := fun j => K ((p.2.2 c).firstRight j)
    secondLeft := fun j => K ((p.2.2 c).secondLeft j) })

/-- The exact original-pad permutation gives each native physical packet its
key at consumption, even if that packet was an earlier gate's output. -/
theorem nativeUseGroupMeasuredPads_eq_original {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v) (g : NativeUseGroup) :
    let a := originalUsePadEquiv split tr π b.1 b.2.1 b.2.2 p
    g.componentPads v a.2.1 =
      nativeUseGroupMeasuredPads split tr π b (originalNativeUseKeys p) (originalNativeUseAux p) g := by
  let K := padComponents (Positions v)
  let key := originalNativeUseKeys p
  let T := useKeyTables split tr π b.1 b.2.1 b.2.2 p.1
  let traj := useKeyTrajectory split tr π b.1 b.2.1 b.2.2
  have hPark (s : UseParkedSlot) : K (T.2 s) = traj key (useLiveSlots.symm (.inr s)) := by
    change K (K.symm (traj key (useLiveSlots.symm (.inr s)))) = _
    rw [Equiv.apply_symm_apply]
  cases g with
  | hadamard h =>
    change (K (T.2 (.inr (.inl h))),K (p.2.1 h)) =
      (nativeUsePreGroupKeys split tr π b key (.hadamard h) (useWire (![5,1,1,2] h)), K (p.2.1 h))
    refine Prod.ext ((hPark (.inr (.inl h))).trans ?_) rfl
    exact useKeyTrajectory_hChronologicalConsumed split tr π b.1 b.2.1 b.2.2 key h
  | direct d =>
    change K (T.2 (.inl d.rev)) =
      nativeUsePreGroupKeys split tr π b key (.direct d) (useWire (Fin.natAdd 3 d.rev))
    exact (hPark (.inl d.rev)).trans (cvqcPrivate14_directGroup_preKey_eq split tr π b key d)
  | controlled c =>
    let pre := nativeUsePreGroupKeys split tr π b key (.controlled c)
    have hC (j : Fin 2) : K (T.2 (.inr (.inr (c,tr.symm (false,j))))) =
        pre (useWire (![![0,0,1] c, ![1,2,2] c] j)) := by
      refine (hPark (.inr (.inr (c,tr.symm (false,j))))).trans ?_
      have h := useKeyTrajectory_controlledChronologicalConsumed split tr π b.1 b.2.1 b.2.2 key c
      fin_cases j
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    change
      ((fun i => K ((match split i with
        | .inl j => (if (tr j).1 then (p.2.2 c).lowerInput (tr j).2 else T.2 (.inr (.inr (c,j))),
          (p.2.2 c).firstLeft j)
        | .inr j => ((p.2.2 c).firstRight j,(p.2.2 c).secondLeft j)).1)),
       fun i => K ((match split i with
        | .inl j => (if (tr j).1 then (p.2.2 c).lowerInput (tr j).2 else T.2 (.inr (.inr (c,j))),
          (p.2.2 c).firstLeft j)
        | .inr j => ((p.2.2 c).firstRight j,(p.2.2 c).secondLeft j)).2)) =
      nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 c) pre (![0,0,1] c) (![1,2,2] c)
    apply Prod.ext
    · funext i
      cases hs : split i with
      | inl j =>
        simp only [nativeControlledReadKeys, hs, originalNativeUseAux, K]
        cases hb : (tr j).1 with
        | false =>
          have hj : tr.symm (false,(tr j).2) = j := by
            apply tr.injective
            rw [Equiv.apply_symm_apply]
            exact Prod.ext hb.symm rfl
          simpa only [hb, Bool.false_eq_true, if_false, hj, K] using hC (tr j).2
        | true => simp only [if_true]
      | inr j => simp only [nativeControlledReadKeys, hs, originalNativeUseAux, K]
    · funext i
      cases hs : split i <;> simp only [nativeControlledReadKeys, hs, originalNativeUseAux, K]

/-- Each flattened cut gets exactly the physical word pad used by the original
verifier, with no dependence on how the full prover operation is factored. -/
theorem originalUseGroupedPadEquiv_physicalPad {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : Fin 14 → UseDecodedRecord)
    (p : Fin 14 → OriginalUsePads v) (cut : Fin (14 * 10)) :
    let i : Fin 14 := (finProdFinEquiv.symm cut : Fin 14 × Fin 10).1
    let g := nativeUseLayerGroup cut
    let measured := nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i))
      (originalNativeUseAux (p i)) g
    g.physicalWordPad v measured =
      (originalUseGroupedPadEquiv split tr π (fun j => (b j).1)
        (fun j => (b j).2.1) (fun j => (b j).2.2) p).2.1 cut := by
  let i : Fin 14 := (finProdFinEquiv.symm cut : Fin 14 × Fin 10).1
  let g := nativeUseLayerGroup cut
  let original := originalUsePadEquiv split tr π (b i).1 (b i).2.1 (b i).2.2 (p i)
  refine (congrArg (g.physicalWordPad v)
    (nativeUseGroupMeasuredPads_eq_original split tr π (b i) (p i) g).symm).trans ?_
  exact nativeUseGroup_physicalWordPad_eq_packed v original.2.1 g

/-- The native verifier accepts exactly the complete selected raw history
tested by all 140 loaded matrix cuts with their reindexed original pads.
This holds for arbitrary malicious matrices on each cut's live reference. -/
theorem decodeNativeUseLayer_eq_some_iff_groupRounds {v : ℕ}
    {Out Ref : Fin (14 * 10) → Type*} [∀ k, Fintype (Ref k)] [∀ k, DecidableEq (Ref k)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v)
    (b : Fin 14 → UseDecodedRecord) (p : Fin 14 → OriginalUsePads v)
    (M : ∀ k : Fin (14 * 10), let g := nativeUseLayerGroup k
      Matrix ((Fin (g.width v) → ZMod 2) × Out k)
        ((Fin (g.width v) → ZMod 2) × g.survivingBasis v (Ref k)) ℂ) :
    (∀ i, decodeNativeUse split tr π (originalNativeUseAux (p i))
      (originalNativeUseKeys (p i)) (raw i) = some (b i)) ↔
    ∀ k : Fin (14 * 10),
      let i : Fin 14 := (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      let g := nativeUseLayerGroup k
      let a := loadedNativeUseRound (Ref := Ref k) (Out := Out k) v split tr π g (raw i) (b i) (M k)
      let key : (Fin (g.width v) → ZMod 2) × (Fin (g.width v) → ZMod 2) :=
        (originalUseGroupedPadEquiv split tr π (fun j => (b j).1)
        (fun j => (b j).2.1) (fun j => (b j).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw := by
  let valid (i : Fin 14) (g : NativeUseGroup) :=
    g.verifierAccepts v π (raw i) (b i)
      (nativeUseGroupMeasuredPads split tr π (b i) (originalNativeUseKeys (p i))
        (originalNativeUseAux (p i)) g)
  have h (k : Fin (14 * 10)) :
      let i : Fin 14 := (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      let g := nativeUseLayerGroup k
      let a := loadedNativeUseRound (Ref := Ref k) (Out := Out k) v split tr π g (raw i) (b i) (M k)
      let key : (Fin (g.width v) → ZMod 2) × (Fin (g.width v) → ZMod 2) :=
        (originalUseGroupedPadEquiv split tr π (fun j => (b j).1)
        (fun j => (b j).2.1) (fun j => (b j).2.2) p).2.1 k
      a.raw + key.1 ∈ a.accept a.raw ↔ valid i g := by
    dsimp only
    rw [← originalUseGroupedPadEquiv_physicalPad split tr π b p k]
    exact loadedNativeUseRound_accept v split tr π _ _ _ (M k) _
  constructor
  · intro accept k
    exact (h k).2 ((decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).1 (accept _) _)
  · intro accept i
    apply (decodeNativeUse_eq_some_iff_groups split tr π _ _ _ _).2
    intro g
    let k : Fin (14 * 10) := finProdFinEquiv (i,nativeUseGroupEquiv.symm g)
    have accepted := (h k).1 (accept k)
    change valid (finProdFinEquiv.symm k : Fin 14 × Fin 10).1
      (nativeUseGroupEquiv (finProdFinEquiv.symm k : Fin 14 × Fin 10).2) at accepted
    simpa only [k, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using accepted

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeMeasuredPadTransport


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private theorem cvqcPrivate15_useReportWord_dot (v : ℕ) (p q : Report v) :
    useReportWord v p ⬝ᵥ useReportWord v q = p ⬝ᵥ q :=
  Equiv.sum_comp finProdFinEquiv.symm (fun i => p i * q i)

private theorem cvqcPrivate15_useReportWord_add (v : ℕ) (p q : Report v) :
    useReportWord v (p + q) = useReportWord v p + useReportWord v q := rfl

/-- Move an original direct packet pad through the actual prescribed X or Z
measurement on arbitrary entangled amplitudes. Only a pad-dependent global
phase is removed by passing to dyads. -/
theorem nativeDirectRead_pad_transport {Ref : Type*} (v : ℕ)
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (ψ : Report v → Ref → ℂ) (raw : Report v) (r : Ref) :
    basis.amplitude (encrypt π p ψ) raw r =
      PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
        measuredBasisPad (directWordPad v basis p)
          (fun x => basis.amplitude ψ ((useReportWord v).symm x.1 ∘ π) x.2) (useReportWord v raw,r) := by
  let p₀ := (padComponents (Positions v)).symm p
  let k := useBasisPad v basis p₀
  have h := useBasisPad_amplitude v basis π p₀ ψ raw r
  change basis.amplitude (encrypt π ((padComponents (Positions v)) p₀) ψ) raw r =
    PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) * _
  simp only [p₀, Equiv.apply_symm_apply] at h ⊢
  rw [h]
  change PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
      (PauliBinary.sign (k.2 ⬝ᵥ (raw + k.1)) * basis.amplitude ψ ((raw + k.1) ∘ π) r) =
    PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) *
      (PauliBinary.sign (useReportWord v k.2 ⬝ᵥ (useReportWord v raw + useReportWord v k.1)) *
        basis.amplitude ψ ((useReportWord v).symm (useReportWord v raw + useReportWord v k.1) ∘ π) r)
  rw [← cvqcPrivate15_useReportWord_add, cvqcPrivate15_useReportWord_dot, Equiv.symm_apply_apply]

private theorem cvqcPrivate15_packBellWords_dot (v n : ℕ) (p q : Fin n → BellRecord v) :
    packBellWords v n p ⬝ᵥ packBellWords v n q =
      ∑ i, ((p i).1 ⬝ᵥ (q i).1 + (p i).2 ⬝ᵥ (q i).2) := by
  let e : Fin n × Fin (3 * 7 ^ v + 3 * 7 ^ v) ≃ Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) :=
    finProdFinEquiv
  let f : Fin (3 * 7 ^ v) ⊕ Fin (3 * 7 ^ v) ≃ Fin (3 * 7 ^ v + 3 * 7 ^ v) :=
    finSumFinEquiv
  unfold dotProduct
  rw [← Equiv.sum_comp e (fun j => (packBellWords v n p) j * (packBellWords v n q) j),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp f (fun j => (packBellWords v n p) (e (i,j)) * (packBellWords v n q) (e (i,j))),
    Fintype.sum_sum_type]
  simp only [packBellWords, Equiv.coe_fn_mk, e, f, Equiv.symm_apply_apply]
  exact congrArg₂ (· + ·) (cvqcPrivate15_useReportWord_dot v (p i).1 (q i).1)
    (cvqcPrivate15_useReportWord_dot v (p i).2 (q i).2)

private theorem cvqcPrivate15_sign_sum {I : Type*} [Fintype I] (x : I → ZMod 2) :
    PauliBinary.sign (∑ i, x i) = ∏ i, PauliBinary.sign (x i) := by
  classical
  refine Finset.induction_on Finset.univ ?_ ?_
  · simp [PauliBinary.sign_zero]
  · intro u s hu ih
    rw [Finset.sum_insert hu, Finset.prod_insert hu, PauliBinary.sign_add, ih]

/-- Transport both pads through each actual Bell CNOT and its X/Z reads.
The full initial reference can contain every future loaded resource, and the
retained raw report remains in original physical packet coordinates. -/
theorem nativeBellRead_pad_transport {Ref : Type*} (v n : ℕ)
    (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (ψ : (Fin n → BellRecord v) → Ref → ℂ) (raw : Fin n → BellRecord v) (r : Ref) :
    measureRawPairs v n (encryptBellPackets v n π p q ψ) raw r =
      PauliBinary.sign (∑ i, let P := (cnotPadUpdate (p i) (q i)).1; P.x ⬝ᵥ P.z) *
        measuredBasisPad (physicalBellWordPad v n p q)
          (fun x => measureRawPairs v n ψ (fun i =>
            let a := (packBellWords v n).symm x.1 i
            (a.1 ∘ π,a.2 ∘ π)) x.2) (packBellWords v n raw,r) := by
  rw [measureRawPairs_orientedPads]
  let P i := (cnotPadUpdate (p i) (q i)).1
  let Q i := (cnotPadUpdate (p i) (q i)).2
  let k := physicalBellWordPad v n p q
  let y := packBellWords v n raw + k.1
  change (∏ i, PauliBinary.sign ((raw i).1 ⬝ᵥ (P i).x) *
      PauliBinary.sign ((Q i).z ⬝ᵥ ((raw i).2 + (Q i).x))) * _ =
    PauliBinary.sign (∑ i, (P i).x ⬝ᵥ (P i).z) *
      (PauliBinary.sign (k.2 ⬝ᵥ y) * measureRawPairs v n ψ
        (fun i => let a := (packBellWords v n).symm y i; (a.1 ∘ π,a.2 ∘ π)) r)
  rw [physicalBellWordPad_orient v n π p q raw, ← mul_assoc]
  apply congrArg (· * measureRawPairs v n ψ (orientBellReports π p q raw) r)
  have h1 : k.1 = packBellWords v n (fun i => ((P i).z,(Q i).x)) := by
    rfl
  have h2 : k.2 = packBellWords v n (fun i => ((P i).x,(Q i).z)) := by
    rfl
  rw [show y = packBellWords v n raw + k.1 from rfl, h1, ← packBellWords_add, h2,
    cvqcPrivate15_packBellWords_dot, cvqcPrivate15_sign_sum, cvqcPrivate15_sign_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, PauliBinary.sign_add, dotProduct_add]
  rw [dotProduct_comm (P i).x (raw i).1]
  let θ := PauliBinary.sign ((P i).x ⬝ᵥ (P i).z)
  have h (u : ZMod 2) : u + u = 0 := (by decide : ∀ u : ZMod 2, u + u = 0) u
  have unit : θ * θ = 1 := by
    dsimp only [θ]
    rw [← PauliBinary.sign_add, h, PauliBinary.sign_zero]
  calc
    _ = (θ * θ) * (PauliBinary.sign ((raw i).1 ⬝ᵥ (P i).x) *
        (PauliBinary.sign ((Q i).z ⬝ᵥ (raw i).2) * PauliBinary.sign ((Q i).z ⬝ᵥ (Q i).x))) := by
      rw [unit, one_mul]
    _ = _ := by
      dsimp only [θ]
      ring

private abbrev cvqcPrivate15_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate15_Key (m : ℕ) := cvqcPrivate15_Word m × cvqcPrivate15_Word m

private theorem cvqcPrivate15_rawWord_mulVec_retainedPaddedBranch {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate15_Word m × B) (cvqcPrivate15_Word m × A) ℂ) (p : cvqcPrivate15_Key m) (raw : cvqcPrivate15_Word m)
    (ψ : cvqcPrivate15_Word m × A → ℂ) :
    (fun b => (M *ᵥ measuredBasisPad p ψ) (raw,b)) =
      retainedPaddedBranch M (raw + p.1) p *ᵥ ψ := by
  funext b
  let e := (Equiv.addRight p.1).prodCongr (Equiv.refl A)
  let f := fun x => M (raw,b) x * measuredBasisPad p ψ x
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl
  intro x _
  have hh : p.1 + p.1 = 0 := funext fun j =>
    (by decide : ∀ z : ZMod 2, z + z = 0) (p.1 j)
  change M (raw,b) (x.1 + p.1,x.2) *
    (PauliBinary.sign (p.2 ⬝ᵥ (x.1 + p.1 + p.1)) * ψ (x.1 + p.1 + p.1,x.2)) =
      M (raw + p.1 + p.1,b) (x.1 + p.1,x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * ψ x
  simp only [add_assoc, hh, add_zero, mul_assoc]

private theorem cvqcPrivate15_cutAmplitudeDensity_mulVec {A B : Type*} [Fintype A]
    (K : Matrix B A ℂ) (ψ : A → ℂ) :
    amplitudeDensity (K *ᵥ ψ) = K * amplitudeDensity ψ * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit, Matrix.vecMulVec_eq Unit, ← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol, Matrix.replicateCol_mulVec, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Exact accepted physical output at the retained original raw word. The
incoming outer operator moves through the native transport, freshly consumed
pad signs cancel, and each Fourier coefficient stays outside the sum of all
compatible hidden measurements. Future pads may be held fixed in prepared. -/
theorem loadedRawRead_sharedResidual {m : ℕ} {C A B : Type*}
    [Fintype C] [Fintype A] [DecidableEq C] [DecidableEq A]
    (W : Matrix (cvqcPrivate15_Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate15_Word m × B) (cvqcPrivate15_Word m × A) ℂ)
    (accept : cvqcPrivate15_Word m → Finset (cvqcPrivate15_Word m)) (raw : cvqcPrivate15_Word m)
    (seed : cvqcPrivate15_Key m → C → ℂ) (prepared : cvqcPrivate15_Word m × A → ℂ)
    (phase : cvqcPrivate15_Key m → ZMod 2)
    (hPrep : ∀ p, W *ᵥ seed p = PauliBinary.sign (phase p) • measuredBasisPad p prepared) :
    let J := M * (W * G * Wᴴ)
    (Fintype.card (cvqcPrivate15_Key m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate15_Key m, if raw + p.1 ∈ accept raw then
        amplitudeDensity (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b))
      else 0) =
    ∑ q : cvqcPrivate15_Key m, let R₀ := retainedPauliResidual (keepMeasuredWord J) q raw
      R₀ * (∑ y ∈ accept raw, let L := measuredWordSlice (A := A) (y + q.1)
        L * amplitudeDensity prepared * Lᴴ) * R₀ᴴ := by
  let J := M * (W * G * Wᴴ)
  let idMat : Matrix (cvqcPrivate15_Word m × A) (cvqcPrivate15_Word m × A) ℂ := 1
  let ρ := amplitudeDensity prepared
  have hEach (p : cvqcPrivate15_Key m) : (if raw + p.1 ∈ accept raw then
      amplitudeDensity (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b)) else 0) =
      acceptingPhysicalRoundAt idMat (keepMeasuredWord J) accept raw p ρ := by
    rw [acceptingPhysicalRoundAt_keepMeasuredWord]
    by_cases h : raw + p.1 ∈ accept raw
    · rw [if_pos h, if_pos h]
      have he := carriedOperator_transport W hW G M (seed p)
      have hAmplitude : (fun b => (M *ᵥ (W *ᵥ (G *ᵥ seed p))) (raw,b)) =
          PauliBinary.sign (phase p) • (retainedPaddedBranch J (raw + p.1) p *ᵥ prepared) := by
        rw [← he, hPrep p, Matrix.mulVec_smul]
        exact congrArg (PauliBinary.sign (phase p) • ·)
          (cvqcPrivate15_rawWord_mulVec_retainedPaddedBranch J p raw prepared)
      rw [hAmplitude, amplitudeDensity_sign, cvqcPrivate15_cutAmplitudeDensity_mulVec]
      simp only [idMat, Matrix.mul_one, ρ]
    · simp only [if_neg h]
  calc
    _ = acceptingPhysicalRound idMat (keepMeasuredWord J) accept raw ρ := by
      rw [acceptingPhysicalRound_average]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hEach]
    _ = acceptingTwirlRound idMat (keepMeasuredWord J) accept raw ρ := by
      rw [acceptingPhysicalRound_eq_twirl]
    _ = _ := by
      simpa only [idMat, Matrix.mul_one] using
        acceptingTwirlRound_sharedResidual idMat (keepMeasuredWord J) accept raw ρ

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZLoadedPacketRouting


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary Distillation
open scoped Matrix Classical

private noncomputable def cvqcPrivate16_phaseAt {v : ℕ} (p : Pad (Positions v)) (a : Report v) : ℂ :=
  PauliBinary.sign (p.z ⬝ᵥ (a + p.x))

private theorem cvqcPrivate16_updatePhase_product {v n : ℕ} (keys : RegisterKeys v n) (i : Fin n)
    (q : Pad (Positions v)) (a : RegisterBasis v n) (b : Report v) :
    cvqcPrivate16_phaseAt q (a i) * (∏ j, cvqcPrivate16_phaseAt (keys j) (Function.update a i b j)) =
      cvqcPrivate16_phaseAt (keys i) b * (∏ j, cvqcPrivate16_phaseAt (Function.update keys i q j) (a j)) := by
  let f (j : Fin n) := cvqcPrivate16_phaseAt (keys j) (Function.update a i b j)
  let g (j : Fin n) := cvqcPrivate16_phaseAt (Function.update keys i q j) (a j)
  have hEq : (∏ j ∈ Finset.univ.erase i, f j) = ∏ j ∈ Finset.univ.erase i, g j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn := (Finset.mem_erase.mp hj).1
    simp only [f, g, Function.update_of_ne hn]
  change cvqcPrivate16_phaseAt q (a i) * (∏ j, f j) = cvqcPrivate16_phaseAt (keys i) b * (∏ j, g j)
  rw [← Finset.prod_erase_mul _ f (Finset.mem_univ i), hEq,
    ← Finset.prod_erase_mul _ g (Finset.mem_univ i)]
  simp only [f, g, Function.update_self]
  ring

private theorem cvqcPrivate16_updateRawWords {v n : ℕ} (keys : RegisterKeys v n) (i : Fin n)
    (q : Pad (Positions v)) (a : RegisterBasis v n) (b : Report v)
    (π : Equiv.Perm (Positions v)) :
    (fun j => rawZIndex π (keys j) (Function.update a i b j)) =
    Function.update (fun j => rawZIndex π (Function.update keys i q j) (a j)) i
      (rawZIndex π (keys i) b) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

/-- Loading H reroutes the outgoing data pad to the actual fresh right
endpoint, independently of any entanglement in the input packets. -/
theorem loadedHadamardPreparation_pad_routing {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n)
    (left right : Pad (Positions v)) (keys : RegisterKeys v n)
    (ψ : LoadedHadamardBasis v n Ref → ℂ)
    (w : Fin 1 → BellRecord v) (s : RegisterBasis v n × Ref) :
    (loadedHadamardPreparation v n i Ref *ᵥ (fun x : LoadedHadamardBasis v n Ref =>
      encryptPair π left right (fun u d (a : RegisterBasis v n × Ref) =>
        applyRegisterPads π keys (fun y r => ψ ((u,d),y,r)) a.1 a.2) x.1.1 x.1.2 x.2)) (w,s) =
    encryptBellPackets v 1 π (fun _ => keys i) (fun _ => left) (fun x a =>
      applyRegisterPads π (Function.update keys i right)
        (fun y r => ψ (((x 0).2,y i),Function.update y i (x 0).1,r)) a.1 a.2) w s := by
  rw [loadedHadamardPreparation_apply]
  simp only [encryptPair, encryptBellPackets, applyRegisterPads, applyPacketPads, Fin.prod_univ_one,
    PauliBinary.sign_add, Function.update_self]
  rw [cvqcPrivate16_updateRawWords keys i right s.1 (w 0).1 π]
  let z := ψ ((rawZIndex π left (w 0).2,rawZIndex π right (s.1 i)),
    Function.update (fun j => rawZIndex π (Function.update keys i right j) (s.1 j)) i
      (rawZIndex π (keys i) (w 0).1),s.2)
  change (cvqcPrivate16_phaseAt left (w 0).2 * cvqcPrivate16_phaseAt right (s.1 i)) *
      ((∏ j, cvqcPrivate16_phaseAt (keys j) (Function.update s.1 i (w 0).1 j)) * z) =
    (cvqcPrivate16_phaseAt (keys i) (w 0).1 * cvqcPrivate16_phaseAt left (w 0).2) *
      ((∏ j, cvqcPrivate16_phaseAt (Function.update keys i right j) (s.1 j)) * z)
  calc
    _ = (cvqcPrivate16_phaseAt left (w 0).2 *
      (cvqcPrivate16_phaseAt right (s.1 i) * ∏ j, cvqcPrivate16_phaseAt (keys j) (Function.update s.1 i (w 0).1 j))) * z := by ring
    _ = _ := by rw [cvqcPrivate16_updatePhase_product keys i right s.1 (w 0).1]; ring

private abbrev cvqcPrivate16_OffControl {n : ℕ} (select : Fin 2 ↪ Fin n) := {j : Fin n // j ∉ Set.range select}

private theorem cvqcPrivate16_controlledPhases_relabel {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (slot : Fin 2 ↪ Fin 8 × Bool) (P Q : Fin 8 → Pad (Positions v))
    (keys : RegisterKeys v n) (hk : packetData P Q ∘ slot = keys ∘ select)
    (w : Fin 8 → BellRecord v) (rest : cvqcPrivate16_OffControl select → Report v) :
    let pad := packetData P Q
    let a := packetData (fun j => (w j).1) (fun j => (w j).2)
    let data := (selectedRegister select (Report v)).symm (a ∘ slot,rest)
    (∏ j : BellResourceSite slot, cvqcPrivate16_phaseAt (pad j.1) (a j.1)) *
      (∏ j, cvqcPrivate16_phaseAt (keys j) (data j)) =
      (∏ j : Fin 8, cvqcPrivate16_phaseAt (P j) (w j).1 * cvqcPrivate16_phaseAt (Q j) (w j).2) *
        (∏ j : cvqcPrivate16_OffControl select, cvqcPrivate16_phaseAt (keys j.1) (rest j)) := by
  dsimp only
  let pad := packetData P Q
  let a := packetData (fun j => (w j).1) (fun j => (w j).2)
  let data := (selectedRegister select (Report v)).symm (a ∘ slot,rest)
  let E : Fin 2 ⊕ BellResourceSite slot ≃ Fin 8 × Bool :=
    ((Equiv.ofInjective slot slot.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.sumCompl fun j => j ∈ Set.range slot)
  let f (j : Fin 8 × Bool) := cvqcPrivate16_phaseAt (pad j) (a j)
  have hProd : (∏ j : Fin 8 × Bool, f j) =
      ∏ j : Fin 8, cvqcPrivate16_phaseAt (P j) (w j).1 * cvqcPrivate16_phaseAt (Q j) (w j).2 := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    rw [Fintype.prod_bool]
    exact mul_comm _ _
  have hSite : (∏ j : Fin 8 × Bool, f j) =
      (∏ j : Fin 2, f (slot j)) * (∏ j : BellResourceSite slot, f j.1) := by
    rw [← Equiv.prod_comp E f, Fintype.prod_sum_type]
    rfl
  have hBank :
      (∏ j, cvqcPrivate16_phaseAt (keys j) (data j)) =
      (∏ j : Fin 2, f (slot j)) * (∏ j : cvqcPrivate16_OffControl select, cvqcPrivate16_phaseAt (keys j.1) (rest j)) := by
    rw [← Equiv.prod_comp (selectedBankSplit select) (fun j => cvqcPrivate16_phaseAt (keys j) (data j)),
      Fintype.prod_sum_type]
    simp only [selectedBankSplit_chosen, selectedBankSplit_remaining, data,
      selectedRegister_symm_used, selectedRegister_symm_unused]
    have hKeys (j : Fin 2) : keys (select j) = pad (slot j) := (congrFun hk j).symm
    simp only [hKeys, f]
    rfl
  change (∏ j : BellResourceSite slot, f j.1) * (∏ j, cvqcPrivate16_phaseAt (keys j) (data j)) = _
  rw [← hProd, hSite, hBank]
  ring

private theorem cvqcPrivate16_controlledWords_relabel {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (slot : Fin 2 ↪ Fin 8 × Bool) (P Q : Fin 8 → Pad (Positions v))
    (keys : RegisterKeys v n) (hk : packetData P Q ∘ slot = keys ∘ select)
    (π : Equiv.Perm (Positions v)) (w : Fin 8 → BellRecord v)
    (rest : cvqcPrivate16_OffControl select → Report v) :
    let a := packetData (fun j => (w j).1) (fun j => (w j).2)
    let a' := packetData (fun j => rawZIndex π (P j) (w j).1)
      (fun j => rawZIndex π (Q j) (w j).2)
    let data := (selectedRegister select (Report v)).symm (a ∘ slot,rest)
    (fun j => rawZIndex π (keys j) (data j)) =
      (selectedRegister select (Report v)).symm (a' ∘ slot,fun j => rawZIndex π (keys j.1) (rest j)) := by
  dsimp only
  apply (selectedRegister select (Report v)).injective
  refine Prod.ext ?_ ?_
  · funext j
    simp only [selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply,
      selectedRegister_symm_used]
    have hp := (congrFun hk j).symm
    change keys (select j) = packetData P Q (slot j) at hp
    rw [hp]
    rcases hs : slot j with ⟨u,b⟩
    cases b <;> rfl
  · simp only [selectedRegister_apply_unused, Equiv.apply_symm_apply, selectedRegister_symm_unused]

/-- Route the original data and all actually loaded controlled auxiliary
pads to their measured and surviving coordinates, with arbitrary joint
amplitudes on both upper and lower targets and the entire reference. -/
theorem loadedControlledPreparation_pad_routing {Ref : Type*} [Fintype Ref] {n : ℕ}
    (v : ℕ) (select : Fin 2 ↪ Fin n) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (P Q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v))
    (keys : RegisterKeys v n)
    (hk : packetData P Q ∘ controlledInputSites split tr = keys ∘ select)
    (ψ : LoadedControlledBasis v (n := n) split tr Ref → ℂ) (w : Fin 8 → BellRecord v)
    (s : LoadedControlledSurvivors v select Ref) :
    let slot := controlledInputSites split tr
    let resourceKeys := fun j : BellResourceSite slot => packetData P Q j.1
    (loadedControlledPreparation v select split tr Ref *ᵥ
      (fun x : LoadedControlledBasis v (n := n) split tr Ref =>
        applyPacketPads π resourceKeys (fun u (_ : Unit) =>
          applyPacketPads π output (fun y (_ : Unit) =>
            applyRegisterPads π keys (fun z r => ψ ((u,y),z,r)) x.2.1 x.2.2) x.1.2 ())
          x.1.1 ())) (w,s) =
      encryptBellPackets v 8 π P Q (fun a out =>
        let packet := packetData (fun j => (a j).1) (fun j => (a j).2)
        applyPacketPads π output (fun y (_ : Unit) =>
          applyPacketPads π (fun j : cvqcPrivate16_OffControl select => keys j.1)
            (fun u r => ψ ((fun j => packet j.1,y),
              (selectedRegister select (Report v)).symm (packet ∘ slot,u),r))
            out.2.1 out.2.2) out.1 ()) w s := by
  dsimp only
  rw [loadedControlledPreparation_apply]
  let slot := controlledInputSites split tr
  let pad := packetData P Q
  let a := packetData (fun j => (w j).1) (fun j => (w j).2)
  let a' := packetData (fun j => rawZIndex π (P j) (w j).1) (fun j => rawZIndex π (Q j) (w j).2)
  let data := (selectedRegister select (Report v)).symm (a ∘ slot,s.2.1)
  have hResource (j : BellResourceSite slot) :
      rawZIndex π (pad j.1) (a j.1) = a' j.1 := by
    rcases hj : j.1 with ⟨i,b⟩
    cases b <;> rfl
  have hData := cvqcPrivate16_controlledWords_relabel select slot P Q keys hk π w s.2.1
  have hPhases := cvqcPrivate16_controlledPhases_relabel select slot P Q keys hk w s.2.1
  simp only [applyRegisterPads, applyPacketPads, encryptBellPackets, PauliBinary.sign_add]
  change (∏ j : BellResourceSite slot, cvqcPrivate16_phaseAt (pad j.1) (a j.1)) *
      ((∏ j, cvqcPrivate16_phaseAt (output j) (s.1 j)) *
        ((∏ j, cvqcPrivate16_phaseAt (keys j) (data j)) *
          ψ ((fun j => rawZIndex π (pad j.1) (a j.1),fun j => rawZIndex π (output j) (s.1 j)),
            (fun j => rawZIndex π (keys j) (data j)),s.2.2))) =
    (∏ j : Fin 8, cvqcPrivate16_phaseAt (P j) (w j).1 * cvqcPrivate16_phaseAt (Q j) (w j).2) *
      ((∏ j, cvqcPrivate16_phaseAt (output j) (s.1 j)) *
        ((∏ j : cvqcPrivate16_OffControl select, cvqcPrivate16_phaseAt (keys j.1) (s.2.1 j)) *
          ψ ((fun j => a' j.1,fun j => rawZIndex π (output j) (s.1 j)),
            (selectedRegister select (Report v)).symm (a' ∘ slot,fun j => rawZIndex π (keys j.1) (s.2.1 j)),
              s.2.2)))
  rw [show (fun j : BellResourceSite slot => rawZIndex π (pad j.1) (a j.1)) = (fun j => a' j.1)
    from funext hResource, hData]
  have hS (u b c z : ℂ) : u * (b * (c * z)) = (u * c) * (b * z) := by ring
  rw [hS, hS, hPhases]

/-- The final addressed X/Z packet separates from all surviving encrypted
packets with exactly the original last wire's independent pad. -/
theorem lastPacketPreparation_pad_routing {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (n + 1))
    (ψ : RegisterBasis v (n+1) → Ref → ℂ) (raw : Report v) (s : RegisterBasis v n × Ref) :
    (lastPacketPreparation v n Ref *ᵥ (fun x => applyRegisterPads π keys ψ x.1 x.2)) (raw,s) =
      encrypt π (keys (Fin.last n)) (fun b out =>
        applyRegisterPads π (keys ∘ Fin.castSucc) (fun y r => ψ (Fin.snoc y b) r) out.1 out.2) raw s := by
  rw [lastPacketPreparation_apply]
  simp only [applyRegisterPads, applyPacketPads, encrypt, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last, Function.comp_apply]
  let input : RegisterBasis v (n + 1) := Fin.snoc s.1 raw
  let upper : RegisterBasis v n := fun j => rawZIndex π (keys j.castSucc) (s.1 j)
  let last := rawZIndex π (keys (Fin.last n)) raw
  have h : (fun j => rawZIndex π (keys j) (input j)) = Fin.snoc upper last := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [input, last]
    · simp [input, upper]
  rw [h]
  change ((∏ j : Fin n, cvqcPrivate16_phaseAt (keys j.castSucc) (s.1 j)) * cvqcPrivate16_phaseAt (keys (Fin.last n)) raw) *
      ψ (Fin.snoc upper last) s.2 = cvqcPrivate16_phaseAt (keys (Fin.last n)) raw *
        ((∏ j : Fin n, cvqcPrivate16_phaseAt (keys j.castSucc) (s.1 j)) * ψ (Fin.snoc upper last) s.2)
  ring

/-- The literal loaded Bell matrix satisfies the transport condition of the
shared-residual theorem whenever the prepared Bell slots use the routed
physical pads. The surviving packet amplitudes may remain encrypted. -/
theorem preparePhysicalBellRead_pad_transport {C A : Type*}
    [Fintype C] [Fintype A] [DecidableEq A]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (p q : Fin n → Pad (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (seed : C → ℂ)
    (ψ : (Fin n → BellRecord v) → A → ℂ)
    (hPad : ∀ w a, (P *ᵥ seed) (w,a) = encryptBellPackets v n π p q ψ w a) :
    preparePhysicalBellRead v n (Equiv.refl _) P *ᵥ seed =
      PauliBinary.sign (∑ i, let k := (cnotPadUpdate (p i) (q i)).1; k.x ⬝ᵥ k.z) •
        measuredBasisPad (physicalBellWordPad v n p q) (fun x =>
          measureRawPairs v n ψ (fun i => let a := (packBellWords v n).symm x.1 i;
            (a.1 ∘ π,a.2 ∘ π)) x.2) := by
  funext x
  obtain ⟨word,a⟩ := x
  let raw := (packBellWords v n).symm word
  have hWord : packBellWords v n raw = word := (packBellWords v n).apply_symm_apply word
  have hLoad : (fun w a => (P *ᵥ seed) (w,a)) = encryptBellPackets v n π p q ψ :=
    funext fun w => funext (hPad w)
  rw [← hWord, preparePhysicalBellRead_apply_physicalReport, sequentialBellReads_eq_measureRawPairs, hLoad]
  simpa only [Pi.smul_apply, smul_eq_mul] using nativeBellRead_pad_transport v n π p q ψ raw a

/-- The same literal loaded transport condition for a direct X or Z read. -/
theorem preparePhysicalDirectRead_pad_transport {C A : Type*}
    [Fintype C] [Fintype A] [DecidableEq A]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (P : Matrix (Report v × A) C ℂ) (seed : C → ℂ) (ψ : Report v → A → ℂ)
    (hPad : ∀ w a, (P *ᵥ seed) (w,a) = encrypt π p ψ w a) :
    preparePhysicalDirectRead v basis (Equiv.refl _) P *ᵥ seed =
      PauliBinary.sign (if basis = .x then p.x ⬝ᵥ p.z else 0) •
        measuredBasisPad (directWordPad v basis p) (fun x =>
          basis.amplitude ψ ((useReportWord v).symm x.1 ∘ π) x.2) := by
  funext x
  obtain ⟨word,a⟩ := x
  let raw := (useReportWord v).symm word
  have hWord : useReportWord v raw = word := (useReportWord v).apply_symm_apply word
  have hLoad : (fun w a => (P *ᵥ seed) (w,a)) = encrypt π p ψ := funext fun w => funext (hPad w)
  rw [← hWord, preparePhysicalDirectRead_apply_physicalReport, hLoad]
  simpa only [Pi.smul_apply, smul_eq_mul] using nativeDirectRead_pad_transport v basis π p ψ raw a

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLoadedBudget


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private theorem cvqcPrivate17_mul_two_sided_unitary {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (U : Matrix C B ℂ) (P : Matrix B A ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) :
    (U * P)ᴴ * (U * P) = 1 ∧ (U * P) * (U * P)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U,
      hU.1, Matrix.one_mul, hP.1]
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᴴ,
      hP.2, Matrix.one_mul, hU.2]

private theorem cvqcPrivate17_unitary_reindex_rows {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (e : C ≃ B) (U : Matrix B A ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    let M := U.submatrix e id
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  dsimp only
  constructor
  · rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_id_id, hU.1]
  · rw [Matrix.conjTranspose_submatrix]
    calc
      _ = (U * Uᴴ).submatrix e e := by
        simpa only [Equiv.coe_refl] using Matrix.submatrix_mul_equiv U Uᴴ e (Equiv.refl _) e
      _ = _ := by rw [hU.2, Matrix.submatrix_one_equiv]

private theorem cvqcPrivate17_unitary_tensorIdentity {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] (U : Matrix B A ℂ)
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) :
    let M := U ⊗ₖ (1 : Matrix C C ℂ)
    Mᴴ * M = 1 ∧ M * Mᴴ = 1 := by
  dsimp only
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hU.1, hU.2, Matrix.one_mul, Matrix.one_kronecker_one, and_self]

private def cvqcPrivate17_permutePhysicalPacket {v : ℕ} (π : Equiv.Perm (Positions v)) : Equiv.Perm (Report v) :=
  Equiv.arrowCongr π.symm (Equiv.refl _)

private abbrev cvqcPrivate17_DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2
private abbrev cvqcPrivate17_BellWord (v n : ℕ) := Fin (n * (3 * 7 ^ v + 3 * 7 ^ v)) → ZMod 2

/-- Physical direct cuts remain 2-sided unitary before the read when their
packets are present in the original basis. -/
theorem preparePhysicalDirectRead_unitary {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (v : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (P : Matrix (Report v × A) C ℂ) (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) :
    let W := preparePhysicalDirectRead v basis π P
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  let U := physicalPacketBasisMatrix v basis ⊗ₖ (1 : Matrix A A ℂ)
  let e : cvqcPrivate17_DirectWord v × A ≃ Report v × A :=
    ((useReportWord v).symm.trans (cvqcPrivate17_permutePhysicalPacket π)).prodCongr (Equiv.refl _)
  exact cvqcPrivate17_unitary_reindex_rows e (U * P)
    (cvqcPrivate17_mul_two_sided_unitary U P (cvqcPrivate17_unitary_tensorIdentity _ (physicalPacketBasisMatrix_unitary v basis)) hP)

/-- A full physical Bell cut has the same unitary property, including both
computational-word relabeling and the exact trap permutation. -/
theorem preparePhysicalBellRead_unitary {A C : Type*}
    [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (v n : ℕ) (π : Equiv.Perm (Positions v))
    (P : Matrix ((Fin n → BellRecord v) × A) C ℂ) (hP : Pᴴ * P = 1 ∧ P * Pᴴ = 1) :
    let W := preparePhysicalBellRead v n π P
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  let zero : Fin n → Pad (Positions v) := fun _ => ⟨0,0⟩
  let U := bellReadMatrix v n zero zero ⊗ₖ (1 : Matrix A A ℂ)
  let Pπ : Equiv.Perm (BellRecord v) :=
    (cvqcPrivate17_permutePhysicalPacket π).prodCongr (cvqcPrivate17_permutePhysicalPacket π)
  let e : cvqcPrivate17_BellWord v n × A ≃ (Fin n → BellRecord v) × A :=
    ((packBellWords v n).symm.trans (Equiv.piCongrRight fun _ => Pπ)).prodCongr (Equiv.refl _)
  exact cvqcPrivate17_unitary_reindex_rows e (U * P)
    (cvqcPrivate17_mul_two_sided_unitary U P (cvqcPrivate17_unitary_tensorIdentity _ (bellReadMatrix_unitary v n zero zero)) hP)

private def cvqcPrivate17_lastPacketBasisEquiv (v n : ℕ) (Ref : Type*) :
    Report v × (RegisterBasis v n × Ref) ≃ RegisterBasis v (n+1) × Ref where
  toFun a := (Fin.snoc a.2.1 a.1,a.2.2)
  invFun a := (a.1 (Fin.last n), Fin.init a.1,a.2)
  left_inv a := by simp only [Fin.snoc_last, Fin.init_snoc, Prod.eta]
  right_inv a := by simp only [Fin.snoc_init_self, Prod.eta]

theorem lastPacketPreparation_unitary {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) :
    let W := lastPacketPreparation v n Ref
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
  let e := cvqcPrivate17_lastPacketBasisEquiv v n Ref
  have h : lastPacketPreparation v n Ref = (1 : Matrix (RegisterBasis v (n+1) × Ref)
      (RegisterBasis v (n+1) × Ref) ℂ).submatrix e id := by
    ext row col
    simp only [lastPacketPreparation, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    have hrow : e row = (Fin.snoc row.2.1 row.1,row.2.2) := rfl
    by_cases hr : col = e row <;> simp [← hrow, hr, eq_comm]
  rw [h]
  exact cvqcPrivate17_unitary_reindex_rows e _ (by simp)

/-- For any loaded read isometry, splitting off the computed raw word preserves
the normalized maximally mixed reference and its private auxiliary system.
The matrix need not be square in the original basis labels. -/
theorem loadedRound_reference_transport {m : ℕ} {L₀ L S : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (W : Matrix ((Fin m → ZMod 2) × L) L₀ ℂ)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1) (Ω : Matrix S S ℂ) :
    let e := (Equiv.prodAssoc (Fin m → ZMod 2) L S).symm
    let T := (W ⊗ₖ (1 : Matrix S S ℂ)).submatrix e id
    Tᴴ * T = 1 ∧ T * liveReference L₀ Ω * Tᴴ = extendMeasuredReference m (liveReference L Ω) := by
  let e := (Equiv.prodAssoc (Fin m → ZMod 2) L S).symm
  let U := W ⊗ₖ (1 : Matrix S S ℂ)
  let T := U.submatrix e id
  change Tᴴ * T = 1 ∧ T * liveReference L₀ Ω * Tᴴ = extendMeasuredReference m (liveReference L Ω)
  have hCard : (Fintype.card L₀ : ℂ) = (Fintype.card ((Fin m → ZMod 2) × L) : ℂ) := by
    simpa only [hW.1, hW.2, Matrix.trace_one] using Matrix.trace_mul_comm Wᴴ W
  have hReference : U * liveReference L₀ Ω * Uᴴ = liveReference ((Fin m → ZMod 2) × L) Ω := by
    simp only [U, liveReference, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      hW.2, hCard]
  refine ⟨(cvqcPrivate17_unitary_reindex_rows e U (cvqcPrivate17_unitary_tensorIdentity (C := S) W hW)).1,?_⟩
  calc
    _ = (U * liveReference L₀ Ω * Uᴴ).submatrix e e := by
      dsimp only [T]
      rw [Matrix.conjTranspose_submatrix]
      have hFirst : U.submatrix e id * liveReference L₀ Ω =
          (U * liveReference L₀ Ω).submatrix e id := by
        simpa only [Equiv.coe_refl, Matrix.submatrix_id_id] using
          Matrix.submatrix_mul_equiv U (liveReference L₀ Ω) e (Equiv.refl _) id
      rw [hFirst]
      simpa only [Equiv.coe_refl] using
        Matrix.submatrix_mul_equiv (U * liveReference L₀ Ω) Uᴴ e (Equiv.refl _) e
    _ = _ := by
      rw [hReference]
      exact liveReference_split (Equiv.refl ((Fin m → ZMod 2) × L)) Ω

/-- Close one fully loaded cut under an arbitrary complete contractive
prover operation. The outer Fourier index includes the actual raw report. -/
theorem loadedRound_referenceBudget {m : ℕ} {L₀ L S R : Type*}
    [Fintype L₀] [Fintype L] [Fintype S] [Fintype R]
    [DecidableEq L₀] [DecidableEq L] [DecidableEq S]
    (W : Matrix ((Fin m → ZMod 2) × L) L₀ ℂ)
    (hW : Wᴴ * W = 1 ∧ W * Wᴴ = 1)
    (Ω : Matrix S S ℂ) (hΩ : (liveReference L Ω).PosSemidef)
    (G : Matrix (L₀ × S) (L₀ × S) ℂ)
    (M : Matrix ((Fin m → ZMod 2) × (R × (L × S))) ((Fin m → ZMod 2) × (L × S)) ℂ)
    (hM : IsKrausContraction M) :
    let T := (W ⊗ₖ (1 : Matrix S S ℂ)).submatrix (Equiv.prodAssoc (Fin m → ZMod 2) L S).symm id
    (∑ q : (Fin m → ZMod 2) × (Fin m → ZMod 2), ∑ r : R,
      refMass (liveReference L Ω) (retainedPauliResidual (M * (T * G * Tᴴ)) q r)) ≤
      refMass (liveReference L₀ Ω) G := by
  let h := loadedRound_reference_transport W hW Ω
  exact outerResidual_joint_reference_transport _ h.1 G M hM
    (liveReference L Ω) hΩ (liveReference L₀ Ω) h.2

end QSampVerif.CCZInjection

end


