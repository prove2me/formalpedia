-- Prove2me | Definitions.hex_4c.hex_e9.Def_CVQC_QuantumCircuits_86b4a3e2d9
-- name    : CVQC_QuantumCircuits_86b4a3e2d9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:39:49.762555+00:00
-- url     : https://prove2.me/theorems/4ce9daf6-153f-5f49-a886-0eed09f5a586
-- title:
--   Honest Authenticated Schedule
-- statement:
--   - **Honest Authenticated Schedule.** The desired logical gate action with arbitrary reference. The real compiler's instructions act complex-linearly on the authenticated amplitudes.
--   - **Authenticated CCZ Placement.** The actual three selected data addresses, followed by all spectator addresses without changing their original labels.
--   - **Authenticated Register CNOT.** The selected target line is changed by the selected control line.
--   - **Authenticated Controlled CNOT.** The upper track encoding of the selected actual gadget is exactly the same blockwise physical encoding as the live authenticated register.
--
--   The corresponding formal source files are [Lem_QSampVerif_HonestAuthenticatedSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestAuthenticatedSchedule.lean), [Lem_QSampVerif_AuthenticatedCCZPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedCCZPlacement.lean), [Lem_QSampVerif_AuthenticatedRegisterCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedRegisterCNOT.lean), [Lem_QSampVerif_AuthenticatedControlledCNOT](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedControlledCNOT.lean), [Lem_QSampVerif_AuthenticatedControlledResource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedControlledResource.lean), [Lem_QSampVerif_AuthenticatedRegisterReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedRegisterReadout.lean), [Lem_QSampVerif_HadamardSweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HadamardSweep.lean), [Lem_QSampVerif_AuthenticatedDecodedDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_AuthenticatedDecodedDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HonestAuthenticatedSchedule.lean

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

import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HonestAuthenticatedSchedule


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

/-- The desired logical gate action with arbitrary reference. The real
compiler's instructions act complex-linearly on the authenticated amplitudes. -/
noncomputable def logicalInstruction {Ref : Type*} {n : ℕ} (g : RealInstr n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  match g with
  | .h i => logicalHadamardAt i ψ x r
  | .ccz i j k => if x i && x j && x k then -ψ x r else ψ x r

theorem logicalInstruction_real {Ref : Type*} {n : ℕ} (g : RealInstr n)
    (ψ : Qubits n → Ref → ℝ) (x : Qubits n) (r : Ref) :
    logicalInstruction g (fun b t => (ψ b t : ℂ)) x r = (g.apply (fun b => ψ b r) x : ℂ) := by
  cases g with
  | h i => exact logicalHadamardAt_real i (fun b => ψ b r) x
  | ccz i j k =>
    cases hi : x i <;> cases hj : x j <;> cases hk : x k <;>
      simp [logicalInstruction, RealInstr.apply, hi, hj, hk]

/-- The original report type transmitted to the verifier. -/
abbrev InstructionRawReport (v : ℕ) {n : ℕ} : RealInstr n → Type
  | .h _ => Report v × Report v
  | .ccz _ _ _ => CCZInjection.UseRawRecord v

/-- The branch index includes the original report and, for CCZ, the internal
basis indices tracing out the three unused lower tracks. Those indices are
never transmitted or used for verifier key updates. -/
abbrev InstructionReport (v : ℕ) {n : ℕ} : RealInstr n → Type
  | .h _ => Report v × Report v
  | .ccz _ _ _ => CCZInjection.UseRawRecord v × (Fin 3 → Fin 2 → Report v)

def InstructionReport.original {v n : ℕ} : {g : RealInstr n} → InstructionReport v g → InstructionRawReport v g
  | .h _, raw => raw
  | .ccz _ _ _, branch => branch.1

noncomputable instance {v n : ℕ} (g : RealInstr n) : Fintype (InstructionReport v g) := by
  cases g with
  | h i => exact inferInstanceAs (Fintype (Report v × Report v))
  | ccz i j k => exact inferInstanceAs (Fintype (CCZInjection.UseRawRecord v × (Fin 3 → Fin 2 → Report v)))

private abbrev cvqcPrivate1_CipherState (v n : ℕ) (Ref : Type*) := RegisterBasis v n → Ref → ℂ
private abbrev cvqcPrivate1_PlainState (n : ℕ) (Ref : Type*) := Qubits n → Ref → ℂ

/-- A literal keyed instrument and its semantic witness for one target
instruction. Fresh magic-state and gadget keys are instantiated by the
particular instrument. -/
structure HonestAuthenticatedStep (v n : ℕ) (Ref : Type*) (π : Equiv.Perm (Positions v)) (g : RealInstr n) where
  physical : RegisterKeys v n → InstructionReport v g → cvqcPrivate1_CipherState v n Ref →ₗ[ℂ] cvqcPrivate1_CipherState v n Ref
  update : RegisterKeys v n → InstructionReport v g → Option (RegisterKeys v n)
  scale : RegisterKeys v n → InstructionReport v g → ℂ
  factor : ∀ k raw ψ, physical k raw (encodeRegister v n π k ψ) =
    match update k raw with
    | none => 0
    | some next => scale k raw • encodeRegister v n π next (logicalInstruction g ψ)
  rejectScale : ∀ k raw, update k raw = none → scale k raw = 0
  totalScale : ∀ k, (∑ raw, ‖scale k raw‖ ^ 2) = 1

private noncomputable def cvqcPrivate1_hadamardAtLinear {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) (raw : Report v × Report v) :
    cvqcPrivate1_CipherState v n Ref →ₗ[ℂ] cvqcPrivate1_CipherState v n Ref where
  toFun := physicalHadamardAt v n π i first second raw
  map_add' f g := by
    funext a r
    simp only [physicalHadamardAt, fourier, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext a r
    simp only [physicalHadamardAt, fourier, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h (x : Report v) : PauliBinary.sign (raw.1 ⬝ᵥ x) *
        (c * f (Function.update a i x) r * encryptedHadamardResource v π first second (raw.2+x) (a i)) =
        c * (PauliBinary.sign (raw.1 ⬝ᵥ x) *
          (f (Function.update a i x) r * encryptedHadamardResource v π first second (raw.2+x) (a i))) := by ac_rfl
    simp only [h, ← Finset.mul_sum]
    ac_rfl

/-- The checked H primitive supplies a complete local witness for the honest
logical schedule, with its original two measured strings and exact new key. -/
noncomputable def honestHadamardStep {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin n) (first second : Pad (Positions v)) : HonestAuthenticatedStep v n Ref π (.h i) where
  physical _ := cvqcPrivate1_hadamardAtLinear v n π i first second
  update k raw := (decodeBell v π (k i) first raw).map
    (fun b => Function.update k i (absorbLogicalFrame π second b.1 b.2))
  scale k := authenticatedHadamardScale v π (k i) first second
  factor k raw ψ := by
    funext a r
    have h := physicalHadamardAt_factor v n π k i first second raw ψ a r
    change physicalHadamardAt v n π i first second raw (encodeRegister v n π k ψ) a r = _
    rw [h]
    unfold authenticatedHadamardScale
    cases he : decodeBell v π (k i) first raw <;> rfl
  rejectScale k raw h := by
    have hNone : decodeBell v π (k i) first raw = none := by
      cases he : decodeBell v π (k i) first raw <;> simp [he] at h ⊢
    simp [authenticatedHadamardScale, hNone]
  totalScale k := authenticatedHadamardScale_weight v π (k i) first second

/-- A schedule contains one physically instantiated instrument for every
instruction at its original location. -/
inductive HonestAuthenticatedSchedule (v n : ℕ) (Ref : Type*) (π : Equiv.Perm (Positions v)) :
    List (RealInstr n) → Type _
  | nil : HonestAuthenticatedSchedule v n Ref π []
  | cons {g gs} :
      HonestAuthenticatedStep v n Ref π g → HonestAuthenticatedSchedule v n Ref π gs →
        HonestAuthenticatedSchedule v n Ref π (g :: gs)

/-- Keep each original report and each internal partial-trace index at its
actual instruction position. -/
abbrev InstructionRecords (v : ℕ) {n : ℕ} : List (RealInstr n) → Type
  | [] => Unit
  | g :: gs => InstructionReport v g × InstructionRecords v gs

noncomputable instance {v n : ℕ} (gs : List (RealInstr n)) : Fintype (InstructionRecords v gs) := by
  induction gs with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons g gs ih =>
    letI := ih
    exact inferInstanceAs (Fintype (InstructionReport v g × InstructionRecords v gs))

/-- Execute the original physical instruments in chronological order. A failed
verifier check marks that report history as rejected. -/
noncomputable def HonestAuthenticatedSchedule.runPhysical {v n : ℕ} {Ref : Type*} {π : Equiv.Perm (Positions v)} :
    {gs : List (RealInstr n)} → HonestAuthenticatedSchedule v n Ref π gs →
      InstructionRecords v gs → RegisterKeys v n → cvqcPrivate1_CipherState v n Ref →
      Option (RegisterKeys v n × cvqcPrivate1_CipherState v n Ref)
  | _, .nil, _, k, f => some (k,f)
  | _, .cons s ss, raw, k, f =>
    match s.update k raw.1 with
    | none => none
    | some k' => ss.runPhysical raw.2 k' (s.physical k raw.1 f)

/-- The verifier's retained keys and the product of all actual report
coefficients, with no measurement report replaced by a decoded re-sampling. -/
noncomputable def HonestAuthenticatedSchedule.frameTrace {v n : ℕ} {Ref : Type*} {π : Equiv.Perm (Positions v)} :
    {gs : List (RealInstr n)} → HonestAuthenticatedSchedule v n Ref π gs →
      InstructionRecords v gs → RegisterKeys v n → Option (RegisterKeys v n × ℂ)
  | _, .nil, _, k => some (k,1)
  | _, .cons s ss, raw, k =>
    match s.update k raw.1 with
    | none => none
    | some k' =>
      (ss.frameTrace raw.2 k').map (fun pair => (pair.1, s.scale k raw.1 * pair.2))

/-- The literal honest instruction schedule, for a fixed sequence of original
reports, has exactly the target H/CCZ state beneath its current key. -/
theorem HonestAuthenticatedSchedule.runPhysical_factor {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)} (P : HonestAuthenticatedSchedule v n Ref π gs)
    (raw : InstructionRecords v gs) (k : RegisterKeys v n) (ψ : cvqcPrivate1_PlainState n Ref) (c : ℂ) :
    P.runPhysical raw k (c • encodeRegister v n π k ψ) =
      (P.frameTrace raw k).map (fun out =>
        (out.1, (c * out.2) • encodeRegister v n π out.1 (gs.foldl (fun φ g => logicalInstruction g φ) ψ))) := by
  induction P generalizing k ψ c with
  | nil => simp [HonestAuthenticatedSchedule.runPhysical, HonestAuthenticatedSchedule.frameTrace]
  | @cons g gs s ss ih =>
    unfold HonestAuthenticatedSchedule.runPhysical HonestAuthenticatedSchedule.frameTrace
    cases h : s.update k raw.1 with
    | none => rfl
    | some k' =>
      simp only [h, LinearMap.map_smul, s.factor, smul_smul, List.foldl_cons]
      rw [ih]
      cases ss.frameTrace raw.2 k' <;> simp [mul_assoc]

noncomputable def acceptedTraceWeight {K : Type*} (r : Option (K × ℂ)) : ℝ :=
  match r with
  | none => 0
  | some a => ‖a.2‖ ^ 2

/-- Sum all original report histories. The honest instruction sequence has
acceptance weight one and the branch factorization needs no conditioning. -/
theorem HonestAuthenticatedSchedule.traceWeight_sum {v n : ℕ} {Ref : Type*} {π : Equiv.Perm (Positions v)}
    {gs : List (RealInstr n)} (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n) :
    (∑ raw, acceptedTraceWeight (P.frameTrace raw k)) = 1 := by
  induction P generalizing k with
  | nil =>
    change (∑ _ : Unit, ‖(1 : ℂ)‖ ^ 2) = 1
    simp
  | @cons g gs s ss ih =>
    change (∑ raw : InstructionReport v g × InstructionRecords v gs,
      acceptedTraceWeight ((HonestAuthenticatedSchedule.cons s ss).frameTrace raw k)) = 1
    rw [Fintype.sum_prod_type]
    have hWeight (r : InstructionReport v g) :
        (∑ tail : InstructionRecords v gs,
          acceptedTraceWeight ((HonestAuthenticatedSchedule.cons s ss).frameTrace (r,tail) k)) =
            ‖s.scale k r‖ ^ 2 := by
      cases hk : s.update k r with
      | none =>
        simp [HonestAuthenticatedSchedule.frameTrace, hk, acceptedTraceWeight, s.rejectScale k r hk]
      | some k' =>
        have h (tail : InstructionRecords v gs) :
            acceptedTraceWeight ((HonestAuthenticatedSchedule.cons s ss).frameTrace (r,tail) k) =
              ‖s.scale k r‖ ^ 2 * acceptedTraceWeight (ss.frameTrace tail k') := by
          simp only [HonestAuthenticatedSchedule.frameTrace, hk]
          cases ss.frameTrace tail k' <;> simp [acceptedTraceWeight, mul_pow]
        simp only [h, ← Finset.mul_sum, ih k', mul_one]
    rw [Finset.sum_congr rfl (fun r _ => hWeight r)]
    exact s.totalScale k

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedCCZPlacement


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

private abbrev cvqcPrivate2_Omitted {m n : ℕ} (select : Fin m ↪ Fin n) := {j : Fin n // j ∉ Set.range select}

/-- The actual three selected data addresses, followed by all spectator
addresses without changing their original labels. -/
noncomputable def selectedRegister {m n : ℕ} (select : Fin m ↪ Fin n) (A : Type*) :
    (Fin n → A) ≃ (Fin m → A) × (cvqcPrivate2_Omitted select → A) :=
  (Equiv.arrowCongr (selectedBankSplit select).symm (Equiv.refl A)).trans
    (Equiv.sumArrowEquivProdArrow _ _ A)

@[simp] theorem selectedRegister_apply_used {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*} (x : Fin n → A) :
    (selectedRegister select A x).1 = x ∘ select := rfl

@[simp] theorem selectedRegister_apply_unused {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*} (x : Fin n → A) :
    (selectedRegister select A x).2 = fun i => x i.1 := rfl

@[simp] theorem selectedRegister_symm_used {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*}
    (used : Fin m → A) (other : cvqcPrivate2_Omitted select → A) (i : Fin m) :
    (selectedRegister select A).symm (used,other) (select i) = used i := by
  exact congrFun (congrArg Prod.fst ((selectedRegister select A).apply_symm_apply (used,other))) i

@[simp] theorem selectedRegister_symm_unused {m n : ℕ} (select : Fin m ↪ Fin n) {A : Type*}
    (used : Fin m → A) (other : cvqcPrivate2_Omitted select → A) (i : cvqcPrivate2_Omitted select) :
    (selectedRegister select A).symm (used,other) i.1 = other i := by
  exact congrFun (congrArg Prod.snd ((selectedRegister select A).apply_symm_apply (used,other))) i

/-- Encode the untouched blocks into the quantum reference and leave the
designated logical input bits unencoded for a local gate identity. -/
noncomputable def focusSelectedRegister {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (b : Qubits m) (ar : (cvqcPrivate2_Omitted select → Report v) × Ref) : ℂ :=
  ∑ s : cvqcPrivate2_Omitted select → Bool, (∏ j : cvqcPrivate2_Omitted select, cipherBasis v π (k j.1) (s j) (ar.1 j)) *
    ψ ((selectedRegister select Bool).symm (b,s)) ar.2

theorem encodeRegister_select {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ a r =
      encodeRegister v m π (k ∘ select) (focusSelectedRegister select π k ψ)
        (a ∘ select) ((fun j : cvqcPrivate2_Omitted select => a j.1),r) := by
  classical
  unfold encodeRegister focusSelectedRegister
  rw [← Equiv.sum_comp (selectedRegister select Bool).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Finset.mul_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Equiv.prod_comp (selectedBankSplit select), Fintype.prod_sum_type]
  simp only [selectedBankSplit_chosen, selectedBankSplit_remaining, selectedRegister_symm_used,
    selectedRegister_symm_unused, mul_assoc]

theorem focusSelectedRegister_ccz {Ref : Type*} {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) :
    focusSelectedRegister select π k (logicalInstruction (.ccz (select 0) (select 1) (select 2)) ψ) =
      logicalInstruction (.ccz (0 : Fin 3) 1 2) (focusSelectedRegister select π k ψ) := by
  funext b ar
  unfold focusSelectedRegister logicalInstruction
  simp only [selectedRegister_symm_used]
  split <;> simp [Finset.sum_neg_distrib]

private theorem cvqcPrivate2_focusSelectedRegister_replaced {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (next : RegisterKeys v m)
    (ψ : Qubits n → Ref → ℂ) :
    focusSelectedRegister select π
      ((selectedRegister select (Pad (Positions v))).symm (next,fun j => k j.1)) ψ =
      focusSelectedRegister select π k ψ := by
  funext b ar
  unfold focusSelectedRegister
  simp only [selectedRegister_symm_unused]

private noncomputable def cvqcPrivate2_reindexCipher {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n) :
    (RegisterBasis v n → Ref → ℂ) →ₗ[ℂ]
      (RegisterBasis v m → ((cvqcPrivate2_Omitted select → Report v) × Ref) → ℂ) where
  toFun f := fun b ar => f ((selectedRegister select (Report v)).symm (b,ar.1)) ar.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cvqcPrivate2_unindexCipher {Ref : Type*} {v m n : ℕ} (select : Fin m ↪ Fin n) :
    (RegisterBasis v m → ((cvqcPrivate2_Omitted select → Report v) × Ref) → ℂ) →ₗ[ℂ]
      (RegisterBasis v n → Ref → ℂ) where
  toFun f := fun x r => f (x ∘ select) ((fun j : cvqcPrivate2_Omitted select => x j.1),r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A literal authenticated CCZ witness on three data blocks operates on
arbitrary distinct selected data addresses of the complete register. All
physical spectator ciphertexts and keys are retained. -/
noncomputable def placeHonestCCZStep {Ref : Type*} {v n : ℕ} (select : Fin 3 ↪ Fin n)
    (π : Equiv.Perm (Positions v))
    (localStep : HonestAuthenticatedStep v 3 ((cvqcPrivate2_Omitted select → Report v) × Ref) π (.ccz (0 : Fin 3) 1 2)) :
    HonestAuthenticatedStep v n Ref π (.ccz (select 0) (select 1) (select 2)) where
  physical k raw := (cvqcPrivate2_unindexCipher select).comp ((localStep.physical (k ∘ select) raw).comp (cvqcPrivate2_reindexCipher select))
  update k raw := (localStep.update (k ∘ select) raw).map (fun next =>
    (selectedRegister select (Pad (Positions v))).symm (next,fun j => k j.1))
  scale k raw := localStep.scale (k ∘ select) raw
  factor k raw ψ := by
    have hInput : cvqcPrivate2_reindexCipher select (encodeRegister v n π k ψ) =
        encodeRegister v 3 π (k ∘ select) (focusSelectedRegister select π k ψ) := by
      funext b ar
      change encodeRegister v n π k ψ ((selectedRegister select (Report v)).symm (b,ar.1)) ar.2 = _
      rw [encodeRegister_select select]
      have hOne : (selectedRegister select (Report v)).symm (b,ar.1) ∘ select = b := by
        funext i
        exact selectedRegister_symm_used select b ar.1 i
      have hTwo : (fun i : cvqcPrivate2_Omitted select =>
          (selectedRegister select (Report v)).symm (b,ar.1) i.1) = ar.1 := by
        funext i
        exact selectedRegister_symm_unused select b ar.1 i
      rw [hOne, hTwo, Prod.eta]
    change cvqcPrivate2_unindexCipher select (localStep.physical (k ∘ select) raw
      (cvqcPrivate2_reindexCipher select (encodeRegister v n π k ψ))) = _
    rw [hInput, localStep.factor]
    cases he : localStep.update (k ∘ select) raw with
    | none => rfl
    | some next =>
      let key := (selectedRegister select (Pad (Positions v))).symm (next,fun j => k j.1)
      have hKey : key ∘ select = next := funext fun i => selectedRegister_symm_used select _ _ i
      funext a r
      change localStep.scale (k ∘ select) raw * encodeRegister v 3 π next
        (logicalInstruction (.ccz (0 : Fin 3) 1 2) (focusSelectedRegister select π k ψ))
        (a ∘ select) ((fun j : cvqcPrivate2_Omitted select => a j.1),r) =
        localStep.scale (k ∘ select) raw * encodeRegister v n π key
          (logicalInstruction (.ccz (select 0) (select 1) (select 2)) ψ) a r
      rw [encodeRegister_select select, hKey, cvqcPrivate2_focusSelectedRegister_replaced, focusSelectedRegister_ccz]
  rejectScale k raw h := by
    cases he : localStep.update (k ∘ select) raw with
    | none => exact localStep.rejectScale _ _ he
    | some p => simp [he] at h
  totalScale k := localStep.totalScale (k ∘ select)

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedRegisterCNOT


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

private theorem cvqcPrivate3_encodeRegister_two {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 2) (ψ : Qubits 2 → Ref → ℂ) (a : RegisterBasis v 2) (r : Ref) :
    encodeRegister v 2 π k ψ a r =
      encryptPair π (k 0) (k 1) (attachTrapsPair (steanePairAmplitude v
        (fun b t => ψ ![b.1,b.2] t))) (a 0) (a 1) r := by
  unfold encodeRegister
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type, encryptPair_attachTrapsPair]
  change (∑ b : Bool, ∑ c : Bool,
      (∏ i : Fin 2, cipherBasis v π (k i) (![b,c] i) (a i)) * ψ ![b,c] r) =
      encrypt π (k 0) (encodeWithTraps v (fun b (_ : Unit) => encrypt π (k 1)
        (encodeWithTraps v (fun c (_ : Unit) => ψ ![b,c] r)) (a 1) ())) (a 0) ()
  rw [← cipherBasis_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [← cipherBasis_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

/-- The selected target line is changed by the selected control line. -/
def logicalCNOTAt {Ref : Type*} {n : ℕ} (select : Fin 2 ↪ Fin n)
    (ψ : Qubits n → Ref → ℂ) (x : Qubits n) (r : Ref) : ℂ :=
  ψ (Function.update x (select 1) (xor (x (select 0)) (x (select 1)))) r

def logicalCNOT₂ {Ref : Type*} (ψ : Qubits 2 → Ref → ℂ) (x : Qubits 2) (r : Ref) : ℂ :=
  ψ ![x 0,xor (x 0) (x 1)] r

theorem focusSelectedRegister_cnot {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) :
    focusSelectedRegister select π k (logicalCNOTAt select ψ) =
      logicalCNOT₂ (focusSelectedRegister select π k ψ) := by
  let e := selectedRegister select Bool
  have hNe : select (0 : Fin 2) ≠ select 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (select.injective h)
  have h (b : Qubits 2) (s : {j : Fin n // j ∉ Set.range select} → Bool) :
      Function.update (e.symm (b,s)) (select 1) (xor (b 0) (b 1)) =
        e.symm (![b 0,xor (b 0) (b 1)],s) := by
    apply e.injective
    apply Prod.ext
    · funext i
      simp only [e, selectedRegister_apply_used, Equiv.apply_symm_apply, Function.comp_apply]
      fin_cases i
      · change Function.update ((selectedRegister select Bool).symm (b,s)) (select 1)
          (xor (b 0) (b 1)) (select 0) = b 0
        rw [Function.update_of_ne hNe, selectedRegister_symm_used]
      · change Function.update ((selectedRegister select Bool).symm (b,s)) (select 1)
          (xor (b 0) (b 1)) (select 1) = xor (b 0) (b 1)
        rw [Function.update_self]
    · funext i
      simp only [e, selectedRegister_apply_unused, Equiv.apply_symm_apply]
      have hi : i.1 ≠ select 1 := fun hh => i.2 ⟨1,hh.symm⟩
      rw [Function.update_of_ne hi, selectedRegister_symm_unused]
  funext b ar
  simp only [focusSelectedRegister, logicalCNOTAt, logicalCNOT₂, selectedRegister_symm_used]
  apply Finset.sum_congr rfl
  intro s _
  exact congrArg (fun z => (∏ j, cipherBasis v π (k j.1) (s j) (ar.1 j)) * ψ z ar.2) (h b s)

/-- Transversal CNOT on two selected ciphertext blocks, retaining every
spectator bit and working directly on the existing arbitrary physical state. -/
def physicalCNOTAt {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (ψ : RegisterBasis v n → Ref → ℂ) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  ψ (Function.update a (select 1) (a (select 1) + a (select 0))) r

/-- The exact two updated Pauli masks in the original full register order. -/
noncomputable def registerCNOTKeys {v n : ℕ} (select : Fin 2 ↪ Fin n) (k : RegisterKeys v n) : RegisterKeys v n :=
  let p := cnotPadUpdate (k (select 0)) (k (select 1))
  (selectedRegister select (Pad (Positions v))).symm (![p.1,p.2],fun j => k j.1)

/-- The literal aligned CNOT implements its logical operation for a joint
authenticated input, with the known two-mask update and arbitrary spectators. -/
theorem physicalCNOTAt_factor {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ)
    (a : RegisterBasis v n) (r : Ref) :
    physicalCNOTAt select (encodeRegister v n π k ψ) a r =
      encodeRegister v n π (registerCNOTKeys select k) (logicalCNOTAt select ψ) a r := by
  unfold physicalCNOTAt
  let b := Function.update a (select 1) (a (select 1) + a (select 0))
  let key := registerCNOTKeys select k
  change encodeRegister v n π k ψ b r = encodeRegister v n π key (logicalCNOTAt select ψ) a r
  rw [encodeRegister_select select π k ψ b r, encodeRegister_select select π key]
  have hOff (j : {j : Fin n // j ∉ Set.range select}) : b j.1 = a j.1 :=
    Function.update_of_ne (fun h => j.2 ⟨1,h.symm⟩) _ _
  have hOffK (j : {j : Fin n // j ∉ Set.range select}) : key j.1 = k j.1 := by
    unfold key registerCNOTKeys
    rw [selectedRegister_symm_unused]
  have hFocus : focusSelectedRegister select π key (logicalCNOTAt select ψ) =
      logicalCNOT₂ (focusSelectedRegister select π k ψ) := by
    rw [focusSelectedRegister_cnot]
    funext x ar
    unfold logicalCNOT₂ focusSelectedRegister
    simp only [hOffK]
  rw [hFocus]
  simp only [hOff]
  rw [cvqcPrivate3_encodeRegister_two, cvqcPrivate3_encodeRegister_two]
  have hb0 : b (select 0) = a (select 0) :=
    Function.update_of_ne (fun he => (by decide : (0 : Fin 2) ≠ 1) (select.injective he)) _ _
  have hb1 : b (select 1) = a (select 1) + a (select 0) := Function.update_self ..
  have hKey0 : key (select 0) = (cnotPadUpdate (k (select 0)) (k (select 1))).1 := by
    unfold key registerCNOTKeys
    rw [selectedRegister_symm_used]
    rfl
  have hKey1 : key (select 1) = (cnotPadUpdate (k (select 0)) (k (select 1))).2 := by
    unfold key registerCNOTKeys
    rw [selectedRegister_symm_used]
    rfl
  simp only [Function.comp_apply, hb0, hb1, hKey0, hKey1, logicalCNOT₂,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact homomorphicCNOT_encoded v π (k (select 0)) (k (select 1))
    (fun x t => focusSelectedRegister select π k ψ ![x.1,x.2] t) (a (select 0)) (a (select 1)) _

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedControlledCNOT


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary GardenHose

/-- The upper track encoding of the selected actual gadget is exactly the
same blockwise physical encoding as the live authenticated register. -/
theorem encodeSingleTrack_eq_register {Ref : Type*} {v m : ℕ}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v m)
    (ψ : Qubits m → Ref → ℂ) (a : RegisterBasis v m) (r : Ref) :
    encodeSingleTrack v π k (fun z t => ψ (bitsEquiv m z) t) a r = encodeRegister v m π k ψ a r := by
  unfold encodeSingleTrack encodeRegister
  rw [← Equiv.sum_comp (bitsEquiv m)]
  rfl

private theorem cvqcPrivate4_bitsEquiv_bundleCNOT (z : BinaryWord (Fin 2)) :
    bitsEquiv 2 (bundleCNOTWord z) = ![bitsEquiv 2 z 0, xor (bitsEquiv 2 z 0) (bitsEquiv 2 z 1)] := by
  funext i
  have h (a b : ZMod 2) : decide (a + b = 1) = xor (decide (b = 1)) (decide (a = 1)) := by decide +revert
  fin_cases i
  · rfl
  · simp [bitsOfZMod, bundleCNOTWord, h]

/-- The exact whole-register key after the selected controlled gadget's
second teleportation layer, retaining every unrelated physical block's pad. -/
noncomputable def controlledRegisterKeys {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (key : RegisterKeys v n) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (b : Fin 8 → BellLabel) : RegisterKeys v n :=
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let kept := trackKeys tr (updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c i j)) false
  (selectedRegister select (Pad (Positions v))).symm (kept,fun j => key j.1)

/-- The controlled gadget's encrypted upper output is the actual addressed
register with precisely its two updated keys and unchanged spectators. -/
theorem controlledCNOT_upper_eq_register {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits n → Ref → ℂ) (b : Fin 8 → BellLabel) (a : RegisterBasis v n) (r : Ref) :
    let φ (z : BinaryWord (Fin 2)) := focusSelectedRegister select π k ψ (bitsEquiv 2 z)
    let I := layerReports tr (splitLayerLabels split b).1
    let J := layerReports tr (splitLayerLabels split b).2
    let out := trackKeys tr (updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c I J)) false
    encodeSingleTrack v π out (if c then trackGate bundleCNOT φ else φ) (a ∘ select)
      ((fun j : {j : Fin n // j ∉ Set.range select} => a j.1),r) =
    encodeRegister v n π (controlledRegisterKeys select split tr π k output c b)
      (if c then logicalCNOTAt select ψ else ψ) a r := by
  let φ := focusSelectedRegister select π k ψ
  let other := (fun j : {j : Fin n // j ∉ Set.range select} => a j.1)
  let i := layerReports tr (splitLayerLabels split b).1
  let j := layerReports tr (splitLayerLabels split b).2
  let out := trackKeys tr (updateOutputKeys tr π output (gadgetOutputFrames cnotFrameUpdate c i j)) false
  let next := controlledRegisterKeys select split tr π k output c b
  change encodeSingleTrack v π out
    (if c then trackGate bundleCNOT (fun z t => φ (bitsEquiv 2 z) t) else (fun z t => φ (bitsEquiv 2 z) t))
      (a ∘ select) (other,r) = encodeRegister v n π next (if c then logicalCNOTAt select ψ else ψ) a r
  rw [encodeRegister_select select]
  have hKey : next ∘ select = out := funext fun j => selectedRegister_symm_used select _ _ j
  have hFocus (f : Qubits n → Ref → ℂ) : focusSelectedRegister select π next f =
      focusSelectedRegister select π k f := by
    funext a ar
    unfold focusSelectedRegister next controlledRegisterKeys
    simp only [selectedRegister_symm_unused]
  rw [hKey, hFocus]
  cases c
  · exact encodeSingleTrack_eq_register π out φ (a ∘ select) (other,r)
  · have h (z : BinaryWord (Fin 2)) (t : ({j : Fin n // j ∉ Set.range select} → Report v) × Ref) :
        trackGate bundleCNOT (fun z t => φ (bitsEquiv 2 z) t) z t =
          logicalCNOT₂ φ (bitsEquiv 2 z) t := by
      rw [trackGate_bundleCNOT, cvqcPrivate4_bitsEquiv_bundleCNOT]
      rfl
    simp only [if_true, focusSelectedRegister_cnot]
    rw [show trackGate bundleCNOT (fun z t => φ (bitsEquiv 2 z) t) =
      (fun z t => logicalCNOT₂ φ (bitsEquiv 2 z) t) from funext fun z => funext (h z)]
    exact encodeSingleTrack_eq_register π out (logicalCNOT₂ φ) (a ∘ select) (other,r)

/-- For a fixed actual raw record and a fixed internal lower-track basis
index, the complete native controlled gadget outputs its exact updated
authenticated register, also on arbitrary entangled spectator coordinates. -/
theorem controlledCNOTRegister_raw {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (hb : decodeBellPairs v 8 π p q raw = some b)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    let φ := focusSelectedRegister select π k ψ
    let other := (fun j : {j : Fin n // j ∉ Set.range select} => a j.1)
    measureRawPairs v 8 (encodeBellPairs v 8 π p q
      (controlledBellInput split tr π output c bundleCNOT
        (fun z t => φ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z)))
      raw (joinCipherTracks tr (a ∘ select) down,(other,r)) =
    controlledCNOTRawScalar split tr π p q output c raw b down *
      encodeRegister v n π (controlledRegisterKeys select split tr π k output c b)
        (if c then logicalCNOTAt select ψ else ψ) a r := by
  dsimp only
  rw [controlledCNOTHonestRawAmplitude split tr π p q output c _ raw b hb]
  exact congrArg (controlledCNOTRawScalar split tr π p q output c raw b down * ·)
    (controlledCNOT_upper_eq_register select split tr π k output c ψ b a r)

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedControlledResource


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms PauliBinary GardenHose
open scoped Matrix Classical

/-- The two live data inputs occupy the upper controls of the first Bell layer. -/
def controlledInputSites (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :
    Fin 2 ↪ Fin 8 × Bool where
  toFun j := (split.symm (.inl (tr.symm (false,j))),false)
  inj' a b h := by
    have hf := split.symm.injective (congrArg Prod.fst h)
    have ht := tr.symm.injective (Sum.inl.inj hf)
    exact congrArg Prod.snd ht

private theorem cvqcPrivate5_inputControls_at (tr : Fin 4 ≃ Bool × Fin 2) (l : Fin 4 → BellLabel)
    (b : Bool) (j : Fin 2) :
    bitsEquiv 2 (if b then (controls tr l).2 else (controls tr l).1) j =
      (l (tr.symm (b,j))).1 := by
  have h := congrFun ((trackBitsEquiv tr).apply_symm_apply (fun i => (l i).1)) (tr.symm (b,j))
  cases b <;> simpa [controls, trackBitsEquiv, trackWordEquiv, bitsOfZMod] using h

private theorem cvqcPrivate5_encodedGadgetLogicalFactors {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (ψ : Qubits 2 → Ref → ℂ) (l : Fin 8 → BellLabel) (z : Tracks (Fin 2)) (r : Ref) :
    gadgetInputs split tr c bundleCNOT
      (tensorTracks (fun x t => ψ (bitsEquiv 2 x) t) (fun y _ => cnotLowerTrack y)) l (z,r) =
      ψ ((bellPacketSplit (controlledInputSites split tr) l).1) r *
        gadgetInputs split tr c bundleCNOT
          (tensorTracks (fun _ (_ : Ref) => 1) (fun y _ => cnotLowerTrack y)) l (z,r) := by
  let b := (splitLayerLabels split l).1
  have h : bitsEquiv 2 (controls tr b).1 = (bellPacketSplit (controlledInputSites split tr) l).1 := by
    funext j
    exact cvqcPrivate5_inputControls_at tr b false j
  unfold gadgetInputs layerInputs
  change (tensorTracks (fun x t => ψ (bitsEquiv 2 x) t) (fun y _ => cnotLowerTrack y)
      (controls tr b) r * _) * _ =
      ψ ((bellPacketSplit (controlledInputSites split tr) l).1) r * _
  simp only [tensorTracks, h, one_mul, mul_assoc]
  rfl

private theorem cvqcPrivate5_cnotResource_readsNondata {Ref : Type*}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (c : Bool)
    (l l' : Fin 8 → BellLabel) (z : Tracks (Fin 2)) (r : Ref)
    (h : (bellPacketSplit (controlledInputSites split tr) l).2 =
      (bellPacketSplit (controlledInputSites split tr) l').2) :
    gadgetInputs split tr c bundleCNOT
      (tensorTracks (fun _ (_ : Ref) => 1) (fun y _ => cnotLowerTrack y)) l (z,r) =
    gadgetInputs split tr c bundleCNOT
      (tensorTracks (fun _ (_ : Ref) => 1) (fun y _ => cnotLowerTrack y)) l' (z,r) := by
  let lo := (splitLayerLabels split l).2
  let lo' := (splitLayerLabels split l').2
  let li := (splitLayerLabels split l).1
  let li' := (splitLayerLabels split l').1
  have hRest (j : Fin 8 × Bool) (hj : j ∉ Set.range (controlledInputSites split tr)) :
      bellPacketBits 8 l j = bellPacketBits 8 l' j :=
    congrFun h ⟨j,hj⟩
  have hRight (j : Fin 4) (b : Bool) :
      (split.symm (.inr j),b) ∉ Set.range (controlledInputSites split tr) := by
    rintro ⟨j',h⟩
    have hj : split.symm (.inl (tr.symm (false,j'))) = split.symm (.inr j) := congrArg Prod.fst h
    have he : Sum.inl (tr.symm (false,j')) = Sum.inr j := split.symm.injective hj
    cases he
  have ho : lo = lo' := by
    funext j
    apply Prod.ext
    · exact hRest (split.symm (.inr j),false) (hRight j false)
    · exact hRest (split.symm (.inr j),true) (hRight j true)
  have he : endpoints tr li = endpoints tr li' := by
    unfold endpoints
    apply congrArg (trackBitsEquiv tr).symm
    funext j
    apply hRest (split.symm (.inl j),true)
    rintro ⟨j',hh⟩
    exact Bool.false_ne_true (congrArg Prod.snd hh)
  have hl : (controls tr li).2 = (controls tr li').2 := by
    apply (bitsEquiv 2).injective
    funext j
    have hOff : (split.symm (.inl (tr.symm (true,j))),false) ∉ Set.range (controlledInputSites split tr) := by
      rintro ⟨j',hh⟩
      have hf : split.symm (.inl (tr.symm (false,j'))) = split.symm (.inl (tr.symm (true,j))) := congrArg Prod.fst hh
      exact Bool.false_ne_true (congrArg Prod.fst (tr.symm.injective (Sum.inl.inj (split.symm.injective hf))))
    rw [show bitsEquiv 2 (controls tr li).2 j = (li (tr.symm (true,j))).1 from cvqcPrivate5_inputControls_at tr li true j,
      show bitsEquiv 2 (controls tr li').2 j = (li' (tr.symm (true,j))).1 from cvqcPrivate5_inputControls_at tr li' true j]
    exact hRest (split.symm (.inl (tr.symm (true,j))),false) hOff
  simp only [gadgetInputs, layerInputs, tensorTracks, one_mul]
  change (cnotLowerTrack (controls tr li).2 * resourceLayer c bundleCNOT (controls tr lo) (endpoints tr li)) *
      resourceLayer c 1 z (endpoints tr lo) =
    (cnotLowerTrack (controls tr li').2 * resourceLayer c bundleCNOT (controls tr lo') (endpoints tr li')) *
      resourceLayer c 1 z (endpoints tr lo')
  rw [ho, he, hl]


/-- All measured resource packets and both retained tracks factor from the
two live data slots at their original addresses before the physical read. -/
noncomputable def selectedCNOTResource {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (b : BellResourceSite (controlledInputSites split tr) → Bool) (out : Fin 4 → Report v) : ℂ :=
  controlledBellInput split tr π output c bundleCNOT (fun _ (_ : Unit) => 1)
    (fun z _ => cnotLowerTrack z)
    ((bellPacketSplit (controlledInputSites split tr)).symm (fun _ => false, b)) (out,())

private theorem cvqcPrivate5_controlledBellInput_factor {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits 2 → Ref → ℂ) (l : Fin 8 → BellLabel) (out : Fin 4 → Report v) (r : Ref) :
    controlledBellInput split tr π output c bundleCNOT (fun z t => ψ (bitsEquiv 2 z) t)
      (fun z _ => cnotLowerTrack z) l (out,r) =
      ψ ((bellPacketSplit (controlledInputSites split tr) l).1) r *
        selectedCNOTResource split tr π output c ((bellPacketSplit (controlledInputSites split tr) l).2) out := by
  let S := bellPacketSplit (controlledInputSites split tr)
  let l' := S.symm (fun _ => false, (S l).2)
  have hl : (S l').2 = (S l).2 := by
    have h' : S l' = ((fun _ => false), (S l).2) := S.apply_symm_apply _
    rw [h']
  unfold selectedCNOTResource controlledBellInput encodeTracks
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  dsimp only
  have hf := cvqcPrivate5_encodedGadgetLogicalFactors split tr c ψ l z r
  have hr := cvqcPrivate5_cnotResource_readsNondata split tr c l l' z r hl.symm
  rw [hf, hr]
  change _ * (_ * _) = _ * (_ * gadgetInputs split tr c bundleCNOT
    (tensorTracks (fun _ (_ : Unit) => 1) (fun z _ => cnotLowerTrack z)) l' (z,()))
  ac_rfl

/-- The literal fixed resource amplitude at all its physical input and
retained endpoint coordinates. It depends on no live data or reference. -/
noncomputable def controlledResourceCipher {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (a : BellResourceSite (controlledInputSites split tr) → Report v)
    (out : Fin 4 → Report v) : ℂ :=
  ∑ z, (∏ i : BellResourceSite (controlledInputSites split tr),
    cipherBasis v π (packetData p q i.1) (z i) (a i)) * selectedCNOTResource split tr π output c z out

/-- The initialized physical packet amplitude is a literal product of the
two live input ciphertext blocks and the independently supplied resource. -/
theorem encodeControlledBellInput_factor {Ref : Type*} {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (ψ : Qubits 2 → Ref → ℂ) (a : Fin 8 → BellRecord v) (out : Fin 4 → Report v) (r : Ref) :
    let slots := controlledInputSites split tr
    let word := packetData (fun i => (a i).1) (fun i => (a i).2)
    encodeBellPairs v 8 π p q
      (controlledBellInput split tr π output c bundleCNOT (fun z t => ψ (bitsEquiv 2 z) t)
        (fun z _ => cnotLowerTrack z)) a (out,r) =
      encodeRegister v 2 π (packetData p q ∘ slots) ψ (word ∘ slots) r *
        controlledResourceCipher split tr π p q output c (fun i => word i.1) out := by
  dsimp only
  rw [show controlledBellInput split tr π output c bundleCNOT (fun z t => ψ (bitsEquiv 2 z) t)
      (fun z _ => cnotLowerTrack z) =
      (fun l t => ψ ((bellPacketSplit (controlledInputSites split tr) l).1) t.2 *
        selectedCNOTResource split tr π output c ((bellPacketSplit (controlledInputSites split tr) l).2) t.1)
    from funext fun l => funext fun t => cvqcPrivate5_controlledBellInput_factor split tr π output c ψ l t.1 t.2]
  exact encodeBellPairs_selected_factor (controlledInputSites split tr) π p q (fun s t => ψ s t.2)
    (fun b t => selectedCNOTResource split tr π output c b t.1) a (out,r)


/-- Insert the two live data ciphertext blocks at the specified Bell-packet
positions, retain the unrelated blocks, and physically read the Bell packets. -/
noncomputable def physicalControlledCNOTAt {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p q : Fin 8 → Pad (Positions v))
    (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (inState : RegisterBasis v n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (down : Fin 2 → Report v) (a : RegisterBasis v n) (r : Ref) : ℂ :=
  let slots := controlledInputSites split tr
  measureRawPairs v 8 (fun u (t : (Fin 4 → Report v) × Ref) =>
    let packet := packetData (fun i => (u i).1) (fun i => (u i).2)
    inState ((selectedRegister select (Report v)).symm (packet ∘ slots, fun j => a j.1)) t.2 *
      controlledResourceCipher split tr π p q output c (fun i => packet i.1) t.1)
    raw (joinCipherTracks tr (a ∘ select) down,r)

/-- A physical Bell read of the actual packet product has the same amplitude
as the encoded logical gadget input, for every raw report and lower word. -/
theorem physicalControlledCNOTAt_eq_measure {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    physicalControlledCNOTAt select split tr π p q output c (encodeRegister v n π k ψ) raw down a r =
      measureRawPairs v 8 (encodeBellPairs v 8 π p q
        (controlledBellInput split tr π output c bundleCNOT
          (fun z t => focusSelectedRegister select π k ψ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z)))
        raw (joinCipherTracks tr (a ∘ select) down,(fun j => a j.1,r)) := by
  let other := fun j : {j : Fin n // j ∉ Set.range select} => a j.1
  let φ := focusSelectedRegister select π k ψ
  let slots := controlledInputSites split tr
  let B := controlledBellInput split tr π output c bundleCNOT
    (fun z t => φ (bitsEquiv 2 z) t) (fun z _ => cnotLowerTrack z)
  have hPacket (u : Fin 8 → BellRecord v) (out : Fin 4 → Report v) (s : Ref) :
      let word := packetData (fun i => (u i).1) (fun i => (u i).2)
      encodeRegister v n π k ψ ((selectedRegister select (Report v)).symm (word ∘ slots, other)) s *
        controlledResourceCipher split tr π p q output c (fun i => word i.1) out =
      encodeBellPairs v 8 π p q B u (out,(other,s)) := by
    have h := encodeControlledBellInput_factor split tr π p q output c φ u out (other,s)
    dsimp only at h ⊢
    rw [encodeRegister_select select, h, hkeys]
    simp only [Function.comp_def, selectedRegister_symm_used, selectedRegister_symm_unused, slots]
    rfl
  unfold physicalControlledCNOTAt measureRawPairs
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  exact hPacket _ _ _

/-- Literal physical Bell consumption of an independent controlled-CNOT
resource is exactly the selected logical gate, with all raw and discarded
basis indices retained. -/
theorem physicalControlledCNOTAt_factor {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v) (b : Fin 8 → BellLabel)
    (hb : decodeBellPairs v 8 π p q raw = some b)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    physicalControlledCNOTAt select split tr π p q output c (encodeRegister v n π k ψ) raw down a r =
      controlledCNOTRawScalar split tr π p q output c raw b down *
        encodeRegister v n π (controlledRegisterKeys select split tr π k output c b)
          (if c then logicalCNOTAt select ψ else ψ) a r := by
  rw [physicalControlledCNOTAt_eq_measure select split tr π k p q output c hkeys]
  exact controlledCNOTRegister_raw select split tr π k p q output c ψ raw b hb a down r

set_option maxHeartbeats 1000000 in
/-- The literal physical branch has zero amplitude whenever the strict Bell
decoder rejects its original raw report. -/
theorem physicalControlledCNOTAt_reject {Ref : Type*} {v n : ℕ} (select : Fin 2 ↪ Fin n)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (p q : Fin 8 → Pad (Positions v)) (output : Fin 4 → Pad (Positions v)) (c : Bool)
    (hkeys : packetData p q ∘ controlledInputSites split tr = k ∘ select)
    (ψ : Qubits n → Ref → ℂ) (raw : Fin 8 → BellRecord v)
    (hb : decodeBellPairs v 8 π p q raw = none)
    (a : RegisterBasis v n) (down : Fin 2 → Report v) (r : Ref) :
    physicalControlledCNOTAt select split tr π p q output c (encodeRegister v n π k ψ) raw down a r = 0 := by
  rw [physicalControlledCNOTAt_eq_measure select split tr π k p q output c hkeys]
  exact measureRawPairs_reject_zero v 8 π p q _ raw _ hb

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedRegisterReadout


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

/-- Remove the retained pads and perform every original strict Z trap/code
check, keeping the logical output string only when they all pass. -/
noncomputable def decodeRegisterZ (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (raw : RegisterBasis v n) : Option (Qubits n) :=
  open Classical in
  let d i := decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i)
  if ∀ i, (d i).isSome then some (fun i => (d i).getD false) else none

theorem decodeRegisterZ_eq_some (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (raw : RegisterBasis v n) (b : Qubits n) :
    decodeRegisterZ v n π k raw = some b ↔
      ∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) = some (b i) := by
  classical
  let d i := decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i)
  unfold decodeRegisterZ
  change (if ∀ i, (d i).isSome then some (fun i => (d i).getD false) else none) = some b ↔ _
  by_cases h : ∀ i, (d i).isSome
  · rw [if_pos h]
    constructor
    · intro hb i
      have hi := congrFun (Option.some.inj hb) i
      have hh := h i
      change d i = some (b i)
      cases he : d i <;> simp [he] at hi hh ⊢
      assumption
    · intro hb
      congr 1
      funext i
      rw [show d i = some (b i) from hb i]
      rfl
  · rw [if_neg h]
    constructor
    · intro hn
      cases hn
    · intro hb
      exact (h (fun i => by rw [show d i = some (b i) from hb i]; rfl)).elim

private theorem cvqcPrivate6_cipherBasis_decodeZ (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (b : Bool) (raw : Report v) : cipherBasis v π k b raw =
      if decodeRawZ (strictDecZ (Steane.checks v)) π k raw = some b then zBranchScale v k raw else 0 := by
  unfold cipherBasis
  rw [decodeRawZ_branch]
  cases h : decodeRawZ (strictDecZ (Steane.checks v)) π k raw with
  | none => simp
  | some c => by_cases hc : c = b <;> simp [hc, zBranchScale, mul_assoc]

/-- Every rejected physical output has zero amplitude for an honest encoded
state. Every accepted physical output has its decoded logical amplitude with
the exact trap-code readout coefficient. -/
theorem encodeRegister_decodeZ_factor {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (raw : RegisterBasis v n) (r : Ref) :
    encodeRegister v n π k ψ raw r =
      match decodeRegisterZ v n π k raw with
      | none => 0
      | some b => (∏ i, zBranchScale v (k i) (raw i)) * ψ b r := by
  classical
  let d i := decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i)
  have h (b : Qubits n) : (∏ i, cipherBasis v π (k i) (b i) (raw i)) =
      if decodeRegisterZ v n π k raw = some b then ∏ i, zBranchScale v (k i) (raw i) else 0 := by
    rw [if_congr (decodeRegisterZ_eq_some v n π k raw b) rfl rfl]
    by_cases hb : ∀ i, d i = some (b i)
    · rw [if_pos (show ∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) = some (b i) from hb)]
      simp only [cvqcPrivate6_cipherBasis_decodeZ, show ∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) =
        some (b i) from hb, if_true]
    · obtain ⟨j,hj⟩ := not_forall.mp hb
      rw [if_neg (show ¬∀ i, decodeRawZ (strictDecZ (Steane.checks v)) π (k i) (raw i) = some (b i) from hb)]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [cvqcPrivate6_cipherBasis_decodeZ, if_neg (show decodeRawZ (strictDecZ (Steane.checks v)) π (k j) (raw j) ≠ some (b j) from hj)]
  simp only [encodeRegister, h, ite_mul, zero_mul]
  cases hd : decodeRegisterZ v n π k raw <;> simp

/-- Sum over precisely the raw physical readouts yielding one logical string.
The result is its ideal Born mass for arbitrary authenticated and entangled input. -/
theorem encodeRegister_decodeZ_weight {Ref : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (r : Ref) :
    (∑ raw, if decodeRegisterZ v n π k raw = some b then ‖encodeRegister v n π k ψ raw r‖ ^ 2 else 0) =
      ‖ψ b r‖ ^ 2 := by
  classical
  let w i (x : Report v) := if decodeRawZ (strictDecZ (Steane.checks v)) π (k i) x = some (b i)
    then ‖zBranchScale v (k i) x‖ ^ 2 else 0
  have hOne (i : Fin n) : (∑ x, w i x) = 1 :=
    (reportWeight_eq_sum_ite _ _ _).symm.trans (zBranchScale_weight v π (k i) (b i))
  have h (raw : RegisterBasis v n) : (if decodeRegisterZ v n π k raw = some b then
      ‖encodeRegister v n π k ψ raw r‖ ^ 2 else 0) = (∏ i, w i (raw i)) * ‖ψ b r‖ ^ 2 := by
    by_cases hr : decodeRegisterZ v n π k raw = some b
    · have hi := (decodeRegisterZ_eq_some v n π k raw b).mp hr
      simp only [encodeRegister_decodeZ_factor, hr, norm_mul, mul_pow, norm_prod,
        ← Finset.prod_pow, w, hi, if_true]
    · obtain ⟨j,hj⟩ := not_forall.mp (mt (decodeRegisterZ_eq_some v n π k raw b).mpr hr)
      have hz : w j (raw j) = 0 := if_neg hj
      rw [if_neg hr, Finset.prod_eq_zero (Finset.mem_univ j) hz, zero_mul]
  simp only [h, ← Finset.sum_mul]
  rw [← Fintype.prod_sum w]
  simp only [hOne, Finset.prod_const_one, one_mul]

/-- The physical schedule's decoded output mass after summing the selected
final readout branch and all original chronological reports. -/
noncomputable def HonestAuthenticatedSchedule.decodedMass {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)}
    (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (r : Ref) : ℝ :=
  open Classical in
  ∑ records, match P.runPhysical records k (encodeRegister v n π k ψ) with
    | none => 0
    | some out => ∑ raw, if decodeRegisterZ v n π out.1 raw = some b then ‖out.2 raw r‖ ^ 2 else 0

/-- A complete compiled logical schedule with the supplied literal gate
witnesses exactly reproduces logical output sampling. All checks are
accounted for by their original physical outcomes. -/
theorem HonestAuthenticatedSchedule.decodedMass_eq {v n : ℕ} {Ref : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)}
    (P : HonestAuthenticatedSchedule v n Ref π gs) (k : RegisterKeys v n)
    (ψ : Qubits n → Ref → ℂ) (b : Qubits n) (r : Ref) :
    P.decodedMass k ψ b r = ‖(gs.foldl (fun φ g => logicalInstruction g φ) ψ) b r‖ ^ 2 := by
  classical
  unfold HonestAuthenticatedSchedule.decodedMass
  let target := gs.foldl (fun φ g => logicalInstruction g φ) ψ
  have h (record : InstructionRecords v gs) :
      (match P.runPhysical record k (encodeRegister v n π k ψ) with
      | none => 0
      | some out => ∑ raw, if decodeRegisterZ v n π out.1 raw = some b then ‖out.2 raw r‖ ^ 2 else 0) =
        acceptedTraceWeight (P.frameTrace record k) * ‖target b r‖ ^ 2 := by
    have he := P.runPhysical_factor record k ψ 1
    simp only [one_smul, one_mul] at he
    rw [he]
    cases hTrace : P.frameTrace record k with
    | none => simp [acceptedTraceWeight]
    | some out =>
      change (∑ raw, if decodeRegisterZ v n π out.1 raw = some b then
        ‖(out.2 • encodeRegister v n π out.1 target) raw r‖ ^ 2 else 0) = _
      have hScalar (raw : RegisterBasis v n) : (if decodeRegisterZ v n π out.1 raw = some b then
          ‖(out.2 • encodeRegister v n π out.1 target) raw r‖ ^ 2 else 0) =
          ‖out.2‖ ^ 2 * (if decodeRegisterZ v n π out.1 raw = some b then
            ‖encodeRegister v n π out.1 target raw r‖ ^ 2 else 0) := by
        split <;> simp [*, mul_pow]
      simp only [hScalar, ← Finset.mul_sum, encodeRegister_decodeZ_weight, acceptedTraceWeight]
  simp only [h, ← Finset.sum_mul, P.traceWeight_sum, one_mul]
  rfl

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_HadamardSweep


set_option autoImplicit false

namespace QSampVerif.TrapCode

open QAlgorithms
open scoped Matrix

/-- A set of one-qubit plus ancillas with their already-reset positions.
Off-register amplitudes are supplied separately, possibly entangled. -/
noncomputable def hadamardSweepAncillas {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (address : I ↪ Fin n) (finished : Finset I) (a : Qubits n) : ℂ :=
  ∏ i, if i ∈ finished then (if a (address i) = false then 1 else 0) else hadamard (a (address i)) false

/-- Reset a genuinely supplied plus ancilla while keeping the arbitrary
coherent state of the remaining registers. -/
theorem logicalHadamardAt_sweep {I Ref : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (address : I ↪ Fin n) (finished : Finset I) (p : I) (hp : p ∉ finished)
    (φ : Qubits n → Ref → ℂ)
    (hφ : ∀ (q : I) (a : Qubits n) (b : Bool) (r : Ref), φ (Function.update a (address q) b) r = φ a r) :
    logicalHadamardAt (address p) (fun a r => hadamardSweepAncillas address finished a * φ a r) =
      fun a r => hadamardSweepAncillas address (insert p finished) a * φ a r := by
  classical
  funext a r
  let f (i : I) (x : Qubits n) : ℂ :=
    if i ∈ finished then (if x (address i) = false then 1 else 0) else hadamard (x (address i)) false
  let off : Finset I := {p}ᶜ
  let other := ∏ i ∈ off, f i a
  have hOff (q : I) (hq : q ∈ off) : q ≠ p := by simpa [off] using hq
  have hl (b : Bool) :
      hadamardSweepAncillas address finished (Function.update a (address p) b) =
        hadamard b false * other := by
    change (∏ i, f i (Function.update a (address p) b)) = _
    rw [Fintype.prod_eq_mul_prod_compl p]
    have hh : f p (Function.update a (address p) b) = hadamard b false := by
      simp only [f, hp, if_false, Function.update_self]
    rw [hh]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    have hn : address q ≠ address p := fun e => hOff q hq (address.injective e)
    simp only [f, Function.update_of_ne hn]
  have hr : hadamardSweepAncillas address (insert p finished) a =
      (if a (address p) = false then 1 else 0) * other := by
    unfold hadamardSweepAncillas
    rw [Fintype.prod_eq_mul_prod_compl p, if_pos (Finset.mem_insert_self _ _)]
    congr 1
    apply Finset.prod_congr rfl
    intro q hq
    simp only [Finset.mem_insert, hOff q hq, false_or, f]
  have hSquare (o : Bool) :
      (∑ b, hadamard o b * hadamard b false) = if o = false then 1 else 0 := by
    change (hadamard * hadamard) o false = _
    rw [hadamard_mul_self, Matrix.one_apply]
  simp only [logicalHadamardAt, hl, hr, hφ]
  calc
    _ = (∑ b, hadamard (a (address p)) b * hadamard b false) * other * φ a r := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [hSquare, mul_assoc]

/-- Any list of distinct plus-ancilla wires is reset by its literal
chronological Hadamard word. -/
theorem logicalHadamardWord_sweep {I Ref : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (address : I ↪ Fin n) (word : List I) (hword : word.Nodup) (finished : Finset I)
    (hd : ∀ q ∈ word, q ∉ finished) (φ : Qubits n → Ref → ℂ)
    (hφ : ∀ (q : I) (a : Qubits n) (b : Bool) (r : Ref), φ (Function.update a (address q) b) r = φ a r) :
    (word.map (fun q => RealInstr.h (address q))).foldl (fun g op => logicalInstruction op g)
        (fun a r => hadamardSweepAncillas address finished a * φ a r) =
      (fun a r => hadamardSweepAncillas address (word.toFinset ∪ finished) a * φ a r) := by
  induction word generalizing finished with
  | nil => simp
  | cons p ps ih =>
    have hp : p ∉ finished := hd p (by simp)
    have hps : ∀ q ∈ ps, q ∉ insert p finished := by
      intro q hq
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_,hd q (by simp [hq])⟩
      intro eq
      subst q
      exact (List.nodup_cons.mp hword).1 hq
    simp only [List.map_cons, List.foldl_cons]
    have hStep : logicalInstruction (.h (address p)) (fun a r => hadamardSweepAncillas address finished a * φ a r) =
        fun a r => hadamardSweepAncillas address (insert p finished) a * φ a r :=
      logicalHadamardAt_sweep address finished p hp φ hφ
    rw [hStep,
      ih (List.nodup_cons.mp hword).2 (insert p finished) hps]
    rw [show ps.toFinset ∪ insert p finished = (p :: ps).toFinset ∪ finished by
      ext x
      simp]

end QSampVerif.TrapCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_AuthenticatedDecodedDensity


set_option autoImplicit false
set_option maxRecDepth 3200

namespace QSampVerif.TrapCode

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

/-- The original raw strict-Z reports are measured and decoded, while
retaining all entries of the untouched quantum reference. -/
noncomputable def decodedStateZDensity {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : RegisterBasis v n → E → ℂ) (y : Qubits n) : Matrix E E ℂ :=
  ∑ raw : RegisterBasis v n,
    if decodeRegisterZ v n π k raw = some y then
      Matrix.vecMulVec (ψ raw) (star (ψ raw))
    else 0

noncomputable def decodedRegisterZDensity {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → E → ℂ) (y : Qubits n) : Matrix E E ℂ :=
  decodedStateZDensity v n π k (encodeRegister v n π k ψ) y

/-- Decoding the logical output in the physical circuit leaves exactly its
conditional quantum reference operator, including off-diagonal elements. -/
theorem decodedRegisterZDensity_eq {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : Qubits n → E → ℂ) (y : Qubits n) :
    decodedRegisterZDensity v n π k ψ y = Matrix.vecMulVec (ψ y) (star (ψ y)) := by
  classical
  let scale (raw : RegisterBasis v n) := ∏ i, zBranchScale v (k i) (raw i)
  let w (raw : RegisterBasis v n) : ℝ := if decodeRegisterZ v n π k raw = some y then ‖scale raw‖^2 else 0
  have hOne (raw : RegisterBasis v n) :
      (if decodeRegisterZ v n π k raw = some y then
        ‖encodeRegister v n π k (fun _ (_ : Unit) => 1) raw ()‖ ^ 2 else 0) = w raw := by
    by_cases hr : decodeRegisterZ v n π k raw = some y
    · simp only [hr, if_true, encodeRegister_decodeZ_factor, scale, w, mul_one]
    · simp only [if_neg hr, w]
  have hW : ∑ raw, w raw = 1 := by
    have h := encodeRegister_decodeZ_weight v n π k (fun _ (_ : Unit) => 1) y ()
    simpa only [hOne, norm_one, one_pow] using h
  ext r s
  simp only [decodedRegisterZDensity, decodedStateZDensity, Matrix.sum_apply]
  have hTerm (raw : RegisterBasis v n) :
      (if decodeRegisterZ v n π k raw = some y then
        Matrix.vecMulVec (encodeRegister v n π k ψ raw) (star (encodeRegister v n π k ψ raw)) else 0) r s =
        (w raw : ℂ) * (ψ y r * star (ψ y s)) := by
    by_cases hr : decodeRegisterZ v n π k raw = some y
    · have hScale : scale raw * star (scale raw) = ((‖scale raw‖^2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [hr, if_true, Matrix.vecMulVec_apply, Pi.star_apply, encodeRegister_decodeZ_factor, w]
      change (scale raw * ψ y r) * star (scale raw * ψ y s) =
        ((‖scale raw‖^2 : ℝ) : ℂ) * (ψ y r * star (ψ y s))
      rw [star_mul, ← hScale]
      ring
    · simp [hr, w]
  simp only [hTerm, ← Finset.sum_mul, ← Complex.ofReal_sum, hW, Complex.ofReal_one, one_mul, Matrix.vecMulVec_apply,
    Pi.star_apply]

/-- In a good history the logical output has its prescribed amplitude,
while the unmeasured reference may be an arbitrary subnormalized vector. -/
theorem decodedRegisterZDensity_product {E : Type*} (v n : ℕ) (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (target : QState n) (aux : E → ℂ) (y : Qubits n) :
    decodedRegisterZDensity v n π k (fun b e => target b * aux e) y =
      ((‖target y‖^2 : ℝ) : ℂ) • Matrix.vecMulVec aux (star aux) := by
  rw [decodedRegisterZDensity_eq]
  have h : target y * star (target y) = ((‖target y‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  ext e f
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul, star_mul, ← h]
  ring

/-- The literal strict output read merges with the final pad average to give
exactly the target Born probability times the history's acceptance weight. -/
theorem decodedRegisterZ_terminalPad_good {m : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (k : RegisterKeys v n)
    (target : QState n) (aux : ((Fin m → ZMod 2) × R) → ℂ) (y : Qubits n)
    (K : Matrix B ((Fin m → ZMod 2) × R) ℂ) :
    let W := Fin m → ZMod 2
    let X := decodedRegisterZDensity v n π k (fun b e => target b * aux e) y
    let D := traceExtracted (Matrix.vecMulVec aux (star aux))
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) K =
      ‖target y‖^2 * refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ D) K := by
  apply factorizableTerminalSample_mass
  rw [decodedRegisterZDensity_product]
  ext r s
  simp only [traceExtracted, Matrix.of_apply, Matrix.smul_apply, ← Finset.smul_sum]

/-- All live low-weight native histories have the same terminal sampler
after strict decoding and the unused pad average. Histories can carry
different retained keys, auxiliary states and ciphertext continuations. -/
theorem lowWeightDecoded_terminalSampler {m v n steps : ℕ} {R B Reports V : Type*}
    [Fintype R] [Fintype B] [Fintype Reports] [DecidableEq R] [AddCommMonoid V] [Module ℂ V]
    (p : LowWeightHistory Reports V (Qubits n → Matrix ((Fin m → ZMod 2) × R) ((Fin m → ZMod 2) × R) ℂ) steps)
    (input : V) (π : Equiv.Perm (Positions v)) (keys : (Fin steps → Reports) → RegisterKeys v n)
    (target : QState n) (aux : (Fin steps → Reports) → ((Fin m → ZMod 2) × R) → ℂ)
    (K : (Fin steps → Reports) → Matrix B ((Fin m → ZMod 2) × R) ℂ)
    (hIdeal : ∀ log, p.honestAt log input =
      decodedRegisterZDensity v n π (keys log) (fun b e => target b * aux log e)) (y : Qubits n) :
    let W := Fin m → ZMod 2
    let q := ∑ log : Fin steps → Reports,
      if p.passesAt log then refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ
        traceExtracted (Matrix.vecMulVec (aux log) (star (aux log)))) (K log) else 0
    (∑ log : Fin steps → Reports, (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W,
      refMass ((binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * p.liveAt log input y *
        (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) (K log)) = ‖target y‖^2 * q := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro log _
  rw [p.liveAt_eq]
  cases hPass : p.passesAt log
  · simp only [Bool.false_eq_true, if_false, LinearMap.zero_apply, Pi.zero_apply,
      Matrix.mul_zero, Matrix.zero_mul, refMass, Matrix.trace_zero, Complex.zero_re,
      Finset.sum_const_zero, mul_zero]
  · simp only [if_true, hIdeal]
    exact decodedRegisterZ_terminalPad_good v n π (keys log) target (aux log) y (K log)

private theorem cvqcPrivate8_logicalInstruction_product {n : ℕ} {E : Type*} (g : RealInstr n)
    (ψ : Qubits n → Unit → ℂ) (aux : E → ℂ) :
    logicalInstruction g (fun b e => ψ b () * aux e) =
      fun b e => logicalInstruction g ψ b () * aux e := by
  funext b e
  cases g with
  | h i => simp only [logicalInstruction, logicalHadamardAt, Finset.sum_mul, mul_assoc]
  | ccz i j k => simp only [logicalInstruction]; split <;> ring

private theorem cvqcPrivate8_logicalSchedule_product {n : ℕ} {E : Type*} (gs : List (RealInstr n))
    (ψ : Qubits n → Unit → ℂ) (aux : E → ℂ) :
    gs.foldl (fun φ g => logicalInstruction g φ) (fun b e => ψ b () * aux e) =
      fun b e => (gs.foldl (fun φ g => logicalInstruction g φ) ψ) b () * aux e := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, cvqcPrivate8_logicalInstruction_product]
    exact ih (logicalInstruction g ψ)

private theorem cvqcPrivate8_encodeRegister_product_scale {n v : ℕ} {E : Type*} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v n) (ψ : QState n) (aux : E → ℂ) (c : ℂ) :
    c • encodeRegister v n π k (fun b e => ψ b * aux e) =
      encodeRegister v n π k (fun b e => ψ b * (c * aux e)) := by
  funext b e
  simp only [encodeRegister, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Each completed raw authenticated gate record has the same ideal decoded
logical Born weights. The record-dependent scalar stays in the reference
density, allowing coherent histories to be joined before final pad erasure. -/
theorem HonestAuthenticatedSchedule.decodedDensity_product {v n : ℕ} {E : Type*}
    {π : Equiv.Perm (Positions v)} {gs : List (RealInstr n)}
    (P : HonestAuthenticatedSchedule v n E π gs) (raw : InstructionRecords v gs) (k : RegisterKeys v n)
    (initial : QState n) (aux : E → ℂ) (y : Qubits n) :
    let state := encodeRegister v n π k (fun b e => initial b * aux e)
    let goal := gs.foldl (fun φ g => logicalInstruction g φ) (fun b (_ : Unit) => initial b)
    ((P.runPhysical raw k state).elim 0 (fun out => decodedStateZDensity v n π out.1 out.2 y)) =
      (P.frameTrace raw k).elim 0 (fun out => ((‖goal y ()‖^2 : ℝ) : ℂ) •
        Matrix.vecMulVec (out.2 • aux) (star (out.2 • aux))) := by
  dsimp only
  have h := P.runPhysical_factor raw k (fun b e => initial b * aux e) 1
  simp only [one_smul, one_mul] at h
  rw [h, cvqcPrivate8_logicalSchedule_product gs (fun b (_ : Unit) => initial b) aux]
  cases hRecord : P.frameTrace raw k with
  | none => rfl
  | some out =>
    simp only [Option.map_some, Option.elim_some, cvqcPrivate8_encodeRegister_product_scale]
    exact decodedRegisterZDensity_product v n π out.1
      (fun b => (gs.foldl (fun φ g => logicalInstruction g φ) (fun b (_ : Unit) => initial b)) b ())
      (out.2 • aux) y

end QSampVerif.TrapCode

end


