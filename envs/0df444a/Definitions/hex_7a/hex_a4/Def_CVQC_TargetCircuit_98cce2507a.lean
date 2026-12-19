-- Prove2me | Definitions.hex_7a.hex_a4.Def_CVQC_TargetCircuit_98cce2507a
-- name    : CVQC_TargetCircuit_98cce2507a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:28:25.021438+00:00
-- url     : https://prove2.me/theorems/7aa45b42-0144-5b36-8d89-f8e509872177
-- title:
--   Target Clear Loaded Gate
-- statement:
--   - **Target Clear Loaded Gate.** The loaded clear gate input keeps an arbitrary live and retired amplitude with the original unopened normalized resource product.
--   - **Target Chronological Hadamard Flow.** The original chronological H clear row yields either the next compiled logical state with its same carried amplitude, or zero. The separate trap statement also applies at the first high-weight read.
--   - **Target Clear CCZ Handoff.** Opening an original clear CCZ boundary supplies the native six working packets, the original active resource tensor, and the same unopened and retired packets in its outside reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetClearLoadedGate](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearLoadedGate.lean), [Lem_QSampVerif_ProtocolTargetChronologicalHadamardFlow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChronologicalHadamardFlow.lean), [Lem_QSampVerif_ProtocolTargetClearCCZHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearCCZHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetClearLoadedGate.lean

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

import Definitions.hex_a2.hex_ab.Def_CVQC_TargetCircuit_9609d416a2
import Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12
import Definitions.hex_b5.hex_48.Def_CVQC_TargetCircuit_cd17c11093
import Definitions.hex_47.hex_a0.Def_CVQC_TargetCircuit_6b286d8497
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearLoadedGate


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate1_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate1_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

abbrev TargetGateLivePast (v lam : ℕ) (C : TargetCircuit) (R : Type) (i : ℕ) :=
  RegisterBasis v (cvqcPrivate1_Width lam C) × targetGatePastBasis v lam C R i

/-- The loaded clear gate input keeps an arbitrary live and retired
amplitude with the original unopened normalized resource product. -/
noncomputable def targetClearLoadedGate {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ψ : TargetGateLivePast v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) : ℂ :=
  targetClearGateFuture v lam C orders i (cvqcPrivate1_Last lam C-i) x.2.1 * ψ (x.1,x.2.2)

private theorem cvqcPrivate1_targetClearGateFuture_reindex_length {v lam : ℕ} {C : TargetCircuit} (orders : ℕ → Fin 3 → Bool)
    (i : ℕ) {a b : ℕ} (e : a = b) (x : targetGateFutureBasis v lam C i a) :
    targetClearGateFuture v lam C orders i a x =
      targetClearGateFuture v lam C orders i b (cast (congrArg (targetGateFutureBasis v lam C i) e) x) := by
  cases e
  rfl

/-- Open the head of the original future bank without touching the
arbitrary live and retired amplitude. -/
theorem targetClearLoadedGate_open {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (orders : ℕ → Fin 3 → Bool) (i : Fin (cvqcPrivate1_Last lam C)) (ψ : TargetGateLivePast v lam C R i → ℂ)
    (x : TargetGateBoundaryBasis v lam C R i) :
    let z := targetGateBoundaryOpen R i x
    targetClearLoadedGate orders i ψ x =
      (targetClearGateFresh v lam C orders i z.2.1 *
        targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate1_Last lam C-(i.val+1)) z.2.2.1) *
        ψ (z.1,z.2.2.2) := by
  intro z
  unfold targetClearLoadedGate
  have h := cvqcPrivate1_targetClearGateFuture_reindex_length orders i (targetGateRemaining_succ i) x.2.1
  exact congrArg (· * ψ (x.1,x.2.2)) h

/-- Loading the unopened original bank changes no clear mass. -/
theorem targetClearLoadedGate_mass {v lam : ℕ} {C : TargetCircuit} {R : Type} [Fintype R]
    (orders : ℕ → Fin 3 → Bool) (i : ℕ) (ψ : TargetGateLivePast v lam C R i → ℂ) :
    nativePlainMass (targetClearLoadedGate orders i ψ) = nativePlainMass ψ := by
  let E : TargetGateBoundaryBasis v lam C R i ≃
      targetGateFutureBasis v lam C i (cvqcPrivate1_Last lam C-i) × TargetGateLivePast v lam C R i :=
    { toFun := fun x => (x.2.1,x.1,x.2.2)
      invFun := fun x => (x.2.1,x.1,x.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let φ (z : targetGateFutureBasis v lam C i (cvqcPrivate1_Last lam C-i) × TargetGateLivePast v lam C R i) :=
    targetClearGateFuture v lam C orders i (cvqcPrivate1_Last lam C-i) z.1 * ψ z.2
  change nativePlainMass (φ ∘ E) = _
  rw [nativePlainMass_comp_equiv]
  unfold nativePlainMass
  rw [Fintype.sum_prod_type]
  simp only [φ,norm_mul,mul_pow,←Finset.mul_sum,←Finset.sum_mul]
  change nativePlainMass (targetClearGateFuture v lam C orders i (cvqcPrivate1_Last lam C-i)) * nativePlainMass ψ = _
  rw [targetClearGateFuture_mass,one_mul]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChronologicalHadamardFlow


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate2_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate2_HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The original chronological H clear row yields either the next
compiled logical state with its same carried amplitude, or zero. The
separate trap statement also applies at the first high-weight read. -/
theorem targetChronologicalHadamard_compiledRow {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (b : TargetPadRefinement lam C) (choice : Fin (cvqcPrivate2_Last lam C) → Fin 3 → Bool)
    (i : Fin (cvqcPrivate2_Last lam C)) (wire : Fin (cvqcPrivate2_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h wire)
    (ξ : TargetGateOutside v lam C R i → ℂ) (q : cvqcPrivate2_HWord v × cvqcPrivate2_HWord v) (y : cvqcPrivate2_HWord v)
    (hY : y ∈ strictBellWords v 1 π (fun _ => b.hadamard i)) :
    let k := targetReadGateStart lam C i.val
    let B := targetChronologicalBasis v lam C R hOut split tracks
    let e₀ := Equiv.cast (targetChronologicalBasis_boundary v lam C R hOut split tracks i i.isLt.le)
    let e₁ : B (k+1) ≃ TargetGateBoundaryBasis v lam C R (i.val+1) := Equiv.cast (by
      change targetChronologicalBasis v lam C R hOut split tracks (targetReadGateStart lam C i.val+1) = _
      rw [← targetChronologicalHadamardSucc i wire hGate]
      exact targetChronologicalBasis_boundary v lam C R hOut split tracks _ i.isLt)
    let input := e₀.trans (targetGateHadamardInput R i wire hGate)
    let result := e₁.trans (targetGateHadamardOutput R i wire hGate).symm
    let width : 1*(3*7^v+3*7^v) = targetReadPadWidth v lam C k :=
      congrArg (targetRoundPadWidth v) (targetReadRound_hadamard lam C i wire hGate).symm
    let zero : Pad (Positions v) := ⟨0,0⟩
    let ψ (c : Qubits (cvqcPrivate2_Width lam C)) r := targetLogicalStateAt lam C i c * ξ r
    let φ (c : Qubits (cvqcPrivate2_Width lam C)) r := targetLogicalStateAt lam C (i.val+1) c * ξ r
    let localIn (s : LoadedHadamardBasis v (cvqcPrivate2_Width lam C) (TargetGateOutside v lam C R i)) :=
      encodeRegister v (cvqcPrivate2_Width lam C) (Equiv.refl _) (fun _ => zero) ψ s.2.1 s.2.2 *
        encryptedHadamardResource v (Equiv.refl _) zero zero s.1.1 s.1.2
    let U := targetChronologicalPrepare R hOut split tracks choice (some (π,b)) k
    let row := fun z => (U *ᵥ (localIn ∘ input)) (Equiv.cast (congrArg NativeMeasuredWord width) (y+q.1),z)
    let ideal := fun z => encodeRegister v (cvqcPrivate2_Width lam C) (Equiv.refl _) (fun _ => zero) φ
      (result z).1 (result z).2
    (nativeUseGroupLowWeight v (.hadamard 0) q → ∃ scalar : ℂ, row = scalar • ideal) ∧
      (¬nativeUseGroupAvoidsTrap v π (.hadamard 0) q → row = 0) := by
  intro k B e₀ e₁ input result width zero ψ φ localIn U row ideal
  have hRow := targetChronologicalHadamard_clearRow R hOut π split tracks b choice i wire hGate ψ (y+q.1)
  change row = (fun z => targetHadamardDecodedPlainInput v (cvqcPrivate2_Width lam C) π wire (b.hadamard i) ψ (y+q.1,result z)) at hRow
  constructor
  · intro hLow
    have h := targetHadamardDecodedPlainInput_lowWeight v (cvqcPrivate2_Width lam C) π wire (b.hadamard i) ψ q y hY hLow
    have hLogical : logicalHadamardAt wire ψ = φ := by
      funext a r
      simp only [φ,targetLogicalStateAt_succ lam C i a,hGate,logicalInstruction,ψ,logicalHadamardAt,
        Finset.sum_mul,mul_assoc]
    rw [hLogical] at h
    have hOuter := hRow.trans (congrArg (fun χ => χ ∘ result) h)
    split at hOuter
    · exact ⟨_,hOuter⟩
    · exact ⟨0,hOuter.trans (by rw [zero_smul]; rfl)⟩
  · intro hTrap
    have h := targetHadamardDecodedPlainInput_trapZero v (cvqcPrivate2_Width lam C) π wire (b.hadamard i) ψ q y hY hTrap
    exact hRow.trans (congrArg (fun χ => χ ∘ result) h)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetClearCCZHandoff


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ
open scoped Classical

private abbrev cvqcPrivate3_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate3_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- Opening an original clear CCZ boundary supplies the native six
working packets, the original active resource tensor, and the same
unopened and retired packets in its outside reference. -/
theorem targetClearGateState_cczInput {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (orders : ℕ → Fin 3 → Bool)
    (i : Fin (cvqcPrivate3_Last lam C)) (a d e : Fin (cvqcPrivate3_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz a d e)
    (b : UseDecodedRecord) (ξ : targetGatePastBasis v lam C R i → ℂ) (x : TargetGateBoundaryBasis v lam C R i) :
    let π := Equiv.refl (Positions v)
    let zero : Pad (Positions v) := ⟨0,0⟩
    let op := targetCCZOperandEmbedding lam C i ![a,d,e] hGate
    let chosen := useDecodedBit b.2.2
    let selected := orderedNativeUseMembers chosen (orders i)
    let F := TargetGateOutside v lam C R i
    let Inactive := Fin 3 → GadgetMemberEndpoint 2 → Report v
    let Ref := TargetCCZGateOutside v lam C R i op
    let state := targetGateCCZInput R i a d e hGate op split tracks selected x
    let φ (l : Qubits (cvqcPrivate3_Width lam C)) (r : Inactive × F) :=
      targetLogicalStateAt lam C i l * (targetUseUnusedMembers π (fun _ => zero) chosen r.1 *
        (targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate3_Last lam C-(i.val+1)) r.2.1 * ξ r.2.2))
    let focus := focusSelectedRegister op π (fun _ => zero) φ
    let ψ (l : Qubits 6) (r : Ref) := (magicState (l 0,l 1,l 2) : ℂ) *
      focus ![l 3,l 4,l 5] (r.2.1,(r.1,r.2.2))
    targetClearGateState v lam C orders i ξ x = nativeUseClearBoundary v split tracks b 0 ψ state := by
  intro π zero op chosen selected F Inactive Ref state φ focus ψ
  let z := targetGateBoundaryOpen R i x
  let fresh : TargetCCZGateFreshBasis v := cast (targetGateFresh_ccz v i a d e hGate) z.2.1
  let packetInput := (z.1,fresh,z.2.2)
  let join : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  have hCoord := targetCCZSelectedRegisterInput_at v op split tracks selected packetInput
  change (∀ j : Fin 3, state.1 (join (Sum.inl j)) = fresh.1 j) ∧
    (∀ j : Fin 3, state.1 (join (Sum.inr j)) = z.1 (op j)) ∧
    state.2.2.2.2 = ((selectedRegister op (Report v) z.1).2,z.2.2) at hCoord
  have hMagic : state.1 ∘ Fin.castAdd 3 = fresh.1 := funext hCoord.1
  have hLive : state.1 ∘ Fin.natAdd 3 = z.1 ∘ op := funext hCoord.2.1
  have hRef := hCoord.2.2
  have hAux := targetCCZSelectedRegisterInput_resources v op split tracks selected packetInput
  let E := targetCCZLoadedAuxEquiv v split tracks selected
  let inactive := state.2.2.2.1
  let tail := state.2.1
  change (tail,inactive) = E fresh.2 at hAux
  have hAuxInput : E.symm (tail,inactive) = fresh.2 := by rw [hAux,E.symm_apply_apply]
  let prepared := nativeUseClearResourceTail v split tracks b 0 10 tail
  let other := targetUseUnusedMembers π (fun _ => zero) chosen inactive
  have hFresh : targetClearGateFresh v lam C orders i z.2.1 =
      authenticatedMagicColumn π (fun _ => zero) fresh.1 * (prepared * other) := by
    rw [targetClearGateFresh_ccz orders i a d e hGate]
    change authenticatedMagicColumn π (fun _ => zero) fresh.1 * targetClearCCZAux (orders i) fresh.2 = _
    have hLoaded := targetClearCCZAux_loaded v split tracks (orders i) b (tail,inactive)
    change targetClearCCZAux (orders i) (E.symm (tail,inactive)) = prepared * other at hLoaded
    rw [hAuxInput] at hLoaded
    rw [hLoaded]
  let δ (s : Bits) (r : Ref) := focus ![s.1,s.2.1,s.2.2] (r.2.1,(r.1,r.2.2))
  let r := state.2.2.2
  let q (j : Qubits 3) (t : Ref) := δ (j 0,j 1,j 2) t
  have hNative := encodeNativeUseInput π (fun _ => zero) δ state.1 r
  change encodeRegister v 6 π (fun _ => zero) ψ state.1 r =
    authenticatedMagicColumn π (fun _ => zero) (state.1 ∘ Fin.castAdd 3) *
      encodeRegister v 3 π (fun _ => zero) q (state.1 ∘ Fin.natAdd 3) r at hNative
  rw [hMagic,hLive] at hNative
  have hQ : (fun j (_ : Unit) => q j r) = fun j (_ : Unit) =>
      focus j ((selectedRegister op (Report v) z.1).2,(inactive,z.2.2)) := by
    funext j _
    have hBits : ![j 0,j 1,j 2] = j := funext fun p => by fin_cases p <;> rfl
    change focus ![j 0,j 1,j 2] (r.2.1,(inactive,r.2.2)) = _
    rw [hBits,show r.2 = ((selectedRegister op (Report v) z.1).2,z.2.2) from hRef]
  have hSlice : encodeRegister v 3 π (fun _ => zero) q (z.1 ∘ op) r =
      encodeRegister v 3 π (fun _ => zero) (fun j (_ : Unit) => q j r) (z.1 ∘ op) () := rfl
  have hSelect := encodeRegister_select op π (fun _ => zero) φ z.1 (inactive,z.2.2)
  change encodeRegister v (cvqcPrivate3_Width lam C) π (fun _ => zero) φ z.1 (inactive,z.2.2) =
    encodeRegister v 3 π (fun _ => zero) (fun j (_ : Unit) =>
      focus j ((selectedRegister op (Report v) z.1).2,(inactive,z.2.2))) (z.1 ∘ op) () at hSelect
  rw [hSlice,hQ,← hSelect] at hNative
  let next (t : F) := targetClearGateFuture v lam C orders (i.val+1) (cvqcPrivate3_Last lam C-(i.val+1)) t.1 * ξ t.2
  let logical (c : Qubits (cvqcPrivate3_Width lam C)) (_ : Unit) := targetLogicalStateAt lam C i c
  let pending (t : Inactive × F) := targetUseUnusedMembers π (fun _ => zero) chosen t.1 * next t.2
  have hEncode := encodeRegister_mulRef v (cvqcPrivate3_Width lam C) π (fun _ => zero) logical
    (fun _ : Inactive × F => ()) pending z.1 (inactive,z.2.2)
  have hφ : φ = fun c t => pending t * logical c () := by
    funext c t
    exact mul_comm _ _
  rw [hφ,hEncode] at hNative
  have hOpen := targetClearGateState_open orders i ξ x
  change targetClearGateState v lam C orders i ξ x =
    encodeRegister v (cvqcPrivate3_Width lam C) π (fun _ => zero) (fun c t => logical c () * next t) z.1 z.2.2 *
      targetClearGateFresh v lam C orders i z.2.1 at hOpen
  have hOld := encodeRegister_mulRef v (cvqcPrivate3_Width lam C) π (fun _ => zero) logical (fun _ : F => ()) next z.1 z.2.2
  have hSwap : (fun c t => logical c () * next t) = fun c t => next t * logical c () := by
    funext c t
    exact mul_comm _ _
  rw [hOpen,hSwap,hOld,hFresh]
  change _ = (prepared * 1) * encodeRegister v 6 π (fun _ => zero) ψ state.1 r
  rw [mul_one,hNative]
  change (next z.2.2 * encodeRegister v (cvqcPrivate3_Width lam C) π (fun _ => zero) logical z.1 ()) *
        (authenticatedMagicColumn π (fun _ => zero) fresh.1 * (prepared * other)) =
    prepared * (authenticatedMagicColumn π (fun _ => zero) fresh.1 * ((other * next z.2.2) *
      encodeRegister v (cvqcPrivate3_Width lam C) π (fun _ => zero) logical z.1 ()))
  ac_rfl

end QSampVerif

end


