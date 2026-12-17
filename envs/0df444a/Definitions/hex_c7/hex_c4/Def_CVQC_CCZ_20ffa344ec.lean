-- Prove2me | Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
-- name    : CVQC_CCZ_20ffa344ec
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T03:07:25.934271+00:00
-- url     : https://prove2.me/theorems/c7c46929-d041-5edc-9f6e-47d556b9afe4
-- title:
--   CCZ Native Last Read Twirl
-- statement:
--   - **CCZ Native Last Read Twirl.** Expose the last ciphertext packet to the measured word and leave the exact prefix and private reference coordinates in the surviving matrix basis.
--   - **Triorthogonal One Bad.** Visible Z-basis support of the honest encoded zero ancilla. These translations also stabilize every encoded input on the data block.
--   - **Triorthogonal Syndrome Reports.** A compatible Z-syndrome branch has the same fine-grained encrypted ancilla amplitude as the honest branch, times a phase depending only on the fixed syndrome-register Pauli, the consumed key, and its raw report. The propagated data mask does not enter that phase.
--   - **Triorthogonal Honest Syndrome.** The encoded plus seed has exactly the strict logical-zero amplitude in the X readout basis.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeLastReadTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLastReadTwirl.lean), [Lem_QSampVerif_TriorthogonalOneBad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalOneBad.lean), [Lem_QSampVerif_TriorthogonalSyndromeReports](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalSyndromeReports.lean), [Lem_QSampVerif_TriorthogonalHonestSyndrome](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalHonestSyndrome.lean), [Lem_QSampVerif_CCZDeferredReadPlan](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDeferredReadPlan.lean), [Lem_QSampVerif_CCZDeferredPhysicalPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDeferredPhysicalPath.lean), [Lem_QSampVerif_CCZPhysicalGateInstruments](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZPhysicalGateInstruments.lean), [Lem_QSampVerif_CCZNativeHadamardResourceNorm](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeHadamardResourceNorm.lean), [Lem_QSampVerif_TriorthogonalPauliExpansion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalPauliExpansion.lean), [Lem_QSampVerif_TriorthogonalLocalOverlap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalLocalOverlap.lean), [Lem_QSampVerif_TriorthogonalOneBadBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TriorthogonalOneBadBudget.lean), [Lem_QSampVerif_CCZDecoderReduction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDecoderReduction.lean), [Lem_QSampVerif_CCZDecoderJointBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZDecoderJointBudget.lean), [Lem_QSampVerif_CCZUsePlaintextBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZUsePlaintextBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeLastReadTwirl.lean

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

import Definitions.hex_de.hex_a7.Def_CVQC_QuantumCircuits_13665c1257
import Definitions.hex_35.hex_43.Def_CVQC_CCZ_825584ca9f
import Definitions.hex_52.hex_79.Def_CVQC_CCZ_ad479dd2fc
import Definitions.hex_9f.hex_5e.Def_CVQC_Cryptography_22d36056cd
import Definitions.hex_e1.hex_39.Def_CVQC_Authentication_2ec33d642b
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Basis
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_89.hex_72.Def_CVQC_Authentication_e05bbf2760
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Mathlib.Analysis.Matrix.Order


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeLastReadTwirl


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open TrapCode Distillation
open scoped Matrix Classical

private abbrev cvqcPrivate1_LiveBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref
private abbrev cvqcPrivate1_DirectWord (v : ℕ) := Fin (3 * 7 ^ v) → ZMod 2

private noncomputable instance cvqcPrivate1_instFintypePadPositions (v : ℕ) : Fintype (Pad (Positions v)) :=
  Fintype.ofEquiv _ (padComponents (Positions v))

/-- Expose the last ciphertext packet to the measured word and leave the exact
prefix and private reference coordinates in the surviving matrix basis. -/
noncomputable def lastPacketPreparation (v n : ℕ) (Ref : Type*) :
    Matrix (Report v × cvqcPrivate1_LiveBasis v n Ref) (cvqcPrivate1_LiveBasis v (n + 1) Ref) ℂ :=
  Matrix.of fun x y => if y = (Fin.snoc x.2.1 x.1,x.2.2) then 1 else 0

theorem lastPacketPreparation_apply {Ref : Type*} [Fintype Ref]
    (v n : ℕ) (ψ : RegisterBasis v (n + 1) → Ref → ℂ) (x : Report v) (s : cvqcPrivate1_LiveBasis v n Ref) :
    (lastPacketPreparation v n Ref *ᵥ (fun y => ψ y.1 y.2)) (x,s) = ψ (Fin.snoc s.1 x) s.2 := by
  simp only [Matrix.mulVec, dotProduct, lastPacketPreparation, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Apply a pad on the measured last packet only. The prefix ciphertext and
private reference coordinates are never relabeled. -/
noncomputable def padLastPacket {Ref : Type*} {v n : ℕ}
    (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (ψ : RegisterBasis v (n + 1) → Ref → ℂ) (x : RegisterBasis v (n + 1)) (r : Ref) : ℂ :=
  encrypt π p (fun z t => ψ (Fin.snoc (Fin.init x) z) t) (x (Fin.last n)) r

theorem physicalReadLast_pad_apply {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (p e : Pad (Positions v))
    (ψ : RegisterBasis v (n + 1) → Ref → ℂ) (raw : Report v) (x : RegisterBasis v n) (r : Ref) :
    physicalReadLast basis raw (padLastPacket (Equiv.refl _) e (padLastPacket π p ψ)) x r =
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p
        (fun z (s : cvqcPrivate1_LiveBasis v n Ref) => ψ (Fin.snoc s.1 z) s.2))) raw (x,r) := by
  rw [physicalReadLast_eq_basisAmplitude]
  have h (z : Report v) (s : cvqcPrivate1_LiveBasis v n Ref) :
      padLastPacket (Equiv.refl _) e (padLastPacket π p ψ) (Fin.snoc s.1 z) s.2 =
        encrypt (Equiv.refl _) e (encrypt π p (fun z s => ψ (Fin.snoc s.1 z) s.2)) z s := by
    simp only [padLastPacket, Fin.init_snoc, Fin.snoc_last]
    rfl
  rw [show (fun z (s : cvqcPrivate1_LiveBasis v n Ref) =>
    padLastPacket (Equiv.refl _) e (padLastPacket π p ψ) (Fin.snoc s.1 z) s.2) = _ from funext fun z => funext (h z)]

/-- The compiled adversarial X/Z cut is the exact averaged Fourier expansion
of the native trailing-wire read used for the three Figure 10 outcomes. -/
theorem nativeLastRead_twirl_attackedDyads {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (basis : MeasurementBasis) (π : Equiv.Perm (Positions v))
    (M : Matrix (cvqcPrivate1_DirectWord v × B) (cvqcPrivate1_DirectWord v × cvqcPrivate1_LiveBasis v n Ref) ℂ)
    (raw : Report v) (decoded : Bool) (ψ χ : RegisterBasis v (n + 1) → Ref → ℂ) :
    let a := physicalDirectUseRound v basis π (lastPacketPreparation v n Ref) M raw decoded
    (∑ p : Pad (Positions v), if basis.decode v π p raw = some decoded then
      ∑ e : Pad (Positions v),
        let R := retainedPauliResidual a.attack (directWordPad v basis e) a.raw
        let F (φ : RegisterBasis v (n + 1) → Ref → ℂ) := R *ᵥ (fun s : cvqcPrivate1_LiveBasis v n Ref =>
          physicalReadLast basis raw (padLastPacket (Equiv.refl _) e (padLastPacket π p φ)) s.1 s.2)
        Matrix.vecMulVec (F ψ) (star (F χ))
      else 0) = (Fintype.card (cvqcPrivate1_DirectWord v) : ℂ) •
        acceptingTwirlRound a.prepare a.attack a.accept a.raw
          (Matrix.vecMulVec (fun x => ψ x.1 x.2) (star (fun x => χ x.1 x.2))) := by
  dsimp only
  have h := physicalDirectUseRound_twirl_attackedDyads v basis π (lastPacketPreparation v n Ref)
    M raw decoded (fun x => ψ x.1 x.2) (fun x => χ x.1 x.2)
  dsimp only at h
  simp only [lastPacketPreparation_apply] at h
  have hVector (p e : Pad (Positions v)) (φ : RegisterBasis v (n + 1) → Ref → ℂ) :
      (fun s : cvqcPrivate1_LiveBasis v n Ref => physicalReadLast basis raw
        (padLastPacket (Equiv.refl _) e (padLastPacket π p φ)) s.1 s.2) =
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p
        (fun z (s : cvqcPrivate1_LiveBasis v n Ref) => φ (Fin.snoc s.1 z) s.2))) raw := by
    funext s
    exact physicalReadLast_pad_apply basis π p e φ raw s.1 s.2
  simpa only [hVector] using h

/-- Average the actual original pad of the native trailing packet and keep the
preceding ciphertext, the raw report, and the whole private reference. -/
noncomputable def nativeLastReadRawDensity {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v (n+1))
    (e : Pad (Positions v)) (raw : Report v) (decoded : Bool) (ψ : QAlgorithms.Qubits (n+1) → Ref → ℂ)
    (a a' : RegisterBasis v n) (r s : Ref) : ℂ :=
  (Fintype.card (Report v × Report v) : ℂ)⁻¹ * ∑ P : Report v × Report v,
    let p := padComponents (Positions v) P
    let F := physicalReadLast basis raw (padLastPacket (Equiv.refl _) e
      (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ))
    if basis.decode v π p raw = some decoded then F a r * star (F a' s) else 0

/-- A fixed low-weight history at the actual native trailing X/Z read removes
to the exact decoded logical projection, with the preceding authentication
map intact. A history caught by traps contributes zero. -/
theorem nativeLastReadRawDensity_lowWeight {Ref : Type*} {v n : ℕ}
    (basis : MeasurementBasis) (π : Equiv.Perm (Positions v)) (key : RegisterKeys v (n+1))
    (e : Pad (Positions v)) (raw : Report v) (decoded : Bool) (ψ : QAlgorithms.Qubits (n+1) → Ref → ℂ)
    (a a' : RegisterBasis v n) (r s : Ref) (he : (basis.flipSupport e).card < 3 ^ v) :
    nativeLastReadRawDensity basis π key e raw decoded ψ a a' r s =
      if basis.undetectedFlip v π e then
        let τ := encodeRegister v n π (fun j => key j.castSucc) (logicalReadLast basis decoded ψ)
        (Fintype.card (Report v) : ℂ)⁻¹ * (τ a r * star (τ a' s))
      else 0 := by
  let k' (j : Fin n) := key j.castSucc
  let φ (b : Bool) (t : cvqcPrivate1_LiveBasis v n Ref) :=
    encodeRegister v n π k' (fun x r => ψ (Fin.snoc x b) r) t.1 t.2
  have hInput (p : Pad (Positions v)) (x : Report v) (t : cvqcPrivate1_LiveBasis v n Ref) :
      encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ (Fin.snoc t.1 x) t.2 =
        encrypt π p (encodeWithTraps v φ) x t := by
    have hPrefix : (fun j : Fin n => Function.update key (Fin.last n) p j.castSucc) = k' := by
      funext j
      exact Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j)) p key
    rw [encodeRegister_last_as_packet, hPrefix, Function.update_self]
  have hRead (p : Pad (Positions v)) (z : RegisterBasis v n) (t : Ref) :
      physicalReadLast basis raw (padLastPacket (Equiv.refl _) e
        (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ)) z t =
      basis.amplitude (encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v φ))) raw (z,t) := by
    rw [physicalReadLast_eq_basisAmplitude]
    have h (x : Report v) (u : cvqcPrivate1_LiveBasis v n Ref) :
      padLastPacket (Equiv.refl _) e (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ)
        (Fin.snoc u.1 x) u.2 = encrypt (Equiv.refl _) e (encrypt π p (encodeWithTraps v φ)) x u := by
      simp only [padLastPacket, Fin.init_snoc, Fin.snoc_last, encrypt, hInput]
    rw [show (fun x (u : cvqcPrivate1_LiveBasis v n Ref) => padLastPacket (Equiv.refl _) e
      (encodeRegister v (n+1) π (Function.update key (Fin.last n) p) ψ) (Fin.snoc u.1 x) u.2) = _ from
        funext fun x => funext (h x)]
  have hOutput (z : RegisterBasis v n) (t : Ref) :
      basis.logicalRead φ decoded (z,t) =
        encodeRegister v n π k' (logicalReadLast basis decoded ψ) z t := by
    cases basis with
    | z => rfl
    | x =>
      unfold MeasurementBasis.logicalRead φ encodeRegister logicalReadLast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro b _
      ring
  have h := basis.rawDensity_lowWeight_uniform v π e φ raw decoded (a,r) (a',s) he
  simpa only [nativeLastReadRawDensity, hRead, MeasurementBasis.decodedDensity, hOutput, k'] using h

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalOneBad


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode GardenHose
open scoped Matrix Classical

/-- Visible Z-basis support of the honest encoded zero ancilla. These translations
also stabilize every encoded input on the data block. -/
def trapXSupport (v : ℕ) : AddSubgroup (Report v) where
  carrier := {x | dataPart x ∈ Steane.checks v ∧ zeroPart x = 0}
  zero_mem' := ⟨(Steane.checks v).zero_mem, rfl⟩
  add_mem' := fun ha hb => by
    exact ⟨(Steane.checks v).add_mem ha.1 hb.1,
      show zeroPart _ + zeroPart _ = 0 by rw [ha.2, hb.2, add_zero]⟩
  neg_mem' := fun ha => by
    exact ⟨(Steane.checks v).neg_mem ha.1, show -zeroPart _ = 0 by rw [ha.2, neg_zero]⟩

/-- Visible X-basis support of the honest encoded plus ancilla, and the word labels
of the universal Z stabilizers of one trap-encoded block. -/
def trapZSupport (v : ℕ) : AddSubgroup (Report v) where
  carrier := {x | dataPart x ∈ Steane.checks v ∧ plusPart x = 0}
  zero_mem' := ⟨(Steane.checks v).zero_mem, rfl⟩
  add_mem' := fun ha hb => by
    exact ⟨(Steane.checks v).add_mem ha.1 hb.1,
      show plusPart _ + plusPart _ = 0 by rw [ha.2, hb.2, add_zero]⟩
  neg_mem' := fun ha => by
    exact ⟨(Steane.checks v).neg_mem ha.1, show -plusPart _ = 0 by rw [ha.2, neg_zero]⟩

private theorem cvqcPrivate2_strictDec_zero (v : ℕ) (x : BinaryWord (Fin (7 ^ v))) :
    strictDecZ (Steane.checks v) x = some false ↔ x ∈ Steane.checks v := by
  have hCheck : (∀ w ∈ Steane.checks v, w ⬝ᵥ x = 0) ↔ x ∈ binDual (Steane.checks v) := Iff.rfl
  have hDot : ((fun _ => (1 : ZMod 2)) ⬝ᵥ x) = ∑ j, x j := by simp [dotProduct]
  have hBit (a : ZMod 2) : decide (a = 1) = false ↔ a = 0 := by decide +revert
  rw [strictDecZ, Steane.mem_checks_iff]
  by_cases h : x ∈ binDual (Steane.checks v)
  · simp only [if_pos (hCheck.mpr h), Option.some.injEq, hDot, h, true_and]
    exact hBit _
  · have hn := hCheck.not.mpr h
    simp [hn, h]

/-- The actual strict Z decoder accepts syndrome zero exactly on the X-support subgroup
after unpadding and undoing the block permutation. -/
theorem decodeRawZ_zero_iff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw : Report v) :
    decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some false ↔
      rawZIndex π p raw ∈ trapXSupport v := by
  unfold decodeRawZ
  let a := rawZIndex π p raw
  change (if zeroTraps a then strictDecZ (Steane.checks v) (dataPart a) else none) = some false ↔
    dataPart a ∈ Steane.checks v ∧ zeroPart a = 0
  by_cases h : zeroTraps a <;> simp [h, cvqcPrivate2_strictDec_zero, ← zeroTraps_iff]

/-- The actual strict X decoder accepts syndrome plus exactly on the Z-support subgroup. -/
theorem decodeRawX_zero_iff (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw : Report v) :
    decodeRawX (strictDecX (Steane.checks v)) π p raw = some false ↔
      rawXIndex π p raw ∈ trapZSupport v := by
  unfold decodeRawX
  dsimp only
  have hs : strictDecX (Steane.checks v) (dataPart (rawXIndex π p raw)) =
      strictDecZ (Steane.checks v) (dataPart (rawXIndex π p raw)) := by
    unfold strictDecX strictDecZ
    rfl
  by_cases h : plusPart (rawXIndex π p raw) = 0
  · rw [if_pos h, hs, cvqcPrivate2_strictDec_zero]
    change _ ↔ _ ∧ plusPart (rawXIndex π p raw) = 0
    simp [h]
  · rw [if_neg h]
    change _ ↔ _ ∧ plusPart (rawXIndex π p raw) = 0
    simp [h]

private theorem cvqcPrivate2_encodeWithTraps_by_coset {Ref : Type*} (v : ℕ)
    (ψ : Bool → Ref → ℂ) (a : Report v) (r : Ref) :
    encodeWithTraps v ψ a r =
      if zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v) then
        plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v *
          ψ (CSS.logicalParity (dataPart a)) r else 0 := by
  unfold encodeWithTraps
  rw [zeroTraps_iff]
  by_cases ht : zeroPart a = 0
  · by_cases hc : dataPart a ∈ binDual (Steane.checks v)
    · simp only [ht, hc, true_and, if_true, CSS.logicalState_amplitude, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, mul_assoc]
    · simp [ht, hc, CSS.logicalState_amplitude]
  · simp [ht]

private theorem cvqcPrivate2_trap_phase_zero (v : ℕ) (z a : Report v)
    (hz : z ∈ trapZSupport v)
    (ha : zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v)) :
    z ⬝ᵥ a = 0 := by
  have h : z ⬝ᵥ a =
      dataPart z ⬝ᵥ dataPart a + zeroPart z ⬝ᵥ zeroPart a + plusPart z ⬝ᵥ plusPart a := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, dataPart, zeroPart, plusPart]
  have hd := ha.2 (dataPart z) hz.1
  rw [h, ha.1, hz.2, hd, dotProduct_zero, zero_dotProduct, add_zero, add_zero]

/-- The two visible support groups act trivially on an arbitrary trapped logical state,
including entanglement with a reference system. -/
theorem trapSupports_stabilize {Ref : Type*} (v : ℕ) (x z : Report v)
    (hx : x ∈ trapXSupport v) (hz : z ∈ trapZSupport v) (ψ : Bool → Ref → ℂ) :
    frame (z, x) (encodeWithTraps v ψ) = encodeWithTraps v ψ := by
  funext a r
  unfold frame
  dsimp only
  have ht : zeroPart (a + x) = zeroPart a := by
    change zeroPart a + zeroPart x = zeroPart a
    rw [hx.2, add_zero]
  have hd : dataPart (a + x) = dataPart a + dataPart x := rfl
  have hCode : dataPart (a + x) ∈ binDual (Steane.checks v) ↔
      dataPart a ∈ binDual (Steane.checks v) := by
    rw [hd]
    exact (binDual (Steane.checks v)).add_mem_iff_left (Steane.checks_le_binDual v hx.1)
  have hv := (Steane.mem_checks_iff v (dataPart x)).mp hx.1
  have hp : CSS.logicalParity (dataPart (a + x)) = CSS.logicalParity (dataPart a) := by
    rw [hd]
    change decide ((∑ i, (dataPart a + dataPart x) i) = 1) = decide ((∑ i, dataPart a i) = 1)
    simp [Pi.add_apply, Finset.sum_add_distrib, hv.2]
  rw [cvqcPrivate2_encodeWithTraps_by_coset, cvqcPrivate2_encodeWithTraps_by_coset, ht, hCode, hp]
  by_cases h : zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v)
  · have hShift : zeroPart (a + x) = 0 ∧ dataPart (a + x) ∈ binDual (Steane.checks v) :=
      ⟨ht.trans h.1, hCode.mpr h.2⟩
    rw [if_pos h, cvqcPrivate2_trap_phase_zero v z (a + x) hz hShift, PauliBinary.sign_zero, one_mul]
  · simp [h]

/-- For each checked one-coordinate Pauli, the complete data amplitude equals the
paper's reconstructed coordinate Pauli, with its exact commutation phase. -/
theorem oneCoordinate_surviving_frame {Ref : Type*} (v : ℕ) (i : Fin 14)
    (a b : Report v) (u : Fin 9 → Report v) (q : Fin 3 → Report v)
    (hz : ∀ c, zCheckFlip i a c + u c ∈ trapXSupport v)
    (hx : ∀ c, xCheckFlip i b c + q c ∈ trapZSupport v)
    (ψ : Bool → Ref → ℂ) (out : Report v) (r : Ref) :
    let m := reconstructedMask i u q
    frame (b, a) (encodeWithTraps v ψ) out r =
      sign (m.2 ⬝ᵥ (a + m.1)) * frame (m.2, m.1) (encodeWithTraps v ψ) out r := by
  dsimp only
  let m := reconstructedMask i u q
  have hg := oneCoordinate_accepted_masks (trapXSupport v) (trapZSupport v) i a b u q hz hx
  have hS := trapSupports_stabilize v (a + m.1) (b + m.2) hg.1 hg.2 ψ
  have hM := frame_merge (m.2, m.1) (b + m.2, a + m.1) (encodeWithTraps v ψ) out r
  have hb (x y : ZMod 2) : x + (y + x) = y := by decide +revert
  have hX : m.1 + (a + m.1) = a := funext fun j => hb (m.1 j) (a j)
  have hZ : m.2 + (b + m.2) = b := funext fun j => hb (m.2 j) (b j)
  simp only [hS, hX, hZ] at hM
  change frame (b, a) (encodeWithTraps v ψ) out r =
    sign (m.2 ⬝ᵥ (a + m.1)) * frame (m.2, m.1) (encodeWithTraps v ψ) out r
  rw [hM, ← mul_assoc, ← sign_add]
  have hz' (x : ZMod 2) : x + x = 0 := by decide +revert
  rw [hz', PauliBinary.sign_zero, one_mul]


abbrev CoordinateTriple (v : ℕ) := Fin 3 → Report v
abbrev CoordinateFrame (v : ℕ) := CoordinateTriple v × CoordinateTriple v

private noncomputable def cvqcPrivate2_trapBasis (v : ℕ) (b : Bool) (a : Report v) : ℂ :=
  encodeWithTraps v (fun t (_ : Unit) => if t = b then 1 else 0) a ()

/-- Encode the accused physical coordinate on each of the three blocks, with an arbitrary
joint input and an arbitrary reference for the remaining physical coordinates. -/
noncomputable def encodeTrapCoordinate {Ref : Type*} (v : ℕ) (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (out : CoordinateTriple v) (r : Ref) : ℂ :=
  ∑ b : Fin 3 → Bool, (∏ j, cvqcPrivate2_trapBasis v (b j) (out j)) * ψ b r

/-- A triple of coordinate Paulis, in bit-flip then phase-flip order. -/
noncomputable def coordinatePauli {Ref : Type*} {v : ℕ} (p : CoordinateFrame v)
    (ψ : CoordinateTriple v → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) : ℂ :=
  (∏ j, sign (p.2 j ⬝ᵥ (out j + p.1 j))) * ψ (out + p.1) r

/-- Outcome-flipping components of all syndrome-register Pauli factors. -/
abbrev SyndromeFlips (v : ℕ) := (Fin 3 → Fin 9 → Report v) × (Fin 3 → Fin 3 → Report v)

/-- Phase labels and bit-flip labels of the source's reconstructed Pauli. -/
def reconstructedTriple {v : ℕ} (i : Fin 14) (Q : SyndromeFlips v) : CoordinateFrame v :=
  (fun j => (reconstructedMask i (Q.1 j) (Q.2 j)).1,
   fun j => (reconstructedMask i (Q.1 j) (Q.2 j)).2)

/-- Every accepted check shift belongs to the respective visible support subgroup. -/
def compatibleSyndromes {v : ℕ} (i : Fin 14) (p : CoordinateFrame v)
    (Q : SyndromeFlips v) : Prop :=
  (∀ j c, zCheckFlip i (p.1 j) c + Q.1 j c ∈ trapXSupport v) ∧
  (∀ j c, xCheckFlip i (p.2 j) c + Q.2 j c ∈ trapZSupport v)

/-- The Pauli commutation phase from the supported difference on the three coordinates. -/
noncomputable def reconstructionPhase {v : ℕ} (p R : CoordinateFrame v) : ℂ :=
  ∏ j, sign (R.2 j ⬝ᵥ (p.1 j + R.1 j))

/-- Coherent data across all three blocks is preserved with one fixed reconstructed Pauli
on every allowed refined syndrome branch. -/
theorem survivingCoordinateTriple {Ref : Type*} (v : ℕ) (i : Fin 14)
    (p : CoordinateFrame v) (Q : SyndromeFlips v) (h : compatibleSyndromes i p Q)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) :
    coordinatePauli p (encodeTrapCoordinate v ψ) out r =
      reconstructionPhase p (reconstructedTriple i Q) *
        coordinatePauli (reconstructedTriple i Q) (encodeTrapCoordinate v ψ) out r := by
  let R := reconstructedTriple i Q
  have hLocal (j : Fin 3) (b : Bool) :
      sign (p.2 j ⬝ᵥ (out j + p.1 j)) * cvqcPrivate2_trapBasis v b (out j + p.1 j) =
        sign (R.2 j ⬝ᵥ (p.1 j + R.1 j)) *
          (sign (R.2 j ⬝ᵥ (out j + R.1 j)) * cvqcPrivate2_trapBasis v b (out j + R.1 j)) := by
    exact oneCoordinate_surviving_frame v i (p.1 j) (p.2 j) (Q.1 j) (Q.2 j)
      (h.1 j) (h.2 j) (fun z (_ : Unit) => if z = b then 1 else 0) (out j) ()
  have hProduct (b : Fin 3 → Bool) :
      (∏ j, sign (p.2 j ⬝ᵥ (out j + p.1 j))) * (∏ j, cvqcPrivate2_trapBasis v (b j) (out j + p.1 j)) =
        (∏ j, sign (R.2 j ⬝ᵥ (p.1 j + R.1 j))) *
          ((∏ j, sign (R.2 j ⬝ᵥ (out j + R.1 j))) *
            (∏ j, cvqcPrivate2_trapBasis v (b j) (out j + R.1 j))) := by
    simp only [← Finset.prod_mul_distrib, hLocal]
  simp only [coordinatePauli, encodeTrapCoordinate, Pi.add_apply, Finset.mul_sum, ← mul_assoc]
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_assoc (reconstructionPhase p (reconstructedTriple i Q)), reconstructionPhase]
  rw [hProduct b]

/-- Finite linearity carries the individual surviving Pauli identity through an arbitrary
coherent expansion. The measured residual can depend on the refined raw record and retains
all interference terms. The common data Pauli is independent of the expansion coefficients. -/
theorem coherentSyndromeSurvivor {Ref Measured A : Type*} [Fintype A] (v : ℕ) (i : Fin 14)
    (Q : SyndromeFlips v) (terms : A → CoordinateFrame v)
    (amplitude : A → Measured → ℂ) (ψ : (Fin 3 → Bool) → Ref → ℂ) :
    ∃ residue : Measured → ℂ, ∀ w out r,
      (∑ j, if compatibleSyndromes i (terms j) Q then
        amplitude j w * coordinatePauli (terms j) (encodeTrapCoordinate v ψ) out r else 0) =
      residue w * coordinatePauli (reconstructedTriple i Q) (encodeTrapCoordinate v ψ) out r := by
  refine ⟨fun w => ∑ j, if compatibleSyndromes i (terms j) Q then
    amplitude j w * reconstructionPhase (terms j) (reconstructedTriple i Q) else 0, ?_⟩
  intro w out r
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : compatibleSyndromes i (terms j) Q
  · simp only [if_pos h, survivingCoordinateTriple _ _ _ _ h, mul_assoc]
  · simp [h]

/-- Only reports decoding to the zero syndrome can have nonzero amplitude on the
honest encoded computational zero check ancilla. -/
theorem zeroAncillaReport (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw : Report v)
    (h : encrypt π p (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) raw () ≠ 0) :
    decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some false := by
  rw [decodeRawZ_branch] at h
  cases he : decodeRawZ (strictDecZ (Steane.checks v)) π p raw with
  | none => simp [he] at h
  | some b =>
    cases b
    · rfl
    · simp [he] at h

/-- The honest encoded Hadamard-plus check ancilla is supported only on zero-syndrome X reports. -/
theorem plusAncillaReport (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw : Report v)
    (h : fourier (encrypt π p (encodeWithTraps v (fun b (_ : Unit) => hadamard b false))) raw () ≠ 0) :
    decodeRawX (strictDecX (Steane.checks v)) π p raw = some false := by
  rw [decodeRawX_branch] at h
  have h0 : (∑ d, hadamard true d * hadamard d false) = 0 := by
    change (hadamard * hadamard) true false = 0
    simp [hadamard_mul_self]
  cases he : decodeRawX (strictDecX (Steane.checks v)) π p raw with
  | none => simp [he] at h
  | some b =>
    cases b
    · rfl
    · simp only [he] at h
      rw [h0, mul_zero] at h
      exact (h rfl).elim

private theorem cvqcPrivate2_zIndex_shift (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw flip : Report v) :
    rawZIndex π p (raw + flip) = rawZIndex π p raw + flip ∘ π := by
  funext j
  change raw (π j) + flip (π j) + p.x (π j) = raw (π j) + p.x (π j) + flip (π j)
  rw [add_right_comm]

private theorem cvqcPrivate2_xIndex_shift (v : ℕ) (π : Equiv.Perm (Positions v)) (p : Pad (Positions v))
    (raw flip : Report v) :
    rawXIndex π p (raw + flip) = rawXIndex π p raw + flip ∘ π := by
  funext j
  change raw (π j) + flip (π j) + p.z (π j) = raw (π j) + p.z (π j) + flip (π j)
  rw [add_right_comm]

/-- Physical Z report acceptance of a nonzero shifted honest branch forces the exact
visible X support condition used in outer syndrome reconstruction. -/
theorem acceptedZReport_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw flip : Report v)
    (h : decodeRawZ (strictDecZ (Steane.checks v)) π p raw = some false)
    (hLive : encrypt π p (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1))
      (raw + flip) () ≠ 0) :
    flip ∘ π ∈ trapXSupport v := by
  have ha := (decodeRawZ_zero_iff v π p raw).mp h
  have hb := (decodeRawZ_zero_iff v π p (raw + flip)).mp (zeroAncillaReport v π p _ hLive)
  rw [cvqcPrivate2_zIndex_shift] at hb
  exact supportShift_of_two_reports _ _ _ ha hb

/-- Physical X report acceptance of a nonzero shifted honest branch forces the exact
visible Z support condition used in outer syndrome reconstruction. -/
theorem acceptedXReport_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (p : Pad (Positions v)) (raw flip : Report v)
    (h : decodeRawX (strictDecX (Steane.checks v)) π p raw = some false)
    (hLive : fourier (encrypt π p (encodeWithTraps v (fun b (_ : Unit) => hadamard b false)))
      (raw + flip) () ≠ 0) :
    flip ∘ π ∈ trapZSupport v := by
  have ha := (decodeRawX_zero_iff v π p raw).mp h
  have hb := (decodeRawX_zero_iff v π p (raw + flip)).mp (plusAncillaReport v π p _ hLive)
  rw [cvqcPrivate2_xIndex_shift] at hb
  exact supportShift_of_two_reports _ _ _ ha hb

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalSyndromeReports


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode GardenHose
open scoped Matrix Classical

private theorem cvqcPrivate3_add_binary_cancel (x : ZMod 2) : x + x = 0 := by decide +revert

private theorem cvqcPrivate3_zIndex_after_physical_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw shift a : Report v) :
    rawZIndex π k (raw + shift) + a = rawZIndex π k raw + (a + shift ∘ π) := by
  funext i
  change raw (π i) + shift (π i) + k.x (π i) + a i = raw (π i) + k.x (π i) + (a i + shift (π i))
  abel

private theorem cvqcPrivate3_xIndex_after_physical_shift (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw shift a : Report v) :
    rawXIndex π k (raw + shift) + a = rawXIndex π k raw + (a + shift ∘ π) := by
  funext i
  change raw (π i) + shift (π i) + k.z (π i) + a i = raw (π i) + k.z (π i) + (a i + shift (π i))
  abel

private theorem cvqcPrivate3_fourier_phaseShift {ι Ref : Type*} [Fintype ι] [DecidableEq ι]
    (z : BinaryWord ι) (φ : BinaryWord ι → Ref → ℂ) (y : BinaryWord ι) (r : Ref) :
    fourier (frame (z, 0) φ) y r = fourier φ (y + z) r := by
  rw [fourier_frame]
  simp [frame]

/-- A compatible Z-syndrome branch has the same fine-grained encrypted ancilla amplitude
as the honest branch, times a phase depending only on the fixed syndrome-register Pauli,
the consumed key, and its raw report. The propagated data mask does not enter that phase. -/
theorem compatibleZReport_amplitude {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (a raw : Report v)
    (h : a + q.x ∘ π ∈ trapXSupport v)
    (ψ : Bool → Ref → ℂ) (r : Ref) :
    frame (q.z, q.x) (encrypt π k (frame (0, a) (encodeWithTraps v ψ))) raw r =
      sign ((q.z ⬝ᵥ (raw + q.x)) + (k.z ⬝ᵥ q.x)) *
        encrypt π k (encodeWithTraps v ψ) raw r := by
  have hStable := trapSupports_stabilize v (a + q.x ∘ π) 0 h (trapZSupport v).zero_mem ψ
  have ha (b : Report v) : encodeWithTraps v ψ (b + (a + q.x ∘ π)) r = encodeWithTraps v ψ b r := by
    have he := congrFun (congrFun hStable b) r
    simpa [frame] using he
  unfold frame encrypt
  simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
  rw [cvqcPrivate3_zIndex_after_physical_shift, ha]
  have hPhase : (k.z ⬝ᵥ (raw + q.x + k.x)) = (k.z ⬝ᵥ (raw + k.x)) + (k.z ⬝ᵥ q.x) := by
    rw [add_right_comm raw q.x k.x, dotProduct_add]
  rw [hPhase, sign_add, sign_add]
  ring

/-- A compatible X-syndrome branch obeys the same exact fine-grained statement, with
the measured phase error exchanged with the measured bit flip. -/
theorem compatibleXReport_amplitude {Ref : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (b raw : Report v)
    (h : b + q.z ∘ π ∈ trapZSupport v)
    (ψ : Bool → Ref → ℂ) (r : Ref) :
    fourier (frame (q.z, q.x) (encrypt π k (frame (b, 0) (encodeWithTraps v ψ)))) raw r =
      sign ((q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x)) *
        fourier (encrypt π k (encodeWithTraps v ψ)) raw r := by
  have hStable := trapSupports_stabilize v 0 (b + q.z ∘ π) (trapXSupport v).zero_mem h ψ
  have ha (y : Report v) :
      fourier (encodeWithTraps v ψ) (y + (b + q.z ∘ π)) r =
        fourier (encodeWithTraps v ψ) y r := by
    exact (cvqcPrivate3_fourier_phaseShift _ _ _ _).symm.trans (congrArg (fun φ => fourier φ y r) hStable)
  rw [fourier_frame]
  change sign (q.x ⬝ᵥ q.z) *
      (sign (q.x ⬝ᵥ (raw + q.z)) *
        fourier (encrypt π k (frame (b, 0) (encodeWithTraps v ψ))) (raw + q.z) r) = _
  rw [fourier_encrypt, cvqcPrivate3_fourier_phaseShift, cvqcPrivate3_xIndex_after_physical_shift, ha,
    fourier_encrypt π k (encodeWithTraps v ψ) raw r]
  have hPhase : (q.x ⬝ᵥ q.z) + (q.x ⬝ᵥ (raw + q.z)) + ((raw + q.z) ⬝ᵥ k.x) =
      (q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x) + (raw ⬝ᵥ k.x) := by
    rw [dotProduct_add, add_dotProduct]
    calc
      _ = ((q.x ⬝ᵥ q.z) + (q.x ⬝ᵥ q.z)) +
          ((q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x) + (raw ⬝ᵥ k.x)) := by abel
      _ = _ := by rw [cvqcPrivate3_add_binary_cancel, zero_add]
  rw [← mul_assoc, ← mul_assoc, ← sign_add, ← mul_assoc, ← sign_add, hPhase,
    sign_add, mul_assoc]

private noncomputable def cvqcPrivate3_ancillaZ (b : Bool) (_ : Unit) : ℂ := if b then 0 else 1
private noncomputable def cvqcPrivate3_ancillaX (b : Bool) (_ : Unit) : ℂ := QAlgorithms.hadamard b false

private theorem cvqcPrivate3_encrypt_identity {Ref : Type*} (v : ℕ) (φ : Report v → Ref → ℂ) :
    encrypt (Equiv.refl (Positions v)) (⟨0, 0⟩ : Pad (Positions v)) φ = φ := by
  funext u r
  simp [encrypt, rawZIndex]

private theorem cvqcPrivate3_bareZero_supported (v : ℕ) (w : Report v)
    (h : encodeWithTraps v cvqcPrivate3_ancillaZ w () ≠ 0) : w ∈ trapXSupport v := by
  let p : Pad (Positions v) := ⟨0, 0⟩
  have h' : encrypt (Equiv.refl (Positions v)) p (encodeWithTraps v cvqcPrivate3_ancillaZ) w () ≠ 0 := by
    rw [cvqcPrivate3_encrypt_identity]
    exact h
  have hs := zeroAncillaReport v (Equiv.refl (Positions v)) p w h'
  have hm := (decodeRawZ_zero_iff v (Equiv.refl (Positions v)) p w).mp hs
  simpa [rawZIndex, p] using hm

private theorem cvqcPrivate3_barePlus_supported (v : ℕ) (w : Report v)
    (h : fourier (encodeWithTraps v cvqcPrivate3_ancillaX) w () ≠ 0) : w ∈ trapZSupport v := by
  let p : Pad (Positions v) := ⟨0, 0⟩
  have h' : fourier (encrypt (Equiv.refl (Positions v)) p (encodeWithTraps v cvqcPrivate3_ancillaX)) w () ≠ 0 := by
    rw [cvqcPrivate3_encrypt_identity]
    exact h
  have hs := plusAncillaReport v (Equiv.refl (Positions v)) p w h'
  have hm := (decodeRawX_zero_iff v (Equiv.refl (Positions v)) p w).mp hs
  simpa [rawXIndex, p] using hm

/-- At a raw report decoded as zero, an incompatible propagated X label gives zero
physical amplitude. Otherwise the fixed measured-register phase is all that remains. -/
theorem acceptedZSyndrome_amplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (a raw : Report v)
    (h : decodeRawZ (strictDecZ (Steane.checks v)) π k raw = some false) :
    frame (q.z, q.x) (encrypt π k (frame (0, a) (encodeWithTraps v cvqcPrivate3_ancillaZ))) raw () =
      if a + q.x ∘ π ∈ trapXSupport v then
        sign ((q.z ⬝ᵥ (raw + q.x)) + (k.z ⬝ᵥ q.x)) *
          encrypt π k (encodeWithTraps v cvqcPrivate3_ancillaZ) raw () else 0 := by
  by_cases hm : a + q.x ∘ π ∈ trapXSupport v
  · rw [if_pos hm]
    exact compatibleZReport_amplitude v π k q a raw hm cvqcPrivate3_ancillaZ ()
  · rw [if_neg hm]
    have hRaw := (decodeRawZ_zero_iff v π k raw).mp h
    have hZero : encodeWithTraps v cvqcPrivate3_ancillaZ (rawZIndex π k raw + (a + q.x ∘ π)) () = 0 := by
      by_contra! hn
      exact hm (supportShift_of_two_reports _ _ _ hRaw (cvqcPrivate3_bareZero_supported v _ hn))
    unfold frame encrypt
    simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul]
    rw [cvqcPrivate3_zIndex_after_physical_shift, hZero, mul_zero, mul_zero]

/-- For an accepted X report, the analogous support test eliminates an incompatible
propagated Z label, and the surviving report phase is independent of that data label. -/
theorem acceptedXSyndrome_amplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : Pad (Positions v)) (b raw : Report v)
    (h : decodeRawX (strictDecX (Steane.checks v)) π k raw = some false) :
    fourier (frame (q.z, q.x) (encrypt π k (frame (b, 0) (encodeWithTraps v cvqcPrivate3_ancillaX)))) raw () =
      if b + q.z ∘ π ∈ trapZSupport v then
        sign ((q.x ⬝ᵥ raw) + (q.z ⬝ᵥ k.x)) *
          fourier (encrypt π k (encodeWithTraps v cvqcPrivate3_ancillaX)) raw () else 0 := by
  by_cases hm : b + q.z ∘ π ∈ trapZSupport v
  · rw [if_pos hm]
    exact compatibleXReport_amplitude v π k q b raw hm cvqcPrivate3_ancillaX ()
  · rw [if_neg hm]
    have hRaw := (decodeRawX_zero_iff v π k raw).mp h
    have hZero : fourier (encodeWithTraps v cvqcPrivate3_ancillaX) (rawXIndex π k raw + (b + q.z ∘ π)) () = 0 := by
      by_contra! hn
      exact hm (supportShift_of_two_reports _ _ _ hRaw (cvqcPrivate3_barePlus_supported v _ hn))
    rw [fourier_frame]
    change sign (q.x ⬝ᵥ q.z) *
      (sign (q.x ⬝ᵥ (raw + q.z)) *
        fourier (encrypt π k (frame (b, 0) (encodeWithTraps v cvqcPrivate3_ancillaX))) (raw + q.z) ()) = _
    rw [fourier_encrypt, cvqcPrivate3_fourier_phaseShift, cvqcPrivate3_xIndex_after_physical_shift, hZero]
    simp

/-- The Z-check and X-check registers, grouped by outer block and check row. -/
abbrev SyndromeRegisters (A : Type*) :=
  (Fin 3 → Fin 9 → A) × (Fin 3 → Fin 3 → A)

/-- Express the outcome-flipping components of the fixed measured-register Pauli in the
plaintext coordinate system used in the selected-check reconstruction. -/
def unpermuteSyndromeFlips {v : ℕ} (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) : SyndromeFlips v :=
  (fun r c => (q.1 r c).x ∘ π, fun r c => (q.2 r c).z ∘ π)

/-- The strict trap and code decoders must report zero for all 36 syndrome registers. -/
def zeroSyndromeAccepted (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) : Prop :=
  (∀ j c, decodeRawZ (strictDecZ (Steane.checks v)) π (k.1 j c) (raw.1 j c) = some false) ∧
  (∀ j c, decodeRawX (strictDecX (Steane.checks v)) π (k.2 j c) (raw.2 j c) = some false)

/-- Post-extraction product of the actual syndrome ancilla amplitudes on a fixed raw report. -/
noncomputable def extractedSyndromeAmplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 9,
    frame ((q.1 j c).z, (q.1 j c).x)
      (encrypt π (k.1 j c) (frame (0, zCheckFlip i (P.1 j) c) (encodeWithTraps v cvqcPrivate3_ancillaZ)))
        (raw.1 j c) ()) *
  (∏ j : Fin 3, ∏ c : Fin 3,
    fourier (frame ((q.2 j c).z, (q.2 j c).x)
      (encrypt π (k.2 j c) (frame (xCheckFlip i (P.2 j) c, 0) (encodeWithTraps v cvqcPrivate3_ancillaX))))
        (raw.2 j c) ())

/-- Product of honest raw amplitudes and phases from the fixed measured-register Pauli.
These phases are independent of the coherent input component. -/
noncomputable def referenceSyndromeAmplitude (v : ℕ) (π : Equiv.Perm (Positions v))
    (k q : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) : ℂ :=
  (∏ j : Fin 3, ∏ c : Fin 9,
    sign (((q.1 j c).z ⬝ᵥ (raw.1 j c + (q.1 j c).x)) + ((k.1 j c).z ⬝ᵥ (q.1 j c).x)) *
      encrypt π (k.1 j c) (encodeWithTraps v cvqcPrivate3_ancillaZ) (raw.1 j c) ()) *
  (∏ j : Fin 3, ∏ c : Fin 3,
    sign (((q.2 j c).x ⬝ᵥ raw.2 j c) + ((q.2 j c).z ⬝ᵥ (k.2 j c).x)) *
      fourier (encrypt π (k.2 j c) (encodeWithTraps v cvqcPrivate3_ancillaX)) (raw.2 j c) ())

theorem extractedSyndromeAmplitude_accepted (v : ℕ) (π : Equiv.Perm (Positions v))
    (i : Fin 14) (P : CoordinateFrame v) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw) :
    extractedSyndromeAmplitude v π i P k q raw =
      if compatibleSyndromes i P (unpermuteSyndromeFlips π q)
      then referenceSyndromeAmplitude v π k q raw else 0 := by
  have hz (j : Fin 3) (c : Fin 9) :=
    acceptedZSyndrome_amplitude v π (k.1 j c) (q.1 j c) (zCheckFlip i (P.1 j) c) (raw.1 j c) (h.1 j c)
  have hx (j c : Fin 3) :=
    acceptedXSyndrome_amplitude v π (k.2 j c) (q.2 j c) (xCheckFlip i (P.2 j) c) (raw.2 j c) (h.2 j c)
  by_cases hp : compatibleSyndromes i P (unpermuteSyndromeFlips π q)
  · have hZ (j : Fin 3) (c : Fin 9) : zCheckFlip i (P.1 j) c + (q.1 j c).x ∘ π ∈ trapXSupport v :=
      hp.1 j c
    have hX (j c : Fin 3) : xCheckFlip i (P.2 j) c + (q.2 j c).z ∘ π ∈ trapZSupport v :=
      hp.2 j c
    simp only [extractedSyndromeAmplitude, hz, hx, hZ, hX, hp, if_true, referenceSyndromeAmplitude]
  · rw [if_neg hp]
    unfold compatibleSyndromes unpermuteSyndromeFlips at hp
    dsimp only at hp
    rw [not_and_or] at hp
    push Not at hp
    rcases hp with ⟨j, c, hn⟩ | ⟨j, c, hn⟩
    · unfold extractedSyndromeAmplitude
      exact mul_eq_zero.mpr (Or.inl (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ c) ((hz j c).trans (if_neg hn)))))
    · unfold extractedSyndromeAmplitude
      exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_univ j)
        (Finset.prod_eq_zero (Finset.mem_univ c) ((hx j c).trans (if_neg hn)))))

/-- Collapse a coherent one-bad input on every complete raw syndrome record that is accepted.
The ratio to the phased honest syndrome branch is independent of the syndrome and data pad
keys and of the fine-grained raw report. All dependence on the fixed twirled measurement
Pauli is carried by the common phase factors and the reconstructed data Pauli. -/
theorem acceptedSyndromeReports_coherent {Ref A : Type*} [Fintype A] (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (terms : A → CoordinateFrame v) (c : A → ℂ) (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (out : CoordinateTriple v) (r : Ref) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let s := ∑ j, if compatibleSyndromes i (terms j) Q then c j * reconstructionPhase (terms j) R else 0
    (∑ j, c j * extractedSyndromeAmplitude v π i (terms j) k q raw *
      coordinatePauli (terms j) (encodeTrapCoordinate v ψ) out r) =
      s * (referenceSyndromeAmplitude v π k q raw *
        coordinatePauli R (encodeTrapCoordinate v ψ) out r) := by
  dsimp only
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [extractedSyndromeAmplitude_accepted _ _ _ _ _ _ _ h]
  by_cases hj : compatibleSyndromes i (terms j) (unpermuteSyndromeFlips π q)
  · simp only [if_pos hj, survivingCoordinateTriple _ _ _ _ hj]
    ring
  · simp [hj]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalHonestSyndrome


set_option autoImplicit false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary QAlgorithms
open scoped Matrix Classical

def zeroSyndromePads (v : ℕ) : SyndromeRegisters (Pad (Positions v)) :=
  (fun _ _ => ⟨0,0⟩,fun _ _ => ⟨0,0⟩)

noncomputable def strictZZeroScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) : ℂ :=
  if decodeRawZ (strictDecZ (Steane.checks v)) π k raw = some false then zBranchScale v k raw else 0

noncomputable def strictXZeroScale (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) : ℂ :=
  if decodeRawX (strictDecX (Steane.checks v)) π k raw = some false then xBranchScale v k raw else 0

private theorem cvqcPrivate4_zeroState_readZ (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) :
    encrypt π k (encodeWithTraps v (fun b (_ : Unit) => if b then 0 else 1)) raw () =
      strictZZeroScale v π k raw := by
  rw [decodeRawZ_branch]
  cases h : decodeRawZ (strictDecZ (Steane.checks v)) π k raw with
  | none => simp [strictZZeroScale,h]
  | some b => cases b <;> simp [strictZZeroScale,zBranchScale,h]

/-- The encoded plus seed has exactly the strict logical-zero
amplitude in the X readout basis. -/
theorem plusState_readX (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) (raw : Report v) :
    fourier (encrypt π k (encodeWithTraps v (fun b (_ : Unit) => hadamard b false))) raw () =
      strictXZeroScale v π k raw := by
  have hH (b : Bool) : (∑ j, hadamard b j * hadamard j false) = if b = false then 1 else 0 := by
    change (hadamard * hadamard) b false = _
    rw [hadamard_mul_self, Matrix.one_apply]
  rw [decodeRawX_branch]
  cases h : decodeRawX (strictDecX (Steane.checks v)) π k raw with
  | none => simp [strictXZeroScale,h]
  | some b =>
    change xBranchScale v k raw * (∑ j, hadamard b j * hadamard j false) =
      strictXZeroScale v π k raw
    rw [hH]
    cases b <;> simp [strictXZeroScale,h]

/-- The honest post-extraction state has independent zero-syndrome readout
coefficients at the actual 27 Z and 9 X report sites. -/
theorem honestSyndrome_rawFactor (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v)) :
    referenceSyndromeAmplitude v π k (zeroSyndromePads v) raw =
      (∏ j : Fin 3, ∏ c : Fin 9, strictZZeroScale v π (k.1 j c) (raw.1 j c)) *
      (∏ j : Fin 3, ∏ c : Fin 3, strictXZeroScale v π (k.2 j c) (raw.2 j c)) := by
  unfold referenceSyndromeAmplitude
  simp only [zeroSyndromePads, add_zero, zero_dotProduct, dotProduct_zero,
    PauliBinary.sign, if_true, one_mul]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
    exact cvqcPrivate4_zeroState_readZ v π (k.1 j c) (raw.1 j c)
  · refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun c _ => ?_
    exact plusState_readX v π (k.2 j c) (raw.2 j c)

/-- Honest strict syndrome verification rejects only zero-amplitude branches. -/
theorem honestSyndrome_reject_zero (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) (raw : SyndromeRegisters (Report v))
    (h : ¬zeroSyndromeAccepted v π k raw) :
    referenceSyndromeAmplitude v π k (zeroSyndromePads v) raw = 0 := by
  rw [honestSyndrome_rawFactor]
  unfold zeroSyndromeAccepted at h
  rw [not_and_or] at h
  rcases h with hz | hx
  · obtain ⟨j,hj⟩ := not_forall.mp hz
    obtain ⟨c,hc⟩ := not_forall.mp hj
    have hc' : strictZZeroScale v π (k.1 j c) (raw.1 j c) = 0 := if_neg hc
    have hj' : (∏ c : Fin 9, strictZZeroScale v π (k.1 j c) (raw.1 j c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) hc'
    have hAll : (∏ i : Fin 3, ∏ c : Fin 9, strictZZeroScale v π (k.1 i c) (raw.1 i c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj'
    rw [hAll, zero_mul]
  · obtain ⟨j,hj⟩ := not_forall.mp hx
    obtain ⟨c,hc⟩ := not_forall.mp hj
    have hc' : strictXZeroScale v π (k.2 j c) (raw.2 j c) = 0 := if_neg hc
    have hj' : (∏ c : Fin 3, strictXZeroScale v π (k.2 j c) (raw.2 j c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c) hc'
    have hAll : (∏ i : Fin 3, ∏ c : Fin 3, strictXZeroScale v π (k.2 i c) (raw.2 i c)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj'
    rw [hAll, mul_zero]

private theorem cvqcPrivate4_strictZZeroScale_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) :
    (∑ raw, ‖strictZZeroScale v π k raw‖ ^ 2) = 1 := by
  have h := zBranchScale_weight v π k false
  rw [reportWeight_eq_sum_ite] at h
  exact (Finset.sum_congr rfl (fun r _ => by
    unfold strictZZeroScale
    split <;> simp)).trans h

private theorem cvqcPrivate4_strictXZeroScale_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) :
    (∑ raw, ‖strictXZeroScale v π k raw‖ ^ 2) = 1 := by
  have h := xBranchScale_weight v π k false
  rw [reportWeight_eq_sum_ite] at h
  exact (Finset.sum_congr rfl (fun r _ => by
    unfold strictXZeroScale
    split <;> simp)).trans h

/-- All the original physical syndrome reports have total honest weight
one, for every fixed exact incoming ancilla key table. -/
theorem honestSyndrome_weight (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : SyndromeRegisters (Pad (Positions v))) :
    (∑ raw, ‖referenceSyndromeAmplitude v π k (zeroSyndromePads v) raw‖ ^ 2) = 1 := by
  simp only [honestSyndrome_rawFactor, norm_mul, norm_prod, mul_pow, ← Finset.prod_pow]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hz :
      (∑ raw : Fin 3 → Fin 9 → Report v,
        ∏ j : Fin 3, ∏ c : Fin 9, ‖strictZZeroScale v π (k.1 j c) (raw j c)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 9 → Report v) =>
      ∏ c : Fin 9, ‖strictZZeroScale v π (k.1 j c) (w c)‖ ^ 2)]
    have hZRow (j : Fin 3) : (∑ w : Fin 9 → Report v,
        ∏ c : Fin 9, ‖strictZZeroScale v π (k.1 j c) (w c)‖ ^ 2) = 1 := by
      rw [← Fintype.prod_sum (fun (c : Fin 9) w => ‖strictZZeroScale v π (k.1 j c) w‖ ^ 2)]
      simp only [cvqcPrivate4_strictZZeroScale_weight, Finset.prod_const_one]
    simp only [hZRow, Finset.prod_const_one]
  have hx :
      (∑ raw : Fin 3 → Fin 3 → Report v,
        ∏ j : Fin 3, ∏ c : Fin 3, ‖strictXZeroScale v π (k.2 j c) (raw j c)‖ ^ 2) = 1 := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Fin 3 → Report v) =>
      ∏ c : Fin 3, ‖strictXZeroScale v π (k.2 j c) (w c)‖ ^ 2)]
    have hXRow (j : Fin 3) : (∑ w : Fin 3 → Report v,
        ∏ c : Fin 3, ‖strictXZeroScale v π (k.2 j c) (w c)‖ ^ 2) = 1 := by
      rw [← Fintype.prod_sum (fun (c : Fin 3) w => ‖strictXZeroScale v π (k.2 j c) w‖ ^ 2)]
      simp only [cvqcPrivate4_strictXZeroScale_weight, Finset.prod_const_one]
    simp only [hXRow, Finset.prod_const_one]
  rw [hx, hz, one_mul]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDeferredReadPlan


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

universe u

/-- A fixed raw trajectory of an adaptive ciphertext circuit. A round appends
its newly consumed packet to the quantum coordinates that remain live. The
continuation, which may be chosen separately for every original raw view,
can act on all surviving registers and the prover's private workspace. -/
inductive DeferredReadPlan (Final : Type u) : Type u → Type (u + 1)
  | done {A : Type u} (terminal : Matrix Final A ℂ) : DeferredReadPlan Final A
  | read {W A C : Type u} [Fintype W] [Fintype A]
      (step : Matrix (W × A) C ℂ) (effect : W → ℂ) (rest : DeferredReadPlan Final A) :
      DeferredReadPlan Final C

namespace DeferredReadPlan

variable {Final C : Type u}

/-- All measured packet bases, in their actual public ordering. -/
def Measured : {C : Type u} → DeferredReadPlan Final C → Type u
  | _, .done _ => PUnit
  | _, @read _ W _ _ _ _ _ _ rest => W × rest.Measured

noncomputable instance measuredFintype : {C : Type u} → (P : DeferredReadPlan Final C) → Fintype P.Measured
  | _, .done _ => inferInstanceAs (Fintype PUnit)
  | _, @read _ W _ _ _ _ _ _ rest =>
    letI : Fintype rest.Measured := measuredFintype rest
    inferInstanceAs (Fintype (W × rest.Measured))

/-- Execute the quantum operations in chronological order, keeping earlier
measured registers outside the support of every later operation. -/
noncomputable def deferred : {C : Type u} → (P : DeferredReadPlan Final C) → Matrix (P.Measured × Final) C ℂ
  | _, .done K => Matrix.of fun x a => K x.2 a
  | _, @read _ _ A _ _ _ M _ P => Matrix.of fun x c => ∑ a : A, P.deferred (x.1.2,x.2) a * M (x.1.1,a) c

/-- The product effect for one actual raw trajectory. -/
noncomputable def readEffect : {C : Type u} → (P : DeferredReadPlan Final C) → P.Measured → ℂ
  | _, .done _ => fun _ => 1
  | _, @read _ W _ _ _ _ _ e P => fun (x : W × P.Measured) => e x.1 * P.readEffect x.2

/-- Execute each actual read before the selected continuation. -/
noncomputable def chronological : {C : Type u} → DeferredReadPlan Final C → Matrix Final C ℂ
  | _, .done K => K
  | _, @read _ W A _ _ _ M e P => Matrix.of fun x c =>
    ∑ a : A, P.chronological x a * (∑ w : W, e w * M (w,a) c)

/-- Product-effect contraction at the end is the complete actual fixed-view
quantum operation in which each read happens before the next operation. The
matrix identity holds even on coherent inputs entangled across all surviving
coordinates. -/
theorem apply_readEffect_deferred (P : DeferredReadPlan Final C) (x : Final) (c : C) :
    (∑ w : P.Measured, P.readEffect w * P.deferred (w,x) c) = P.chronological x c := by
  induction P with
  | done K =>
    change (∑ _ : PUnit.{u+1}, 1 * K x c) = K x c
    simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_punit, one_nsmul]
  | @read W A C _ _ M e P ih =>
    change (∑ w : W × P.Measured, (e w.1 * P.readEffect w.2) *
      (∑ a, P.deferred (w.2,x) a * M (w.1,a) c)) =
        ∑ a, P.chronological x a * (∑ w, e w * M (w,a) c)
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ w : W, ∑ a : A, (e w * M (w,a) c) * (∑ z : P.Measured, P.readEffect z * P.deferred (z,x) a) := by
        apply Finset.sum_congr rfl
        intro w _
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by
        simp only [ih, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro w _
        ring

/-- Contract a packet against its fixed raw Kraus row and retain the whole
surviving register. -/
noncomputable def readSlice {W A : Type u} [DecidableEq A] (e : W → ℂ) : Matrix A (W × A) ℂ :=
  Matrix.of fun a wa => if a = wa.2 then e wa.1 else 0

theorem chronological_read {W A : Type u} [Fintype W] [Fintype A] [DecidableEq A]
    (M : Matrix (W × A) C ℂ) (e : W → ℂ) (rest : DeferredReadPlan Final A) :
    (DeferredReadPlan.read M e rest).chronological = rest.chronological * (readSlice (A := A) e * M) := by
  ext x c
  change (∑ a, rest.chronological x a * (∑ w, e w * M (w,a) c)) = _
  simp only [Matrix.mul_apply, readSlice, Matrix.of_apply, Fintype.sum_prod_type, ite_mul, zero_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The complete branch Kraus operator agrees with deferred product reads.
Conjugating any density by it therefore preserves every cross term. -/
theorem readSlice_mul_deferred [Fintype Final] [DecidableEq Final] (P : DeferredReadPlan Final C) :
    readSlice (A := Final) P.readEffect * P.deferred = P.chronological := by
  ext x c
  simp only [Matrix.mul_apply, readSlice, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact apply_readEffect_deferred P x c

end DeferredReadPlan
open Distillation

private abbrev cvqcPrivate5_PhysicalWord (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate5_PhysicalPad (m : ℕ) := cvqcPrivate5_PhysicalWord m × cvqcPrivate5_PhysicalWord m

/-- Execute the literal encrypted cut and keep the measured word and prover
report as separate recorded coordinates. All other quantum registers stay live. -/
noncomputable def deferredPhysicalRead {m : ℕ} {A B C R : Type u} [Fintype A]
    (pre : Matrix (cvqcPrivate5_PhysicalWord m × A) C ℂ)
    (M : Matrix (cvqcPrivate5_PhysicalWord m × (R × B)) (cvqcPrivate5_PhysicalWord m × A) ℂ)
    (p : cvqcPrivate5_PhysicalPad m) : Matrix ((cvqcPrivate5_PhysicalWord m × R) × B) C ℂ :=
  Matrix.of fun w c => ∑ x : cvqcPrivate5_PhysicalWord m × A,
    M (w.1.1,(w.1.2,w.2)) (x.1 + p.1,x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * pre x c

/-- The basis effect of one original raw/decoded pair. The measured word is
fixed by the actual secret pad and its selected unpadded label. -/
noncomputable def physicalReadEffect {m : ℕ} {R : Type u}
    (p : cvqcPrivate5_PhysicalPad m) (y : cvqcPrivate5_PhysicalWord m) (raw : R) : cvqcPrivate5_PhysicalWord m × R → ℂ :=
  fun z => if z = (y + p.1,raw) then 1 else 0

/-- The physical cut in the deferred schedule has exactly the repository's
native raw branch row, for arbitrary ciphertext matrices and workspace. -/
theorem readSlice_deferredPhysicalRead {m : ℕ} {A B C R : Type u}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype R]
    (pre : Matrix (cvqcPrivate5_PhysicalWord m × A) C ℂ)
    (M : Matrix (cvqcPrivate5_PhysicalWord m × (R × B)) (cvqcPrivate5_PhysicalWord m × A) ℂ)
    (p : cvqcPrivate5_PhysicalPad m) (y : cvqcPrivate5_PhysicalWord m) (raw : R) :
    DeferredReadPlan.readSlice (A := B) (physicalReadEffect p y raw) * deferredPhysicalRead pre M p =
      (retainedPaddedBranch M y p * pre).submatrix (fun b => (raw,b)) id := by
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [DeferredReadPlan.readSlice, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, physicalReadEffect, one_mul]
  change (∑ z : cvqcPrivate5_PhysicalWord m × R,
    if z = (y + p.1,raw) then
      ∑ x : cvqcPrivate5_PhysicalWord m × A,
        M (z.1,(z.2,b)) (x.1 + p.1,x.2) * PauliBinary.sign (p.2 ⬝ᵥ x.1) * pre x c
    else 0) = _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- A fixed accepted physical read followed by an arbitrary adaptive
continuation has the same chronological branch as its deferred read plan. -/
theorem chronological_deferredPhysicalRead {m : ℕ} {A B C R Final : Type u}
    [Fintype A] [Fintype B] [DecidableEq B] [Fintype R]
    (pre : Matrix (cvqcPrivate5_PhysicalWord m × A) C ℂ)
    (M : Matrix (cvqcPrivate5_PhysicalWord m × (R × B)) (cvqcPrivate5_PhysicalWord m × A) ℂ)
    (p : cvqcPrivate5_PhysicalPad m) (y : cvqcPrivate5_PhysicalWord m) (raw : R) (rest : DeferredReadPlan Final B) :
    (DeferredReadPlan.read (deferredPhysicalRead pre M p) (physicalReadEffect p y raw) rest).chronological =
      rest.chronological * (retainedPaddedBranch M y p * pre).submatrix (fun b => (raw,b)) id := by
  rw [DeferredReadPlan.chronological_read, readSlice_deferredPhysicalRead]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDeferredPhysicalPath


set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open scoped Matrix Classical

universe u w

private abbrev cvqcPrivate6_ReadWord (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate6_ReadMasks (m : ℕ) := cvqcPrivate6_ReadWord m × cvqcPrivate6_ReadWord m

/-- The last register index of a consecutive chronological interval. -/
def physicalReadPathEnd (start : ℕ) : ℕ → ℕ
  | 0 => start
  | h + 1 => physicalReadPathEnd (start + 1) h

theorem physicalReadPathEnd_eq_add (start h : ℕ) : physicalReadPathEnd start h = start + h := by
  induction h generalizing start with
  | zero => rfl
  | succ h ih => simp only [physicalReadPathEnd, ih, Nat.add_assoc, Nat.add_comm 1 h]

/-- The actual matrix row selected by the original raw report and the fixed
accepted hidden measurement label at this cut. -/
noncomputable def selectedPhysicalReadKraus {m : ℕ} {A B C : Type u} {R : Type w} [Fintype A]
    (round : UseFreshRound C A B R m) (p : cvqcPrivate6_ReadMasks m) (y : cvqcPrivate6_ReadWord m) : Matrix B C ℂ :=
  (Distillation.retainedPaddedBranch round.attack y p * round.prepare).submatrix
    (fun b => (round.raw,b)) id

/-- Keeping the measured word makes the accepted hidden index unique. The
literal density instrument of such a cut is the deferred path Kraus row when
strict decoding succeeds, with exact zero on rejection. -/
theorem acceptingPhysicalRoundAt_selectedKraus {m : ℕ} {A B C : Type u}
    [Fintype A] [Fintype C]
    (a : UseFreshRound C A B (cvqcPrivate6_ReadWord m) m)
    (M : Matrix (cvqcPrivate6_ReadWord m × B) (cvqcPrivate6_ReadWord m × A) ℂ) (hM : a.attack = keepMeasuredWord M)
    (p : cvqcPrivate6_ReadMasks m) (ρ : Matrix C C ℂ) :
    Distillation.acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw p ρ =
      if a.raw + p.1 ∈ a.accept a.raw then
        let K : Matrix B C ℂ := selectedPhysicalReadKraus a p (a.raw + p.1)
        K * ρ * Kᴴ
      else 0 := by
  rw [hM, acceptingPhysicalRoundAt_keepMeasuredWord]
  by_cases hAcc : a.raw + p.1 ∈ a.accept a.raw
  · rw [if_pos hAcc, if_pos hAcc]
    let y := a.raw + p.1
    have hWord : y + p.1 = a.raw := by
      have hp : p.1 + p.1 = 0 := funext fun i => (by decide : ∀ b : ZMod 2, b + b = 0) (p.1 i)
      change a.raw + p.1 + p.1 = _
      rw [add_assoc, hp, add_zero]
    have hK : selectedPhysicalReadKraus a p y = Distillation.retainedPaddedBranch M y p * a.prepare := by
      unfold selectedPhysicalReadKraus
      rw [hM]
      ext b c
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro z _
      rw [retainedPaddedBranch_keepMeasuredWord, if_pos hWord]
      rfl
    change _ = selectedPhysicalReadKraus a p y * ρ * (selectedPhysicalReadKraus a p y)ᴴ
    rw [hK]
  · rw [if_neg hAcc, if_neg hAcc]

/-- Compile a fixed raw-view physical decoder path to a circuit retaining all
consumed measurement outputs. The live and private register dimensions may
change on every read. -/
noncomputable def deferredPhysicalReadPath {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, cvqcPrivate6_ReadMasks (m i)) (y : ∀ i, cvqcPrivate6_ReadWord (m i)) (start : ℕ) (h : ℕ) :
    DeferredReadPlan (V (physicalReadPathEnd start h)) (V start) :=
  match h with
  | 0 => .done (1 : Matrix (V start) (V start) ℂ)
  | remaining + 1 =>
    let a := round start
    .read (deferredPhysicalRead a.prepare a.attack (p start)) (physicalReadEffect (p start) (y start) a.raw)
      (deferredPhysicalReadPath m round p y (start + 1) remaining)
termination_by h

/-- Compose the actual raw branch matrices in their physical chronological
order, with all classical choices already fixed by the retained view. -/
noncomputable def physicalReadPathKraus {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, cvqcPrivate6_ReadMasks (m i)) (y : ∀ i, cvqcPrivate6_ReadWord (m i)) (start : ℕ) (h : ℕ) :
    Matrix (V (physicalReadPathEnd start h)) (V start) ℂ :=
  match h with
  | 0 => (1 : Matrix (V start) (V start) ℂ)
  | remaining + 1 => physicalReadPathKraus m round p y (start + 1) remaining *
      selectedPhysicalReadKraus (round start) (p start) (y start)
termination_by h

private theorem cvqcPrivate6_deferredPhysicalReadPath_chronological {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, cvqcPrivate6_ReadMasks (m i)) (y : ∀ i, cvqcPrivate6_ReadWord (m i)) (start h : ℕ) :
    (deferredPhysicalReadPath m round p y start h).chronological = physicalReadPathKraus m round p y start h := by
  induction h generalizing start with
  | zero =>
    rw [deferredPhysicalReadPath, physicalReadPathKraus]
    rfl
  | succ h ih =>
    rw [deferredPhysicalReadPath, physicalReadPathKraus]
    let a := round start
    let P := deferredPhysicalReadPath m round p y (start + 1) h
    let K := selectedPhysicalReadKraus a (p start) (y start)
    change (DeferredReadPlan.read (deferredPhysicalRead a.prepare a.attack (p start))
      (physicalReadEffect (p start) (y start) a.raw) P).chronological =
          physicalReadPathKraus m round p y (start + 1) h * K
    calc
      _ = P.chronological * K := chronological_deferredPhysicalRead (m := m start)
        a.prepare a.attack (p start) (y start) a.raw P
      _ = _ := congrArg (· * K) (ih (start + 1))

/-- Selecting the original report path on the deferred physical circuit gives
exactly the chronological product of the corresponding branch Kraus maps.
For Section 10 one can use this at all 826 reads of the fixed public view. -/
theorem deferredPhysicalReadPath_eq_kraus {V A R : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)] [∀ i, Fintype (R i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (R i) (m i))
    (p : ∀ i, cvqcPrivate6_ReadMasks (m i)) (y : ∀ i, cvqcPrivate6_ReadWord (m i)) (start h : ℕ) :
    let P := deferredPhysicalReadPath m round p y start h
    DeferredReadPlan.readSlice (A := V (physicalReadPathEnd start h)) P.readEffect * P.deferred =
      physicalReadPathKraus m round p y start h := by
  exact (DeferredReadPlan.readSlice_mul_deferred _).trans
    (cvqcPrivate6_deferredPhysicalReadPath_chronological m round p y start h)

/-- Run the actual accepted density update at every stage of one raw view. -/
noncomputable def physicalReadPathDensity {V A : ℕ → Type u}
    [∀ i, Fintype (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (cvqcPrivate6_ReadWord (m i)) (m i))
    (p : ∀ i, cvqcPrivate6_ReadMasks (m i)) (start h : ℕ) (ρ : Matrix (V start) (V start) ℂ) :
    Matrix (V (physicalReadPathEnd start h)) (V (physicalReadPathEnd start h)) ℂ :=
  match h with
  | 0 => ρ
  | remaining + 1 =>
    let a := round start
    physicalReadPathDensity m round p (start + 1) remaining
      (Distillation.acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (p start) ρ)
termination_by h

/-- A successful fixed-pad raw view of an arbitrary compatible ciphertext
operator is exactly the conjugation by the chronological native Kraus product.
Every term is selected by the unique hidden word decoded from the original raw
report and its own pad. -/
theorem physicalReadPathDensity_eq_kraus {V A : ℕ → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Fintype (A i)]
    (m : ℕ → ℕ) (round : ∀ i, UseFreshRound (V i) (A i) (V (i + 1)) (cvqcPrivate6_ReadWord (m i)) (m i))
    (p : ∀ i, cvqcPrivate6_ReadMasks (m i))
    (M : ∀ i, Matrix (cvqcPrivate6_ReadWord (m i) × V (i + 1)) (cvqcPrivate6_ReadWord (m i) × A i) ℂ)
    (hAttack : ∀ i, (round i).attack = keepMeasuredWord (M i))
    (start h : ℕ) (ρ : Matrix (V start) (V start) ℂ)
    (hAccept : ∀ i, start ≤ i → i < start + h → (round i).raw + (p i).1 ∈ (round i).accept (round i).raw) :
    let K := physicalReadPathKraus m round p (fun i => (round i).raw + (p i).1) start h
    physicalReadPathDensity m round p start h ρ = K * ρ * Kᴴ := by
  dsimp only
  induction h generalizing start with
  | zero =>
    rw [physicalReadPathDensity, physicalReadPathKraus]
    change ρ = (1 : Matrix (V start) (V start) ℂ) * ρ * (1 : Matrix (V start) (V start) ℂ)ᴴ
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  | succ h ih =>
    rw [physicalReadPathDensity, physicalReadPathKraus]
    let a := round start
    let K := selectedPhysicalReadKraus a (p start) (a.raw + (p start).1)
    let L := physicalReadPathKraus m round p (fun i => (round i).raw + (p i).1) (start + 1) h
    have hNow : a.raw + (p start).1 ∈ a.accept a.raw := hAccept start (Nat.le_refl _) (by omega)
    have hTail : ∀ i, start + 1 ≤ i → i < start + 1 + h →
        (round i).raw + (p i).1 ∈ (round i).accept (round i).raw := by
      intro i hi hj
      exact hAccept i (by omega) (by omega)
    change physicalReadPathDensity m round p (start + 1) h
      (Distillation.acceptingPhysicalRoundAt a.prepare a.attack a.accept a.raw (p start) ρ) =
        (L * K) * ρ * (L * K)ᴴ
    rw [acceptingPhysicalRoundAt_selectedKraus a (M start) (hAttack start), if_pos hNow]
    rw [ih (start + 1) _ hTail]
    simp only [K, L, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZPhysicalGateInstruments


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode GardenHose PauliBinary
open scoped Classical Matrix

/-- Conjugate a density operator by a fixed, possibly rectangular, Kraus matrix. -/
def physicalConjugation {A B : Type*} [Fintype A] (K : Matrix B A ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := K * ρ * Kᴴ
  map_add' x y := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' a ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

theorem physicalConjugation_dyad {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (ψ χ : A → ℂ) :
    physicalConjugation K (Matrix.vecMulVec ψ (star χ)) =
      Matrix.vecMulVec (K *ᵥ ψ) (star (K *ᵥ χ)) := by
  change K * Matrix.vecMulVec ψ (star χ) * Kᴴ = _
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

/-- Equality on all cross dyads suffices for equality of the finite-dimensional
linear quantum instruments, including their action on arbitrary mixed inputs. -/
theorem instrument_eq_of_dyads {A B : Type*} [Finite A] [DecidableEq A]
    (F G : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)
    (h : ∀ ψ χ : A → ℂ, F (Matrix.vecMulVec ψ (star χ)) = G (Matrix.vecMulVec ψ (star χ))) : F = G := by
  apply LinearMap.ext
  intro ρ
  induction ρ using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hx hy => simp only [map_add, hx, hy]
  | h_std_basis i j x =>
      have he : Matrix.single i j x = x • Matrix.single i j (1 : ℂ) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [he, Matrix.single_eq_single_vecMulVec_single, map_smul, map_smul]
      let u : A → ℂ := Pi.single i 1
      let v : A → ℂ := Pi.single j 1
      have hs : star v = v := by
        funext z
        simp only [Pi.star_apply, Pi.single_apply, v]
        split <;> simp
      change x • F (Matrix.vecMulVec u v) = x • G (Matrix.vecMulVec u v)
      rw [← hs, h]

/-- Exact encrypted trap-code encoder, viewed as an isometric ket matrix on the
single logical qubit before applying any ciphertext-only operation. -/
noncomputable def physicalLogicalPacketMatrix (v : ℕ) (π : Equiv.Perm (Positions v))
    (k : Pad (Positions v)) : Matrix (Report v) Bool ℂ :=
  Matrix.of fun a b =>
    PauliBinary.sign (k.z ⬝ᵥ (a + k.x)) *
      if zeroTraps (rawZIndex π k a) then
        plusTrapScale (Fin (7 ^ v)) * (CSS.logicalState v b).ofLp
          (bitsOfZMod (dataPart (rawZIndex π k a)))
      else 0

theorem physicalLogicalPacketMatrix_apply {R : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v))
    (ψ : Bool → R → ℂ) (a : Report v) (r : R) :
    (physicalLogicalPacketMatrix v π k *ᵥ (ψ · r)) a =
      encrypt π k (encodeWithTraps v ψ) a r := by
  simp only [physicalLogicalPacketMatrix, Matrix.mulVec, Matrix.of_apply, dotProduct, encrypt, encodeWithTraps]
  by_cases h : zeroTraps (rawZIndex π k a)
  · simp only [h, if_true, Finset.mul_sum, mul_assoc]
  · simp [h]

/-- A physical encoding preserves the Born weight of arbitrary logical amplitudes. -/
theorem physicalLogicalPacketMatrix_weight {R : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (k : Pad (Positions v)) (ψ : Bool → R → ℂ) (r : R) :
    (∑ a, ‖(physicalLogicalPacketMatrix v π k *ᵥ (ψ · r)) a‖ ^ 2) = ∑ b, ‖ψ b r‖ ^ 2 := by
  simp only [physicalLogicalPacketMatrix_apply]
  rw [encrypt_preserves_weight, encodeWithTraps_preserves_weight]

/-- A compiled H branch with its physical report selected and its strict Bell
acceptance enforced. The two original measured pads remain explicit inputs. -/
noncomputable def physicalHadamardKraus (v : ℕ) (π : Equiv.Perm (Positions v))
    (k p q e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    : Matrix (Report v) Bool ℂ :=
  if decodeBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => raw) = some (fun _ => b) then
    (physicalHadamardMatrix v π k p q e f).submatrix (fun w => ((fun _ => raw),w)) id
  else 0

private theorem cvqcPrivate7_physicalHadamardKraus_apply {R : Type*} (v : ℕ) (π : Equiv.Perm (Positions v))
    (k p q e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (ψ : Bool → R → ℂ) (w : Report v) (r : R) :
    (physicalHadamardKraus v π k p q e f raw b *ᵥ (ψ · r)) w =
      if decodeBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => raw) = some (fun _ => b) then
        attackedBellPairs v 1 π (fun _ => p) (fun _ => q) (fun _ => e) (fun _ => f)
          (fun a => hadamardMagicInput v π k ψ (a 0)) (fun _ => raw) (w,r)
      else 0 := by
  unfold physicalHadamardKraus
  split
  · exact physicalHadamardMatrix_apply v π k p q e f ψ (fun _ => raw) w r
  · simp only [Matrix.zero_mulVec, Pi.zero_apply]

/-- The actual encrypted H Kraus matrices give the correct retained linear instrument
on every input density, with its raw report kept and its endpoint key updated. -/
theorem physicalHadamardInstrument_eq (v : ℕ) (π : Equiv.Perm (Positions v))
    (k e f : Pad (Positions v)) (raw : BellRecord v) (b : BellLabel)
    (he : (MeasurementBasis.x.flipSupport e).card < 3 ^ v)
    (hf : (MeasurementBasis.z.flipSupport f).card < 3 ^ v) :
    ((Fintype.card (BellPads v 1) : ℂ)⁻¹ • ∑ C : BellPads v 1,
      let K := bellPads v 1 C 0
      physicalConjugation (physicalHadamardKraus v π k K.1 K.2 e f raw b)) =
      if MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f then
        ((Fintype.card (BellRecord v) : ℂ)⁻¹ * (4 : ℂ)⁻¹) •
          physicalConjugation (physicalLogicalPacketMatrix v π (absorbLogicalFrame π k b.1 b.2) *
            (hadamard : Matrix Bool Bool ℂ))
      else 0 := by
  apply instrument_eq_of_dyads
  intro ψ χ
  let η (x r : Bool) := if r then χ x else ψ x
  have hη₀ : (η · false) = ψ := rfl
  have hη₁ : (η · true) = χ := rfl
  ext u w
  have h := encryptedHadamardRawDensity_eq v π k η e f raw b (u,false) (w,true) he hf
  unfold encryptedHadamardRawDensity at h
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply,
    physicalConjugation_dyad, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  let p (C : BellPads v 1) := (bellPads v 1 C 0).1
  let q (C : BellPads v 1) := (bellPads v 1 C 0).2
  have hk (K : BellPads v 1) :
      ((physicalHadamardKraus v π k (p K) (q K) e f raw b *ᵥ ψ) u) *
        star ((physicalHadamardKraus v π k (p K) (q K) e f raw b *ᵥ χ) w) =
        (let H := attackedBellPairs v 1 π (fun _ => p K) (fun _ => q K) (fun _ => e)
          (fun _ => f) (fun a => hadamardMagicInput v π k η (a 0)) (fun _ => raw)
         if decodeBellPairs v 1 π (fun _ => p K) (fun _ => q K) (fun _ => raw) = some (fun _ => b)
         then H (u,false) * star (H (w,true)) else 0) := by
    rw [← hη₀, ← hη₁, cvqcPrivate7_physicalHadamardKraus_apply, cvqcPrivate7_physicalHadamardKraus_apply]
    split <;> simp_all
  have hSum : (∑ C : BellPads v 1,
      ((physicalHadamardKraus v π k (p C) (q C) e f raw b *ᵥ ψ) u) *
        star ((physicalHadamardKraus v π k (p C) (q C) e f raw b *ᵥ χ) w)) =
      ∑ C : BellPads v 1,
        let pp := fun i : Fin 1 => (bellPads v 1 C i).1
        let qq := fun i : Fin 1 => (bellPads v 1 C i).2
        let H := attackedBellPairs v 1 π pp qq (fun _ => e)
          (fun _ => f) (fun a => hadamardMagicInput v π k η (a 0)) (fun _ => raw)
        if decodeBellPairs v 1 π pp qq (fun _ => raw) = some (fun _ => b)
        then H (u,false) * star (H (w,true)) else 0 := by
    apply Finset.sum_congr rfl
    intro C _
    have hp : (fun i : Fin 1 => (bellPads v 1 C i).1) = fun _ => p C := by
      funext i
      rw [Subsingleton.elim i 0]
    have hq : (fun i : Fin 1 => (bellPads v 1 C i).2) = fun _ => q C := by
      funext i
      rw [Subsingleton.elim i 0]
    dsimp only
    rw [hp, hq]
    exact hk C
  rw [hSum]
  by_cases hp : MeasurementBasis.x.undetectedFlip v π e ∧ MeasurementBasis.z.undetectedFlip v π f
  · rw [if_pos hp] at h ⊢
    simp only [LinearMap.smul_apply, Matrix.smul_apply, physicalConjugation_dyad,
      Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hφ (r : Bool) (x : Report v) :
      (physicalLogicalPacketMatrix v π (absorbLogicalFrame π k b.1 b.2) *ᵥ
        ((hadamard : Matrix Bool Bool ℂ) *ᵥ (η · r))) x =
        encrypt π (absorbLogicalFrame π k b.1 b.2)
          (encodeWithTraps v (fun z t => ∑ d, hadamard z d * η d t)) x r := by
      exact physicalLogicalPacketMatrix_apply v π _ (fun z t => ∑ d, hadamard z d * η d t) x r
    have h₀ := hφ false u
    have h₁ := hφ true w
    rw [hη₀] at h₀
    rw [hη₁] at h₁
    rw [h₀, h₁]
    simpa only [p, q, mul_assoc] using h
  · rw [if_neg hp] at h ⊢
    simpa only [LinearMap.zero_apply, Matrix.zero_apply, p, q] using h

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeHadamardResourceNorm


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The prepared H resource remains normalized when only its live output
endpoint has already been encrypted. -/
theorem hadamardOutputResource_weight (v : ℕ) (π : Equiv.Perm (Positions v)) (second : Pad (Positions v)) :
    (∑ s : BellRecord v, ‖hadamardOutputResource v π second s.1 s.2‖ ^ 2) = 1 := by
  let S (i : Bool) (b : Report v) := encrypt π second
    (encodeWithTraps v (fun j (_ : Unit) => Distillation.hadamardPair i j)) b ()
  have hEntry (a b : Report v) : hadamardOutputResource v π second a b =
      encodeWithTraps v (fun i (_ : Unit) => S i b) a () := by
    let p : Pad (Positions v) := ⟨0,0⟩
    let a₀ := a ∘ π.symm
    have hi : rawZIndex π p a₀ = a := by
      funext i
      simp [p, a₀, rawZIndex]
    have h := encryptPair_attachTrapsPair v π p second
      (fun ij (_ : Unit) => Distillation.hadamardPair ij.1 ij.2) a₀ b ()
    change encryptedHadamardResource v π p second a₀ b =
      encrypt π p (encodeWithTraps v (fun i (_ : Unit) => S i b)) a₀ () at h
    rw [encryptedHadamardResource_outputOnly, hi] at h
    change PauliBinary.sign (0 ⬝ᵥ (a₀ + 0)) * hadamardOutputResource v π second a b =
      PauliBinary.sign (0 ⬝ᵥ (a₀ + 0)) * encodeWithTraps v (fun i (_ : Unit) => S i b) (rawZIndex π p a₀) () at h
    simpa only [zero_dotProduct, PauliBinary.sign_zero, one_mul, hi] using h
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [hEntry, encodeWithTraps_preserves_weight]
  rw [Finset.sum_comm]
  simp only [S, encrypt_preserves_weight, encodeWithTraps_preserves_weight, Fintype.sum_bool]
  norm_num [Distillation.hadamardPair, norm_div]

private abbrev cvqcPrivate8_LiveBasis (v n : ℕ) (Ref : Type*) := RegisterBasis v n × Ref

private def cvqcPrivate8_hadamardPreparationCoordinates (v n : ℕ) (i : Fin n) (Ref : Type*) :
    ((Fin 1 → BellRecord v) × cvqcPrivate8_LiveBasis v n Ref) ≃ BellRecord v × cvqcPrivate8_LiveBasis v n Ref where
  toFun x := (((x.1 0).2,x.2.1 i),(Function.update x.2.1 i (x.1 0).1,x.2.2))
  invFun x := (fun _ => (x.2.1 i,x.1.1),(Function.update x.2.1 i x.1.2,x.2.2))
  left_inv p := by
    rcases p with ⟨w,a,r⟩
    apply Prod.ext
    · funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp only [Function.update_self, Prod.eta]
    · apply Prod.ext
      · simp only [Function.update_idem, Function.update_eq_self]
      · rfl
  right_inv w := by
    rcases w with ⟨p,a,r⟩
    apply Prod.ext
    · simp only [Function.update_self, Prod.eta]
    · apply Prod.ext
      · simp only [Function.update_idem, Function.update_eq_self]
      · rfl

/-- Loading the literal native H resource, with the live output endpoint key
already applied, preserves the joint norm on arbitrary incoming ciphertext. -/
theorem nativeHadamardPreparation_isometry {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v n : ℕ) (π : Equiv.Perm (Positions v)) (i : Fin n) (second : Pad (Positions v)) :
    (nativeHadamardPreparation v n π i second Ref)ᴴ * nativeHadamardPreparation v n π i second Ref = 1 := by
  let φ (a : BellRecord v) := hadamardOutputResource v π second a.1 a.2
  let J : Matrix (BellRecord v × cvqcPrivate8_LiveBasis v n Ref) (cvqcPrivate8_LiveBasis v n Ref) ℂ := terminalWorkspaceInclusion φ
  let E := cvqcPrivate8_hadamardPreparationCoordinates v n i Ref
  have hφ : (∑ z, star (φ z) * φ z) = 1 := by
    have h (a : ℂ) : star a * a = (↑(‖a‖ ^ 2) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [h, ← Complex.ofReal_sum]
    rw [show (∑ z, ‖φ z‖ ^ 2) = 1 from hadamardOutputResource_weight v π second, Complex.ofReal_one]
  have hJ : Jᴴ * J = 1 := terminalWorkspaceInclusion_isometry φ hφ
  have h : nativeHadamardPreparation v n π i second Ref = J.submatrix E id := by
    ext w x
    simp only [nativeHadamardPreparation, J, terminalWorkspaceInclusion, Matrix.submatrix_apply,
      Matrix.of_apply, id_eq, E, cvqcPrivate8_hadamardPreparationCoordinates, Equiv.coe_fn_mk, φ, eq_comm]
    by_cases hEq : x = (Function.update w.2.1 i (w.1 0).1,w.2.2) <;> simp only [hEq, if_true, if_false]
  rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hJ]

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalPauliExpansion


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary Distillation TrapCode
open scoped Matrix Classical

abbrev AccusedWidth (v : ℕ) := 3 * (3 * 7 ^ v)

private abbrev cvqcPrivate9_FlatWord (v : ℕ) := BinaryWord (Fin (AccusedWidth v))
abbrev FlatCoordinateFrame (v : ℕ) := cvqcPrivate9_FlatWord v × cvqcPrivate9_FlatWord v

private noncomputable def cvqcPrivate9_accusedCoordinates (v : ℕ) :
    Fin (AccusedWidth v) ≃ Fin 3 × Positions v :=
  Fintype.equivOfCardEq (by simp [AccusedWidth, Positions, Fintype.card_prod])

private noncomputable def cvqcPrivate9_flatten (v : ℕ) :
    CoordinateTriple v ≃ cvqcPrivate9_FlatWord v where
  toFun p j := p (cvqcPrivate9_accusedCoordinates v j).1 (cvqcPrivate9_accusedCoordinates v j).2
  invFun w b j := w ((cvqcPrivate9_accusedCoordinates v).symm (b, j))
  left_inv p := by funext b j; simp
  right_inv w := by funext i; simp

private theorem cvqcPrivate9_flatten_add (v : ℕ) (a b : CoordinateTriple v) :
    cvqcPrivate9_flatten v (a + b) = cvqcPrivate9_flatten v a + cvqcPrivate9_flatten v b := rfl

private theorem cvqcPrivate9_flatten_dot (v : ℕ) (a b : CoordinateTriple v) :
    cvqcPrivate9_flatten v a ⬝ᵥ cvqcPrivate9_flatten v b = ∑ j, a j ⬝ᵥ b j := by
  change (∑ i, a (cvqcPrivate9_accusedCoordinates v i).1 (cvqcPrivate9_accusedCoordinates v i).2 *
      b (cvqcPrivate9_accusedCoordinates v i).1 (cvqcPrivate9_accusedCoordinates v i).2) = _
  rw [Equiv.sum_comp (cvqcPrivate9_accusedCoordinates v) (fun i => a i.1 i.2 * b i.1 i.2)]
  simp only [Fintype.sum_prod_type, dotProduct]

private theorem cvqcPrivate9_sign_sum_eq_prod {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    sign (∑ i ∈ s, a i) = ∏ i ∈ s, sign (a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t h ht => simp [Finset.sum_insert, Finset.prod_insert, h, sign_add, ht]

/-- Turn the binary Pauli label into the exact three-block physical ordering of Section 10. -/
noncomputable def localPauliLabel (v : ℕ) (q : FlatCoordinateFrame v) : CoordinateFrame v :=
  ((cvqcPrivate9_flatten v).symm q.1, (cvqcPrivate9_flatten v).symm q.2)

/-- The Pauli expansion coefficient of an arbitrary linear operator on one whole physical
coordinate triple, following the generic finite measured-register expansion. -/
noncomputable def localPauliCoefficient (v : ℕ) (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (q : FlatCoordinateFrame v) : ℂ :=
  measuredPauliCoeff (fun (p r : cvqcPrivate9_FlatWord v × Unit) =>
    K ((cvqcPrivate9_flatten v).symm p.1) ((cvqcPrivate9_flatten v).symm r.1)) q () ()

/-- An arbitrary complex operator on the accused coordinate triple is the coherent sum of
the exact Paulis used in the syndrome-survivor statement, also in arbitrary reference slices. -/
theorem localPauliExpansion {Ref : Type*} (v : ℕ)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : CoordinateTriple v → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) :
    (K *ᵥ (fun p => ψ p r)) out =
      ∑ q : FlatCoordinateFrame v, localPauliCoefficient v K q *
        coordinatePauli (localPauliLabel v q) ψ out r := by
  let e := cvqcPrivate9_flatten v
  let M : Matrix (cvqcPrivate9_FlatWord v × Unit) (cvqcPrivate9_FlatWord v × Unit) ℂ :=
    fun p r => K (e.symm p.1) (e.symm r.1)
  have hK (p : CoordinateTriple v) : K out p =
      ∑ q : FlatCoordinateFrame v,
        if e p = e out + q.1 then sign (q.2 ⬝ᵥ e p) * localPauliCoefficient v K q else 0 := by
    have h := congrArg (fun N : Matrix (cvqcPrivate9_FlatWord v × Unit)
        (cvqcPrivate9_FlatWord v × Unit) ℂ => N (e out, ()) (e p, ())) (measuredPauliExpansion_coeff M)
    simpa only [measuredPauliExpansion, Matrix.of_apply, localPauliCoefficient, M, e,
      Equiv.symm_apply_apply] using h.symm
  have hShift (p : CoordinateTriple v) (q : FlatCoordinateFrame v) :
      e p = e out + q.1 ↔ p = out + (localPauliLabel v q).1 := by
    rw [← e.injective.eq_iff]
    change e p = e out + q.1 ↔ e p = cvqcPrivate9_flatten v (out + (e.symm q.1))
    rw [cvqcPrivate9_flatten_add, e.apply_symm_apply]
  change (∑ p, K out p * ψ p r) = _
  simp only [hK, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  have hTerm (p : CoordinateTriple v) :
      (if e p = e out + q.1 then sign (q.2 ⬝ᵥ e p) * localPauliCoefficient v K q else 0) * ψ p r =
        if p = out + (localPauliLabel v q).1 then
          sign (q.2 ⬝ᵥ e p) * localPauliCoefficient v K q * ψ p r else 0 := by
    by_cases h : p = out + (localPauliLabel v q).1
    · rw [if_pos ((hShift p q).mpr h), if_pos h]
    · rw [if_neg ((hShift p q).not.mpr h), if_neg h, zero_mul]
  simp only [hTerm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hexp : (q.2 ⬝ᵥ e (out + (localPauliLabel v q).1)) =
      ∑ j, (localPauliLabel v q).2 j ⬝ᵥ (out j + (localPauliLabel v q).1 j) := by
    rw [← e.apply_symm_apply q.2]
    exact cvqcPrivate9_flatten_dot v (e.symm q.2) _
  rw [hexp, cvqcPrivate9_sign_sum_eq_prod]
  unfold coordinatePauli
  ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalLocalOverlap


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary TrapCode GardenHose
open scoped Matrix Classical

/-- Physical column of the inner trap-code isometry with the specified logical bit. -/
noncomputable def innerColumn (v : ℕ) (b : Bool) (y : Report v) : ℂ :=
  encodeWithTraps v (fun c (_ : Unit) => if c = b then 1 else 0) y ()

/-- Uniform logical overlap against a single physical Pauli, before the outer syndrome checks. -/
noncomputable def innerPauliOverlap (v : ℕ) (x z : Report v) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ b : Bool, ∑ y : Report v,
    (sign (z ⬝ᵥ (y + x)) * innerColumn v b (y + x)) * star (innerColumn v b y)

private theorem cvqcPrivate10_column_support (v : ℕ) (b : Bool) (y : Report v) :
    innerColumn v b y =
      if (zeroPart y = 0 ∧ dataPart y ∈ binDual (Steane.checks v)) ∧
        CSS.logicalParity (dataPart y) = b then plusTrapScale (Fin (7 ^ v)) * CSS.logicalNormalization v else 0 := by
  unfold innerColumn encodeWithTraps
  rw [zeroTraps_iff]
  by_cases ht : zeroPart y = 0 <;> by_cases hc : dataPart y ∈ binDual (Steane.checks v)
  · by_cases hp : CSS.logicalParity (dataPart y) = b
    · simp [ht, hc, hp, CSS.logicalState_amplitude, mul_ite]
    · simp [ht, hc, hp, CSS.logicalState_amplitude, mul_ite]
  · simp [ht, hc, CSS.logicalState_amplitude]
  · simp [ht]
  · simp [ht]

private theorem cvqcPrivate10_parity_add {n : ℕ} (a b : Fin n → ZMod 2) :
    CSS.logicalParity (a + b) = xor (CSS.logicalParity a) (CSS.logicalParity b) := by
  have h (a b : ZMod 2) : decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide +revert
  change decide ((∑ i, (a + b) i) = 1) = xor (decide ((∑ i, a i) = 1)) (decide ((∑ i, b i) = 1))
  rw [show (∑ i, (a + b) i) = (∑ i, a i) + ∑ i, b i by
    simp [Pi.add_apply, Finset.sum_add_distrib]]
  exact h _ _

private theorem cvqcPrivate10_word_double {ι : Type*} (a : BinaryWord ι) : a + a = 0 := by
  have h (a : ZMod 2) : a + a = 0 := by decide +revert
  exact funext fun i => h (a i)

private theorem cvqcPrivate10_parity_zero_iff {n : ℕ} (a : Fin n → ZMod 2) :
    CSS.logicalParity a = false ↔ (∑ i, a i) = 0 := by
  change decide ((∑ i, a i) = 1) = false ↔ _
  have h (a : ZMod 2) : decide (a = 1) = false ↔ a = 0 := by decide +revert
  exact h _

private theorem cvqcPrivate10_simultaneous_support_x (v : ℕ) (b : Bool) (y x : Report v)
    (h : innerColumn v b y ≠ 0) (h' : innerColumn v b (y + x) ≠ 0) :
    x ∈ trapXSupport v := by
  have get (a : Report v) (h : innerColumn v b a ≠ 0) :
      (zeroPart a = 0 ∧ dataPart a ∈ binDual (Steane.checks v)) ∧ CSS.logicalParity (dataPart a) = b := by
    by_contra hn
    rw [cvqcPrivate10_column_support, if_neg hn] at h
    exact h rfl
  have h₀ := get y h
  have h₁ := get (y + x) h'
  have hd : dataPart (y + x) = dataPart y + dataPart x := rfl
  have hz : zeroPart (y + x) = zeroPart y + zeroPart x := rfl
  have hpar : CSS.logicalParity (dataPart x) = false := by
    rw [hd, cvqcPrivate10_parity_add, h₀.2] at h₁
    have he (b p : Bool) : xor b p = b → p = false := by decide +revert
    exact he _ _ h₁.2
  refine ⟨(Steane.mem_checks_iff v _).2 ⟨?_, (cvqcPrivate10_parity_zero_iff _).1 hpar⟩, ?_⟩
  · have h' := h₁.1.2
    rw [hd] at h'
    have hd' := (binDual (Steane.checks v)).sub_mem h' h₀.1.2
    rwa [add_comm, add_sub_cancel_right] at hd'
  · have h' := h₁.1.1
    rwa [hz, h₀.1.1, zero_add] at h'

private theorem cvqcPrivate10_innerColumn_shift (v : ℕ) (b : Bool) (y w : Report v)
    (hw : zeroPart w = 0 ∧ dataPart w ∈ binDual (Steane.checks v)) :
    innerColumn v (xor b (CSS.logicalParity (dataPart w))) (y + w) = innerColumn v b y := by
  rw [cvqcPrivate10_column_support, cvqcPrivate10_column_support]
  have hd : dataPart (y + w) = dataPart y + dataPart w := rfl
  have hz : zeroPart (y + w) = zeroPart y + zeroPart w := rfl
  simp only [hd, hz, hw.1, add_zero, (binDual (Steane.checks v)).add_mem_iff_left hw.2, cvqcPrivate10_parity_add]
  have h (a b c : Bool) : xor a c = xor b c ↔ a = b := by decide +revert
  simp only [h]

private theorem cvqcPrivate10_trapParts_dot (v : ℕ) (a b : Report v) :
    a ⬝ᵥ b = (dataPart a ⬝ᵥ dataPart b) + (zeroPart a ⬝ᵥ zeroPart b) +
      plusPart a ⬝ᵥ plusPart b := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, dataPart, zeroPart, plusPart]

/-- A phase word outside the Z stabilizer support has an odd overlap with an actually
supported computational translation, including the appropriate unrestricted traps. -/
private theorem cvqcPrivate10_nontrivialPhase_witness (v : ℕ) (z : Report v) (h : z ∉ trapZSupport v) :
    ∃ w : Report v, (zeroPart w = 0 ∧ dataPart w ∈ binDual (Steane.checks v)) ∧ z ⬝ᵥ w = 1 := by
  let e := splitBlock (Fin (7 ^ v))
  by_cases hz : plusPart z = 0
  · have hNot : dataPart z ∉ Steane.checks v := fun hd => h ⟨hd, hz⟩
    have hx : ∃ a ∈ binDual (Steane.checks v), dataPart z ⬝ᵥ a = 1 := by
      by_cases hDual : dataPart z ∈ binDual (Steane.checks v)
      · refine ⟨fun _ => 1, (Steane.allOnes_is_logical v).1, ?_⟩
        have hS : (∑ i, dataPart z i) ≠ 0 := fun hs =>
          hNot ((Steane.mem_checks_iff v _).2 ⟨hDual, hs⟩)
        have hb (b : ZMod 2) : b ≠ 0 → b = 1 := by decide +revert
        have hdot : (dataPart z ⬝ᵥ fun _ => 1) = ∑ i, dataPart z i := by simp [dotProduct]
        rw [hdot]
        exact hb _ hS
      · change ¬∀ a ∈ Steane.checks v, a ⬝ᵥ dataPart z = 0 at hDual
        push Not at hDual
        obtain ⟨a, ha, hn⟩ := hDual
        refine ⟨a, Steane.checks_le_binDual v ha, ?_⟩
        rw [dotProduct_comm]
        have hb (b : ZMod 2) : b ≠ 0 → b = 1 := by decide +revert
        exact hb _ hn
    obtain ⟨a, ha, hza⟩ := hx
    let w := e.symm (a, 0, 0)
    have he := e.apply_symm_apply (a, 0, 0)
    refine ⟨w, ⟨congrArg (fun p => p.2.1) he, ?_⟩, ?_⟩
    · have hd : dataPart w = a := congrArg Prod.fst he
      rw [hd]
      exact ha
    · rw [cvqcPrivate10_trapParts_dot, show dataPart w = a from congrArg Prod.fst he,
        show zeroPart w = 0 from congrArg (fun p => p.2.1) he, hz, dotProduct_zero,
        zero_dotProduct, add_zero, add_zero, hza]
  · have hn : ∃ j, plusPart z j ≠ 0 := by
      by_contra! hh
      exact hz (funext hh)
    obtain ⟨j, hj⟩ := hn
    let t : BinaryWord (Fin (7 ^ v)) := Pi.single j 1
    let w := e.symm (0, 0, t)
    have he := e.apply_symm_apply (0, 0, t)
    refine ⟨w, ⟨congrArg (fun p => p.2.1) he, ?_⟩, ?_⟩
    · have hd : dataPart w = 0 := congrArg Prod.fst he
      rw [hd]
      exact (binDual (Steane.checks v)).zero_mem
    · rw [cvqcPrivate10_trapParts_dot, show dataPart w = 0 from congrArg Prod.fst he,
        show zeroPart w = 0 from congrArg (fun p => p.2.1) he,
        show plusPart w = t from congrArg (fun p => p.2.2) he, dotProduct_zero,
        dotProduct_zero, zero_add, zero_add]
      have hv : plusPart z j = 1 := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hj
      simpa [t, dotProduct_single] using hv

private theorem cvqcPrivate10_column_weight (v : ℕ) (b : Bool) :
    (∑ y, innerColumn v b y * star (innerColumn v b y)) = 1 := by
  have hn : (∑ y, ‖innerColumn v b y‖ ^ 2) = 1 := by
    unfold innerColumn
    rw [encodeWithTraps_preserves_weight]
    cases b <;> simp
  have h (y : Report v) : innerColumn v b y * star (innerColumn v b y) = (↑(‖innerColumn v b y‖ ^ 2) : ℂ) := by
    rw [Complex.sq_norm]
    exact Complex.mul_conj _
  simp only [h, ← Complex.ofReal_sum, hn, Complex.ofReal_one]

/-- The normalized trace of a physical Pauli restricted to the trapped logical space
detects exactly the universal inner-code and trap stabilizer coset. -/
theorem innerPauliOverlap_eq (v : ℕ) (x z : Report v) :
    innerPauliOverlap v x z = if x ∈ trapXSupport v ∧ z ∈ trapZSupport v then 1 else 0 := by
  by_cases hx : x ∈ trapXSupport v
  · by_cases hz : z ∈ trapZSupport v
    · have hTerm (b : Bool) (y : Report v) :
          sign (z ⬝ᵥ (y + x)) * innerColumn v b (y + x) = innerColumn v b y :=
        congrFun (congrFun (trapSupports_stabilize v x z hx hz (fun a (_ : Unit) => if a = b then 1 else 0)) y) ()
      simp only [innerPauliOverlap, hTerm, cvqcPrivate10_column_weight, hx, hz, true_and, if_true, Fintype.sum_bool]
      norm_num
    · obtain ⟨w, hw, hzw⟩ := cvqcPrivate10_nontrivialPhase_witness v z hz
      have hTerm (b : Bool) (y : Report v) : innerColumn v b (y + x) = innerColumn v b y := by
        have he := trapSupports_stabilize v x 0 hx (trapZSupport v).zero_mem
          (fun a (_ : Unit) => if a = b then 1 else 0)
        simpa [frame, innerColumn] using congrFun (congrFun he y) ()
      let c := CSS.logicalParity (dataPart w)
      let e := (show Function.Involutive (fun b : Bool => xor b c) from by
        intro b; cases b <;> cases c <;> rfl).toPerm
      let F (x' : Bool × Report v) :=
        (sign (z ⬝ᵥ (x'.2 + x)) * innerColumn v x'.1 x'.2) * star (innerColumn v x'.1 x'.2)
      have hF (a : Bool × Report v) : F ((Equiv.prodCongr e (Equiv.addRight w)) a) = -F a := by
        change sign (z ⬝ᵥ (a.2 + w + x)) *
            innerColumn v (xor a.1 c) (a.2 + w) * star (innerColumn v (xor a.1 c) (a.2 + w)) =
          -(sign (z ⬝ᵥ (a.2 + x)) * innerColumn v a.1 a.2 * star (innerColumn v a.1 a.2))
        rw [cvqcPrivate10_innerColumn_shift v _ _ _ hw,
          add_right_comm a.2 w x, dotProduct_add, hzw, sign_add, PauliBinary.sign_one]
        ring
      have hs : (∑ a, F a) = -(∑ a, F a) := by
        rw [← Finset.sum_neg_distrib]
        calc
          _ = ∑ a, F ((Equiv.prodCongr e (Equiv.addRight w)) a) :=
            (Equiv.sum_comp (Equiv.prodCongr e (Equiv.addRight w)) F).symm
          _ = _ := Finset.sum_congr rfl (fun a _ => hF a)
      have hzero : ∑ a, F a = 0 := by linear_combination hs / 2
      simp only [innerPauliOverlap, hTerm, hx, hz, true_and, if_false]
      rw [← (Fintype.sum_prod_type F), hzero, mul_zero]
  · simp only [innerPauliOverlap, hx, false_and, if_false]
    have hz (b : Bool) (y : Report v) :
        sign (z ⬝ᵥ (y + x)) * innerColumn v b (y + x) * star (innerColumn v b y) = 0 := by
      by_cases h : innerColumn v b y = 0
      · simp [h]
      · by_cases h' : innerColumn v b (y + x) = 0
        · simp [h']
        · exact (hx (cvqcPrivate10_simultaneous_support_x v b y x h h')).elim
    simp only [hz, Finset.sum_const_zero, mul_zero]

/-- Pauli-label differences in the universal inner and trap stabilizers. -/
def sameStabilizerCoset {v : ℕ} (P R : CoordinateFrame v) : Prop :=
  ∀ r, P.1 r + R.1 r ∈ trapXSupport v ∧ P.2 r + R.2 r ∈ trapZSupport v

private theorem cvqcPrivate10_sameCoset_report_support {ι : Type*} (S : AddSubgroup (BinaryWord ι))
    (H : ZMod 2) (a b q : BinaryWord ι) (h : a + b ∈ S) :
    ((fun j => H * a j) + q) ∈ S ↔ ((fun j => H * b j) + q) ∈ S := by
  have h01 : H = 0 ∨ H = 1 := by decide +revert
  rcases h01 with rfl | rfl
  · simp
  · simp only [one_mul]
    have hd : (a + q) + (a + b) = b + q := by
      calc
        _ = (a + a) + (b + q) := by abel
        _ = _ := by rw [cvqcPrivate10_word_double, zero_add]
    rw [← hd]
    exact (S.add_mem_cancel_right h).symm

/-- The output of each syndrome test depends only on the universal stabilizer coset. -/
theorem compatibleSyndromes_sameCoset {v : ℕ} (i : Fin 14) (P R : CoordinateFrame v)
    (Q : SyndromeFlips v) (h : sameStabilizerCoset P R) :
    compatibleSyndromes i P Q ↔ compatibleSyndromes i R Q := by
  unfold compatibleSyndromes
  apply and_congr
  · apply forall_congr'
    intro r
    apply forall_congr'
    intro c
    simp only [zCheckFlip, gatherMasks_single]
    exact cvqcPrivate10_sameCoset_report_support (trapXSupport v) _ _ _ _ (h r).1
  · apply forall_congr'
    intro r
    apply forall_congr'
    intro c
    simp only [xCheckFlip, gatherMasks_single]
    exact cvqcPrivate10_sameCoset_report_support (trapZSupport v) _ _ _ _ (h r).2

/-- The accepted Pauli components are exactly the reconstructed stabilizer coset, if
that coset is consistent with the non-selected checks. Otherwise none survive. -/
theorem compatibleSyndromes_iff_reconstructed {v : ℕ} (i : Fin 14) (P : CoordinateFrame v)
    (Q : SyndromeFlips v) :
    compatibleSyndromes i P Q ↔
      compatibleSyndromes i (reconstructedTriple i Q) Q ∧ sameStabilizerCoset P (reconstructedTriple i Q) := by
  constructor
  · intro hp
    have h : sameStabilizerCoset P (reconstructedTriple i Q) :=
      threeCoordinate_accepted_masks (trapXSupport v) (trapZSupport v) i P.1 P.2 Q.1 Q.2 hp.1 hp.2
    exact ⟨(compatibleSyndromes_sameCoset i P _ Q h).mp hp, h⟩
  · rintro ⟨hr, h⟩
    exact (compatibleSyndromes_sameCoset i P _ Q h).mpr hr

private theorem cvqcPrivate10_star_binaryPhase (z : ZMod 2) : star (sign z) = sign z := by
  have h : z = 0 ∨ z = 1 := by decide +revert
  rcases h with rfl | rfl <;> simp

private noncomputable def cvqcPrivate10_innerRelativeOverlap (v : ℕ) (px pz rx rz : Report v) : ℂ :=
  (2 : ℂ)⁻¹ * ∑ b : Bool, ∑ y : Report v,
    (sign (pz ⬝ᵥ (y + px)) * innerColumn v b (y + px)) *
      star (sign (rz ⬝ᵥ (y + rx)) * innerColumn v b (y + rx))

private theorem cvqcPrivate10_innerRelativeOverlap_eq (v : ℕ) (px pz rx rz : Report v) :
    cvqcPrivate10_innerRelativeOverlap v px pz rx rz =
      sign (rz ⬝ᵥ (px + rx)) * innerPauliOverlap v (px + rx) (pz + rz) := by
  let dx := px + rx
  let e := Equiv.addRight rx
  let F (b : Bool) (y : Report v) :=
    (sign (pz ⬝ᵥ (y + px)) * innerColumn v b (y + px)) *
      star (sign (rz ⬝ᵥ (y + rx)) * innerColumn v b (y + rx))
  have hsum (b : Bool) : (∑ y : Report v, F b y) =
      ∑ y : Report v, (F b (e y)) := (Equiv.sum_comp e (F b)).symm
  unfold cvqcPrivate10_innerRelativeOverlap
  change (2 : ℂ)⁻¹ * (∑ b, ∑ y, F b y) = _
  simp only [hsum, innerPauliOverlap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  have hShift : y + rx + px = y + dx := by dsimp only [dx]; abel
  have hNoShift : y + rx + rx = y := by rw [add_assoc, cvqcPrivate10_word_double, add_zero]
  have hPhase : (pz ⬝ᵥ (y + dx)) + (rz ⬝ᵥ y) =
      (rz ⬝ᵥ dx) + (pz + rz) ⬝ᵥ (y + dx) := by
    rw [add_dotProduct, dotProduct_add rz y dx]
    symm
    calc
      _ = ((rz ⬝ᵥ dx) + (rz ⬝ᵥ dx)) + ((pz ⬝ᵥ (y + dx)) + (rz ⬝ᵥ y)) := by abel
      _ = _ := by
        have h (a : ZMod 2) : a + a = 0 := by decide +revert
        rw [h, zero_add]
  change (2 : ℂ)⁻¹ * ((sign (pz ⬝ᵥ (y + rx + px)) * innerColumn v b (y + rx + px)) *
      star (sign (rz ⬝ᵥ (y + rx + rx)) * innerColumn v b (y + rx + rx))) = _
  rw [hShift, hNoShift, star_mul, cvqcPrivate10_star_binaryPhase]
  calc
    _ = (2 : ℂ)⁻¹ * (sign ((pz ⬝ᵥ (y + dx)) + (rz ⬝ᵥ y)) *
        (innerColumn v b (y + dx) * star (innerColumn v b y))) := by rw [sign_add]; ring
    _ = _ := by rw [hPhase, sign_add]; ring

/-- The column of the tensor-product physical encoder for a logical coordinate triple. -/
noncomputable def coordinateCodeColumn (v : ℕ) (b : Fin 3 → Bool) (y : CoordinateTriple v) : ℂ :=
  ∏ j, innerColumn v (b j) (y j)

private noncomputable def cvqcPrivate10_coordinateRelativeOverlap (v : ℕ) (P R : CoordinateFrame v) : ℂ :=
  (8 : ℂ)⁻¹ * ∑ b : Fin 3 → Bool, ∑ y : CoordinateTriple v,
    coordinatePauli P (fun a (_ : Unit) => coordinateCodeColumn v b a) y () *
      star (coordinatePauli R (fun a (_ : Unit) => coordinateCodeColumn v b a) y ())

private theorem cvqcPrivate10_coordinateRelativeOverlap_factor (v : ℕ) (P R : CoordinateFrame v) :
    cvqcPrivate10_coordinateRelativeOverlap v P R =
      ∏ j, cvqcPrivate10_innerRelativeOverlap v (P.1 j) (P.2 j) (R.1 j) (R.2 j) := by
  let F (j : Fin 3) (b : Bool) (y : Report v) :=
    (sign (P.2 j ⬝ᵥ (y + P.1 j)) * innerColumn v b (y + P.1 j)) *
      star (sign (R.2 j ⬝ᵥ (y + R.1 j)) * innerColumn v b (y + R.1 j))
  have hEntry (b : Fin 3 → Bool) (y : CoordinateTriple v) :
      coordinatePauli P (fun a (_ : Unit) => coordinateCodeColumn v b a) y () *
        star (coordinatePauli R (fun a (_ : Unit) => coordinateCodeColumn v b a) y ()) =
        ∏ j, F j (b j) (y j) := by
    simp only [coordinatePauli, coordinateCodeColumn, Pi.add_apply, star_mul, star_prod,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [F, star_mul]
  unfold cvqcPrivate10_coordinateRelativeOverlap cvqcPrivate10_innerRelativeOverlap
  simp only [hEntry]
  have hInner (b : Fin 3 → Bool) : (∑ y : CoordinateTriple v, ∏ j, F j (b j) (y j)) =
      ∏ j, ∑ a : Report v, F j (b j) a :=
    (Fintype.prod_sum (fun j a => F j (b j) a)).symm
  rw [Finset.sum_congr rfl (fun b _ => hInner b),
    ← Fintype.prod_sum (fun (j : Fin 3) (b : Bool) => ∑ a : Report v, F j b a)]
  change (8 : ℂ)⁻¹ * (∏ j : Fin 3, ∑ b : Bool, ∑ a : Report v, F j b a) =
    ∏ j : Fin 3, ((2 : ℂ)⁻¹ * ∑ b : Bool, ∑ a : Report v, F j b a)
  rw [Finset.prod_mul_distrib]
  norm_num

/-- Normalized trace inner product against the reconstructed Pauli is either its
commutation phase or zero, depending only on its stabilizer coset. -/
theorem coordinateRelativeOverlap_eq (v : ℕ) (P R : CoordinateFrame v) :
    cvqcPrivate10_coordinateRelativeOverlap v P R =
      if sameStabilizerCoset P R then reconstructionPhase P R else 0 := by
  rw [cvqcPrivate10_coordinateRelativeOverlap_factor]
  simp only [cvqcPrivate10_innerRelativeOverlap_eq, innerPauliOverlap_eq]
  by_cases h : sameStabilizerCoset P R
  · simp only [if_pos h, if_pos (h _), mul_one, reconstructionPhase]
  · rw [if_neg h]
    have hn : ∃ j, ¬(P.1 j + R.1 j ∈ trapXSupport v ∧ P.2 j + R.2 j ∈ trapZSupport v) := by
      simpa only [sameStabilizerCoset, not_forall] using h
    obtain ⟨j, hj⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj, mul_zero])

/-- The three independently trapped logical wires embedded in the accused coordinate. -/
noncomputable def coordinateEncoder (v : ℕ) : Matrix (CoordinateTriple v) (Fin 3 → Bool) ℂ :=
  Matrix.of fun y b => coordinateCodeColumn v b y

/-- Matrix of the physical Pauli on the three accused coordinate registers. -/
noncomputable def coordinatePauliMatrix (v : ℕ) (P : CoordinateFrame v) :
    Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ :=
  Matrix.of fun y a => if a = y + P.1 then ∏ j, sign (P.2 j ⬝ᵥ (y j + P.1 j)) else 0

private theorem cvqcPrivate10_coordinatePauliMatrix_encoder (v : ℕ) (P : CoordinateFrame v)
    (b : Fin 3 → Bool) (y : CoordinateTriple v) :
    (coordinatePauliMatrix v P * coordinateEncoder v) y b =
      coordinatePauli P (fun a (_ : Unit) => coordinateCodeColumn v b a) y () := by
  simp only [Matrix.mul_apply, coordinatePauliMatrix, coordinateEncoder, Matrix.of_apply,
    coordinatePauli, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem cvqcPrivate10_innerColumn_orthonormal (v : ℕ) (a b : Bool) :
    (∑ y, star (innerColumn v a y) * innerColumn v b y) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst b
    simpa only [if_true, mul_comm (star _) _] using cvqcPrivate10_column_weight v a
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    rw [cvqcPrivate10_column_support, cvqcPrivate10_column_support]
    by_cases ha : CSS.logicalParity (dataPart y) = a
    · have hb : CSS.logicalParity (dataPart y) ≠ b := fun hb => h (ha.symm.trans hb)
      simp only [hb, and_false, if_false, mul_zero]
    · simp only [ha, and_false, if_false, star_zero, zero_mul]

/-- The native tensor encoder is an isometry, including all inner checks and traps. -/
theorem coordinateEncoder_isometry (v : ℕ) : (coordinateEncoder v)ᴴ * coordinateEncoder v = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, coordinateEncoder, Matrix.of_apply,
    coordinateCodeColumn, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (j : Fin 3) (w : Report v) =>
    star (innerColumn v (a j) w) * innerColumn v (b j) w)]
  simp only [cvqcPrivate10_innerColumn_orthonormal, Matrix.one_apply]
  by_cases he : a = b
  · simp [he]
  · rw [if_neg he]
    have hn : ∃ j, a j ≠ b j := by
      by_contra! h
      exact he (funext h)
    obtain ⟨j, hj⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

private theorem cvqcPrivate10_normalizedTrace_expansion (v : ℕ)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (R : CoordinateFrame v) :
    (8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
      (K * coordinateEncoder v)) =
    ∑ q : FlatCoordinateFrame v, localPauliCoefficient v K q *
      cvqcPrivate10_coordinateRelativeOverlap v (localPauliLabel v q) R := by
  have hK (y : CoordinateTriple v) (b : Fin 3 → Bool) :
      (K * coordinateEncoder v) y b =
      ∑ q : FlatCoordinateFrame v, localPauliCoefficient v K q *
        coordinatePauli (localPauliLabel v q) (fun a (_ : Unit) => coordinateCodeColumn v b a) y () :=
    localPauliExpansion v K (fun a (_ : Unit) => coordinateCodeColumn v b a) y ()
  let F (b : Fin 3 → Bool) (y : CoordinateTriple v) (q : FlatCoordinateFrame v) :=
    let θ := fun a (_ : Unit) => coordinateCodeColumn v b a
    localPauliCoefficient v K q * coordinatePauli (localPauliLabel v q) θ y () *
      star (coordinatePauli R θ y ())
  calc
    _ = (8 : ℂ)⁻¹ * ∑ b : Fin 3 → Bool, ∑ y : CoordinateTriple v, ∑ q, F b y q := by
      unfold Matrix.trace
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      rw [Matrix.diag_apply, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y _
      rw [Matrix.conjTranspose_apply, hK, cvqcPrivate10_coordinatePauliMatrix_encoder, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      exact mul_comm _ _
    _ = (8 : ℂ)⁻¹ * ∑ q : FlatCoordinateFrame v, ∑ b : Fin 3 → Bool, ∑ y : CoordinateTriple v, F b y q := by
      congr 1
      have hSwap (b : Fin 3 → Bool) : (∑ y : CoordinateTriple v, ∑ q, F b y q) =
          ∑ q : FlatCoordinateFrame v, ∑ y : CoordinateTriple v, F b y q := Finset.sum_comm
      simp_rw [hSwap]
      exact Finset.sum_comm
    _ = _ := by
      simp only [cvqcPrivate10_coordinateRelativeOverlap, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro y _
      unfold F
      ring

/-- The one-bad coefficient is exactly the paper's normalized compressed trace when
the reconstructed coset passes the remaining checks. -/
theorem survivingCoefficient_eq_normalizedTrace (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v)
    (h : compatibleSyndromes i (reconstructedTriple i Q) Q) :
    let R := reconstructedTriple i Q
    (∑ q : FlatCoordinateFrame v, if compatibleSyndromes i (localPauliLabel v q) Q then
      localPauliCoefficient v K q * reconstructionPhase (localPauliLabel v q) R else 0) =
      (8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
        (K * coordinateEncoder v)) := by
  dsimp only
  rw [cvqcPrivate10_normalizedTrace_expansion]
  apply Finset.sum_congr rfl
  intro q _
  rw [coordinateRelativeOverlap_eq]
  have he := compatibleSyndromes_iff_reconstructed i (localPauliLabel v q) Q
  simp only [h, true_and] at he
  by_cases hq : compatibleSyndromes i (localPauliLabel v q) Q
  · simp [hq, he.mp hq]
  · simp [hq, he.not.mp hq]

/-- The reconstructed coordinate in physical ciphertext order depends on the selected
syndrome-register Paulis, irrespective of the common permutation. -/
theorem reconstructedPhysicalKeys {v : ℕ} (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) (r : Fin 3) :
    (reconstructedTriple i (unpermuteSyndromeFlips π q)).1 r ∘ π.symm =
      (q.1 r (selectedZ i)).x ∧
    (reconstructedTriple i (unpermuteSyndromeFlips π q)).2 r ∘ π.symm =
      (q.2 r (selectedX i)).z := by
  constructor <;> funext j <;> simp [reconstructedTriple, reconstructedMask, unpermuteSyndromeFlips]

/-- Complete native one-bad syndrome branch for an arbitrary local operator. When the
reconstructed coset passes, the raw report amplitude is the phased honest branch
multiplied by the normalized compressed trace. An inconsistent coset gives zero. -/
theorem acceptedSyndromeOperator {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (out : CoordinateTriple v) (r : Ref) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    (∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
      extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
      coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) out r) =
      if compatibleSyndromes i R Q then
        ((8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
          (K * coordinateEncoder v))) *
        (referenceSyndromeAmplitude v π k q raw * coordinatePauli R (encodeTrapCoordinate v ψ) out r)
      else 0 := by
  dsimp only
  rw [acceptedSyndromeReports_coherent v π i k q raw h (localPauliLabel v)
    (localPauliCoefficient v K) ψ out r]
  by_cases hc : compatibleSyndromes i (reconstructedTriple i (unpermuteSyndromeFlips π q))
      (unpermuteSyndromeFlips π q)
  · rw [if_pos hc, survivingCoefficient_eq_normalizedTrace v i K _ hc]
  · rw [if_neg hc]
    have hn (j : FlatCoordinateFrame v) :
        ¬compatibleSyndromes i (localPauliLabel v j) (unpermuteSyndromeFlips π q) :=
      fun h => hc ((compatibleSyndromes_iff_reconstructed _ _ _).mp h).1
    simp only [hn, if_false, Finset.sum_const_zero, zero_mul]

private theorem cvqcPrivate10_coordinatePauliEncoder_weight (v : ℕ) (R : CoordinateFrame v) (b : Fin 3 → Bool) :
    (∑ y, ‖(coordinatePauliMatrix v R * coordinateEncoder v) y b‖ ^ 2) = 1 := by
  have hsign (z : ZMod 2) : ‖sign z‖ = 1 := by
    have h : z = 0 ∨ z = 1 := by decide +revert
    rcases h with rfl | rfl <;> simp
  simp only [cvqcPrivate10_coordinatePauliMatrix_encoder, coordinatePauli, coordinateCodeColumn, norm_mul,
    norm_prod, hsign, Finset.prod_const_one, one_mul, ← Finset.prod_pow]
  change (∑ y : CoordinateTriple v, ∏ j, ‖innerColumn v (b j) ((Equiv.addRight R.1) y j)‖ ^ 2) = _
  rw [Equiv.sum_comp (Equiv.addRight R.1) (fun y : CoordinateTriple v =>
    ∏ j, ‖innerColumn v (b j) (y j)‖ ^ 2)]
  rw [← Fintype.prod_sum (fun (j : Fin 3) (y : Report v) => ‖innerColumn v (b j) y‖ ^ 2)]
  have hWeight (j : Fin 3) : (∑ y, ‖innerColumn v (b j) y‖ ^ 2) = 1 := by
    unfold innerColumn
    rw [encodeWithTraps_preserves_weight]
    cases b j <;> simp
  simp only [hWeight, Finset.prod_const_one]

theorem coordinateEncoder_column_weight (v : ℕ) (b : Fin 3 → Bool) :
    (∑ y, ‖coordinateEncoder v y b‖ ^ 2) = 1 := by
  have hI : coordinatePauliMatrix v (0, 0) = 1 := by
    ext y a
    simp [coordinatePauliMatrix, Matrix.one_apply, eq_comm]
  simpa only [hI, Matrix.one_mul] using cvqcPrivate10_coordinatePauliEncoder_weight v (0, 0) b

/-- Hilbert–Schmidt Cauchy–Schwarz gives the precise coefficient bound for the actual
physical coordinate encoder and reconstructed Pauli. -/
theorem normalizedSyndromeTrace_sq_le (v : ℕ) (R : CoordinateFrame v)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) :
    ‖(8 : ℂ)⁻¹ * Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ *
      (K * coordinateEncoder v))‖ ^ 2 ≤
      (∑ b : Fin 3 → Bool, ∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2) / 8 := by
  let U := coordinatePauliMatrix v R * coordinateEncoder v
  let Y := K * coordinateEncoder v
  let A : Type := (Fin 3 → Bool) × CoordinateTriple v
  let f (a : A) := U a.2 a.1
  let g (a : A) := Y a.2 a.1
  have hTrace : Matrix.trace (Uᴴ * Y) = ∑ a : A, star (f a) * g a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, f, g, A]
  have hSq : ‖∑ a : A, star (f a) * g a‖ ^ 2 ≤
      (∑ a : A, ‖f a‖ ^ 2) * (∑ a : A, ‖g a‖ ^ 2) := by
    have hn : ‖∑ a : A, star (f a) * g a‖ ≤ ∑ a : A, ‖f a‖ * ‖g a‖ := by
      simpa only [norm_mul, norm_star] using
        (norm_sum_le (Finset.univ : Finset A) (fun a => star (f a) * g a))
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a : A => ‖f a‖) (fun a : A => ‖g a‖))
  have hWeight : (∑ a : A, ‖f a‖ ^ 2) = 8 := by
    simp [A, f, U, Fintype.sum_prod_type, cvqcPrivate10_coordinatePauliEncoder_weight]
  rw [hWeight] at hSq
  change ‖(8 : ℂ)⁻¹ * Matrix.trace (Uᴴ * Y)‖ ^ 2 ≤ _
  rw [hTrace, norm_mul, mul_pow]
  have hinv : ‖(8 : ℂ)⁻¹‖ ^ 2 = (1 : ℝ) / 64 := by norm_num
  rw [hinv]
  have hg : (∑ a : A, ‖g a‖ ^ 2) =
      ∑ b : Fin 3 → Bool, ∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2 := by
    simp only [A, g, Y, Fintype.sum_prod_type]
  rw [← hg]
  linarith

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TriorthogonalOneBadBudget


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open Distillation TrapCode
open scoped Matrix MatrixOrder ComplexOrder Kronecker Classical

/-- The Section 10 coefficient multiplies the entire accepted branch by the
normalized compressed trace. For inconsistent checks it is zero. -/
noncomputable def oneBadCoefficient (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v) : ℂ :=
  let R := reconstructedTriple i Q
  if compatibleSyndromes i R Q then (8 : ℂ)⁻¹ *
    Matrix.trace ((coordinatePauliMatrix v R * coordinateEncoder v)ᴴ * (K * coordinateEncoder v)) else 0

theorem oneBadCoefficient_sq_le (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v) :
    ‖oneBadCoefficient v i K Q‖ ^ 2 ≤ (∑ b : Fin 3 → Bool, ∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2) / 8 := by
  unfold oneBadCoefficient
  dsimp only
  split
  · exact normalizedSyndromeTrace_sq_le v _ K
  · simp
    positivity

/-- The actual one-bad CCZ coefficients preserve the full joint Kraus bound on the
remaining bad registers. This is the source's normalized partial-trace inequality,
using the exactly checked coordinate isometry and without fixing the remaining history. -/
theorem oneBadCoefficient_joint_budget {S T J : Type*} [Fintype S] [Fintype T] [Fintype J]
    [DecidableEq S] (v : ℕ) (i : Fin 14)
    (K : J → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (C : J → Matrix T S ℂ) (Q : J → SyndromeFlips v)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1) :
    (∑ j, ‖oneBadCoefficient v i (K j) (Q j)‖ ^ 2 • ((C j)ᴴ * C j)) ≤ 1 := by
  let E (j : J) := (C j)ᴴ * C j
  let D (b : Fin 3 → Bool) (j : J) := ∑ y, ‖(K j * coordinateEncoder v) y b‖ ^ 2
  have hColumn (b : Fin 3 → Bool) : (∑ j, D b j • E j) ≤ (1 : Matrix S S ℂ) := by
    have h := jointKraus_partial_mass_bound (fun y => coordinateEncoder v y b)
      (coordinateEncoder_column_weight v b) K C hJoint
    exact h
  have hSum : (∑ b : Fin 3 → Bool, ∑ j, D b j • E j) ≤ ∑ _ : Fin 3 → Bool, (1 : Matrix S S ℂ) :=
    Finset.sum_le_sum fun b _ => hColumn b
  have hMean : ((1 : ℝ) / 8) • (∑ b : Fin 3 → Bool, ∑ j, D b j • E j) ≤ (1 : Matrix S S ℂ) := by
    have he : ((1 : ℝ) / 8) • (∑ _ : Fin 3 → Bool, (1 : Matrix S S ℂ)) = (1 : Matrix S S ℂ) := by
      ext a b
      simp only [Matrix.smul_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Matrix.one_apply]
      by_cases hab : a = b <;> norm_num [hab, Complex.real_smul]
    apply Matrix.le_iff.mpr
    rw [← he, ← smul_sub]
    exact (Matrix.le_iff.mp hSum).smul (by norm_num)
  have hDistribute : ((1 : ℝ) / 8) • (∑ b : Fin 3 → Bool, ∑ j, D b j • E j) =
      ∑ j, ((∑ b : Fin 3 → Bool, D b j) / 8) • E j := by
    rw [Finset.sum_comm, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    ring
  rw [hDistribute] at hMean
  refine (Finset.sum_le_sum (fun j _ => ?_)).trans hMean
  apply Matrix.le_iff.mpr
  rw [← sub_smul]
  exact (Matrix.posSemidef_conjTranspose_mul_self (C j)).smul
    (sub_nonneg.mpr (oneBadCoefficient_sq_le v i (K j) (Q j)))

/-- Each individual branch weight lies in the unit interval when its local Kraus
operator is contractive, with no normalization by a syndrome outcome probability. -/
theorem oneBadCoefficient_sq_unit (v : ℕ) (i : Fin 14)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ) (Q : SyndromeFlips v)
    (hK : Kᴴ * K ≤ 1) : ‖oneBadCoefficient v i K Q‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _, (oneBadCoefficient_sq_le v i K Q).trans ?_⟩
  have hFamily : (∑ _ : Unit, Kᴴ * K) ≤ 1 := by simpa using hK
  have hColumn (b : Fin 3 → Bool) : (∑ y, ‖(K * coordinateEncoder v) y b‖ ^ 2) ≤ 1 := by
    have h := kraus_Born_contract (fun _ : Unit => K) hFamily (fun y => coordinateEncoder v y b)
    rw [coordinateEncoder_column_weight] at h
    simpa only [Fintype.sum_unique, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
  apply (div_le_iff₀ (show (0 : ℝ) < 8 by norm_num)).mpr
  calc
    _ ≤ ∑ _ : Fin 3 → Bool, (1 : ℝ) := Finset.sum_le_sum (fun b _ => hColumn b)
    _ = _ := by norm_num

/-- The complete native syndrome branch is the subnormalized honest reconstructed
density times the squared one-bad coefficient, including arbitrary reference entries. -/
theorem acceptedSyndromeDensity_ratio {Ref : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (a b : CoordinateTriple v) (r s : Ref) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let A out t := ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
      extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
      coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) out t
    let B out t := referenceSyndromeAmplitude v π k q raw *
      coordinatePauli R (encodeTrapCoordinate v ψ) out t
    A a r * star (A b s) = (↑(‖oneBadCoefficient v i K Q‖ ^ 2) : ℂ) * (B a r * star (B b s)) := by
  dsimp only
  let Q := unpermuteSyndromeFlips π q
  let R := reconstructedTriple i Q
  let A (out : CoordinateTriple v) (t : Ref) := ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
    extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
    coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) out t
  let B (out : CoordinateTriple v) (t : Ref) := referenceSyndromeAmplitude v π k q raw *
    coordinatePauli R (encodeTrapCoordinate v ψ) out t
  have ha (out : CoordinateTriple v) (t : Ref) : A out t = oneBadCoefficient v i K Q * B out t := by
    unfold A
    rw [acceptedSyndromeOperator v π i k q raw h K ψ out t]
    change (if compatibleSyndromes i R Q then _ * B out t else 0) = _
    unfold oneBadCoefficient
    dsimp only
    by_cases hR : compatibleSyndromes i (reconstructedTriple i Q) Q
    · have h' : compatibleSyndromes i R Q := hR
      rw [if_pos h', if_pos hR]
    · have h' : ¬compatibleSyndromes i R Q := hR
      rw [if_neg h', if_neg hR, zero_mul]
  let c := oneBadCoefficient v i K Q
  change A a r * star (A b s) = (↑(‖c‖ ^ 2) : ℂ) * (B a r * star (B b s))
  have hc : (↑(‖c‖ ^ 2) : ℂ) = c * star c := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj c).symm
  rw [ha, ha, star_mul, hc]
  change (c * B a r) * (star (B b s) * star c) = (c * star c) * (B a r * star (B b s))
  ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDecoderReduction


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.TriorthogonalCCZ

open TrapCode PauliBinary
open scoped Matrix Classical

/-- The reconstructed Pauli in the actual ciphertext coordinates of the outer blocks.
Its definition does not use the common trap permutation or any pad key. -/
def reconstructedDecoderInput {ι : Type*} (i : Fin 14)
    (q : SyndromeRegisters (Pad ι)) : Fin 3 → Fin 14 → Pad ι :=
  fun r j => if j = i then ⟨(q.1 r (selectedZ i)).x, (q.2 r (selectedX i)).z⟩ else ⟨0,0⟩

/-- The incoming reconstructed ciphertext Pauli agrees with the canonical syndrome
reconstruction after reordering the physical wires. -/
theorem reconstructedDecoderInput_at {v : ℕ} (i : Fin 14) (π : Equiv.Perm (Positions v))
    (q : SyndromeRegisters (Pad (Positions v))) (r : Fin 3) :
    (reconstructedDecoderInput i q r i).x =
      (reconstructedTriple i (unpermuteSyndromeFlips π q)).1 r ∘ π.symm ∧
    (reconstructedDecoderInput i q r i).z =
      (reconstructedTriple i (unpermuteSyndromeFlips π q)).2 r ∘ π.symm := by
  have h := reconstructedPhysicalKeys i π q r
  simpa only [reconstructedDecoderInput, if_pos rfl] using ⟨h.1.symm, h.2.symm⟩

/-- Incoming packet fault on the data control of the j-th decoder Hadamard Bell pair. -/
def decoderBellDataFault {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι) (j : Fin 11) : Pad ι :=
  let w := decoderHadamardWire j
  decodePacketPads (p w.1) w.2

/-- The effective fixed Pauli history at both measured endpoints of the literal decoder.
The propagated contribution on the Z target is the data-control packet's X mask. -/
def decoderEffectiveFaults {ι : Type*} (p : Fin 3 → Fin 14 → Pad ι)
    (history : Fin 11 → Pad ι × Pad ι) : Fin 11 → Pad ι × Pad ι :=
  fun j => let R := decoderBellDataFault p j
    (addPhysicalPads (history j).1 R, addPhysicalPads (history j).2 ⟨R.x, 0⟩)

/-- The 22 effective low-weight tests for a native decoder following the one-bad branch. -/
def effectiveDecoderLowWeight (v : ℕ) (i : Fin 14) (q : SyndromeRegisters (Pad (Positions v)))
    (history : Fin 11 → Pad (Positions v) × Pad (Positions v)) : Prop :=
  ∀ j, let e := decoderEffectiveFaults (reconstructedDecoderInput i q) history j
    (MeasurementBasis.x.flipSupport e.1).card < 3 ^ v ∧
      (MeasurementBasis.z.flipSupport e.2).card < 3 ^ v

private abbrev cvqcPrivate12_DecoderPadCoordinates (v : ℕ) := (Report v × Report v) × (Report v × Report v)

private def cvqcPrivate12_decoderBellPads (v : ℕ) (C : Fin 11 → cvqcPrivate12_DecoderPadCoordinates v) :
    Fin 11 → Pad (Positions v) × Pad (Positions v) :=
  fun j => (padComponents _ (C j).1, padComponents _ (C j).2)

/-- Subnormalized accepted output density of the decoder's Bell layer at a complete raw
record. All eleven fresh output endpoints and every unmeasured register can be carried in
the arbitrary reference. The Pauli history is exactly the effective Section 10 history. -/
theorem decoderEffectiveBell_normalForm {Ref : Type*} (v : ℕ) (i : Fin 14)
    (π : Equiv.Perm (Positions v)) (q : SyndromeRegisters (Pad (Positions v)))
    (history : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (ψ : (Fin 11 → BellLabel) → Ref → ℂ) (raw : Fin 11 → BellRecord v)
    (b : Fin 11 → BellLabel) (r s : Ref) (hLow : effectiveDecoderLowWeight v i q history) :
    let E j := (decoderEffectiveFaults (reconstructedDecoderInput i q) history j).1
    let F j := (decoderEffectiveFaults (reconstructedDecoderInput i q) history j).2
    (∑ C : Fin 11 → cvqcPrivate12_DecoderPadCoordinates v,
      let p j := (cvqcPrivate12_decoderBellPads v C j).1
      let q j := (cvqcPrivate12_decoderBellPads v C j).2
      let A := attackedBellPairs v 11 π p q E F ψ raw
      if decodeBellPairs v 11 π p q raw = some b then A r * star (A s) else 0) =
    if bellPairHistoryPasses v 11 π E F then
      ∑ C : Fin 11 → cvqcPrivate12_DecoderPadCoordinates v,
        let p j := (cvqcPrivate12_decoderBellPads v C j).1
        let q j := (cvqcPrivate12_decoderBellPads v C j).2
        let H := measureRawPairs v 11 (encodeBellPairs v 11 π p q ψ) raw
        if decodeBellPairs v 11 π p q raw = some b then H r * star (H s) else 0
    else 0 :=
  sumAttackedBellPairs_rawDensity v 11 π _ _ ψ raw b r s
    (fun j => (hLow j).1) (fun j => (hLow j).2)

/-- One-bad syndrome equality composed with any subsequent linear decoder suffix.
The suffix may retain the complete transcript, erase unused keys, and include terminal
conjugation by the ciphertext-level operator. The scalar is still exactly the native
one-bad coefficient, so it introduces no dependence on the subsequent keys or records. -/
theorem acceptedSyndrome_thenDecoder {Ref Out : Type*} (v : ℕ)
    (π : Equiv.Perm (Positions v)) (i : Fin 14) (k q : SyndromeRegisters (Pad (Positions v)))
    (raw : SyndromeRegisters (Report v)) (h : zeroSyndromeAccepted v π k raw)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ)
    (decoder : Matrix (CoordinateTriple v × Ref) (CoordinateTriple v × Ref) ℂ →ₗ[ℂ] Matrix Out Out ℂ) :
    let Q := unpermuteSyndromeFlips π q
    let R := reconstructedTriple i Q
    let A (u : CoordinateTriple v × Ref) :=
      ∑ j : FlatCoordinateFrame v, localPauliCoefficient v K j *
        extractedSyndromeAmplitude v π i (localPauliLabel v j) k q raw *
        coordinatePauli (localPauliLabel v j) (encodeTrapCoordinate v ψ) u.1 u.2
    let H (u : CoordinateTriple v × Ref) :=
      referenceSyndromeAmplitude v π k q raw * coordinatePauli R (encodeTrapCoordinate v ψ) u.1 u.2
    decoder (Matrix.vecMulVec A (star A)) =
      (↑(‖oneBadCoefficient v i K Q‖ ^ 2) : ℂ) • decoder (Matrix.vecMulVec H (star H)) := by
  dsimp only
  rw [← map_smul]
  apply congrArg decoder
  ext ⟨a,r⟩ ⟨b,s⟩
  exact acceptedSyndromeDensity_ratio v π i k q raw h K ψ a b r s


/-- All unmeasured physical ciphertext locations can use the same terminal register
index; fresh decoder outputs occupy the positions of the Hadamard inputs. -/
abbrev DecoderPositions (ι : Type*) := (Fin 3 × Fin 14) × ι

/-- The fixed Pauli carried to the end of the decoder from the reconstructed syndrome.
The input dependence is exactly the public bad coordinate and fixed syndrome Pauli. -/
def decoderTerminalPad {ι : Type*} (i : Fin 14) (q : SyndromeRegisters (Pad ι)) :
    Pad (DecoderPositions ι) :=
  let R := propagatedDecoderOutputs (reconstructedDecoderInput i q)
  ⟨fun w => (R w.1.1 w.1.2).x w.2, fun w => (R w.1.1 w.1.2).z w.2⟩

/-- Matrix of the decoder's terminal physical Pauli, with the fresh endpoints unchanged. -/
noncomputable def decoderTerminalPauli {ι : Type*} [Fintype ι] (i : Fin 14) (q : SyndromeRegisters (Pad ι)) :
    Matrix (BinaryWord (DecoderPositions ι)) (BinaryWord (DecoderPositions ι)) ℂ :=
  let R := decoderTerminalPad i q
  Matrix.of fun a b => if b = a + R.x then sign (R.z ⬝ᵥ b) else 0

/-- The terminal residual from the reconstructed Pauli is unitary. -/
theorem decoderTerminalPauli_mul_adjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : Fin 14) (q : SyndromeRegisters (Pad ι)) :
    decoderTerminalPauli i q * (decoderTerminalPauli i q)ᴴ = 1 := by
  let R := decoderTerminalPad i q
  have hS (w : BinaryWord (DecoderPositions ι)) : sign (R.z ⬝ᵥ w) * star (sign (R.z ⬝ᵥ w)) = 1 := by
    by_cases h : R.z ⬝ᵥ w = 0 <;> simp [sign, h]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, decoderTerminalPauli, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_zero]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    calc
      _ = ∑ w : BinaryWord (DecoderPositions ι), if w = a + (decoderTerminalPad i q).x then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hw : w = a + (decoderTerminalPad i q).x
        · simp only [if_pos hw]
          exact hS w
        · simp only [if_neg hw, zero_mul]
      _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases ha : w = a + (decoderTerminalPad i q).x
    · have hb : w ≠ b + (decoderTerminalPad i q).x := fun h' => h (add_right_cancel (ha.symm.trans h'))
      simp only [if_pos ha, if_neg hb, mul_zero]
    · simp only [if_neg ha, zero_mul]

open scoped Kronecker in
/-- Folding the fixed terminal Pauli into the ciphertext-level residual map preserves
its mass on the maximally mixed live ciphertext register and arbitrary auxiliary reference. -/
theorem terminalDecoderResidual_referenceMass {ι S B : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Fintype B] (i : Fin 14) (q : SyndromeRegisters (Pad ι))
    (G : Matrix B (BinaryWord (DecoderPositions ι) × S) ℂ) (Ω : Matrix S S ℂ) (c : ℂ) :
    let P := decoderTerminalPauli i q
    let ρ := c • (((1 : Matrix (BinaryWord (DecoderPositions ι)) (BinaryWord (DecoderPositions ι)) ℂ)) ⊗ₖ Ω)
    refMass ρ (G * (P ⊗ₖ (1 : Matrix S S ℂ))) = refMass ρ G := by
  dsimp only
  let P := decoderTerminalPauli i q
  let E : Matrix S S ℂ := 1
  let ρ := c • (((1 : Matrix (BinaryWord (DecoderPositions ι)) (BinaryWord (DecoderPositions ι)) ℂ)) ⊗ₖ Ω)
  have hP : (P ⊗ₖ E) * ρ * (P ⊗ₖ E)ᴴ = ρ := by
    dsimp only [ρ]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul, P, E, decoderTerminalPauli_mul_adjoint]
  change refMass ρ (G * (P ⊗ₖ E)) = refMass ρ G
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have he : (G * (P ⊗ₖ E)) * ρ * ((P ⊗ₖ E)ᴴ * Gᴴ) = G * ρ * Gᴴ := by
    calc
      _ = G * ((P ⊗ₖ E) * ρ * (P ⊗ₖ E)ᴴ) * Gᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hP]
  rw [he]


abbrev DecoderDataKeys (ι : Type*) := (Fin 3 × Fin 14) → Pad (Fin 3 × ι)
abbrev DecoderEndpointKeys (ι : Type*) := Fin 11 → Pad (Fin 3 × ι)

/-- All pad variables used by the CNOT decoder and the eleven fresh Hadamard states. -/
abbrev DecoderKeys (ι : Type*) :=
  (DecoderDataKeys ι × DecoderEndpointKeys ι) × DecoderEndpointKeys ι

/-- Split the actual input key table into the complete final live table and
the two consumed pads for each prescribed Bell measurement. -/
noncomputable def splitDecoderKeys {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → BellLabel) :
    DecoderKeys ι ≃ DecoderDataKeys ι × (Fin 11 → Pad (Fin 3 × ι) × Pad (Fin 3 × ι)) :=
  ((decoderKeyTableEquiv π t).prodCongr (Equiv.refl (DecoderEndpointKeys ι))).trans
    ((Equiv.prodAssoc (DecoderDataKeys ι) (DecoderEndpointKeys ι) (DecoderEndpointKeys ι)).trans
      ((Equiv.refl (DecoderDataKeys ι)).prodCongr
        (Equiv.arrowProdEquivProdArrow (Fin 11) (fun _ => Pad (Fin 3 × ι)) (fun _ => Pad (Fin 3 × ι))).symm))

/-- The complete decoder rekeying, translated back into the original key table.
It acts only on consumed pads and retains the original public raw transcript. -/
noncomputable def decoderHistoryRekey {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → BellLabel) (e f : Fin 11 → Pad (Fin 3 × ι)) : Equiv.Perm (DecoderKeys ι) :=
  (splitDecoderKeys π t).trans (((Equiv.refl (DecoderDataKeys ι)).prodCongr (rekeyBellPairTable e f)).trans
    (splitDecoderKeys π t).symm)

/-- Fixed effective history rekeying keeps every final live pad, including all fresh
output endpoints. The measured two-pad table is permuted independently of it. -/
theorem decoderHistoryRekey_preservesLive {ι : Type*} (π : Equiv.Perm (Fin 3 × ι))
    (t : Fin 11 → BellLabel) (e f : Fin 11 → Pad (Fin 3 × ι)) (K : DecoderKeys ι) :
    splitDecoderKeys π t (decoderHistoryRekey π t e f K) =
      ((splitDecoderKeys π t K).1, rekeyBellPairTable e f (splitDecoderKeys π t K).2) := by
  unfold decoderHistoryRekey
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply]
  rfl

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZDecoderJointBudget


set_option autoImplicit false
set_option maxRecDepth 1800
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open PauliBinary TrapCode
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private theorem cvqcPrivate13_weightedRefMass_le {A B J : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]
    (ρ : Matrix A A ℂ) (hρ : ρ.PosSemidef) (C : J → Matrix B A ℂ) (w : J → ℝ)
    (h : (∑ j, w j • ((C j)ᴴ * C j)) ≤ 1) :
    (∑ j, w j * refMass ρ (C j)) ≤ ρ.trace.re := by
  have hp := physicalCrossTerm_self_nonneg (1 - ∑ j, w j • ((C j)ᴴ * C j))
    ρ (Matrix.le_iff.mp h) hρ (1 : Matrix A A ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul,
    Matrix.trace_sub, Complex.sub_re] at hp
  refine (le_of_sub_nonneg hp).trans_eq' ?_
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, Complex.smul_re, smul_eq_mul, refMass]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.trace_mul_cycle (C j)ᴴ (C j) ρ, Matrix.trace_mul_cycle ρ (C j)ᴴ (C j)]

/-- The joint accepted one-bad branches retain their ciphertext reference budget
after the reconstructed Pauli is propagated through the actual decoder and
absorbed into its potentially report-dependent final residual. -/
theorem oneBadDecoder_joint_referenceBudget {S B J : Type*}
    [Fintype S] [DecidableEq S] [Fintype B] [Fintype J]
    (v : ℕ) (i : Fin 14) (π : Equiv.Perm (Positions v))
    (mods : J → SyndromeRegisters (Pad (Positions v)))
    (K : J → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (C : J → Matrix B (BinaryWord (DecoderPositions (Positions v)) × S) ℂ)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef) (s : ℝ) (hs : 0 ≤ s)
    (hJoint : (∑ j, ((K j)ᴴ * K j) ⊗ₖ ((C j)ᴴ * C j)) ≤ 1) :
    let ρ := (s : ℂ) • (((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
      (BinaryWord (DecoderPositions (Positions v))) ℂ)) ⊗ₖ Ω)
    let q j := ‖oneBadCoefficient v i (K j) (unpermuteSyndromeFlips π (mods j))‖ ^ 2
    (∑ j, q j * refMass ρ
      (C j * (decoderTerminalPauli i (mods j) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ ρ.trace.re := by
  let ρ := (s : ℂ) • (((1 : Matrix (BinaryWord (DecoderPositions (Positions v)))
    (BinaryWord (DecoderPositions (Positions v))) ℂ)) ⊗ₖ Ω)
  let w j := ‖oneBadCoefficient v i (K j) (unpermuteSyndromeFlips π (mods j))‖ ^ 2
  change (∑ j, w j * refMass ρ
    (C j * (decoderTerminalPauli i (mods j) ⊗ₖ (1 : Matrix S S ℂ)))) ≤ ρ.trace.re
  have hρ : ρ.PosSemidef := by
    exact (Matrix.PosSemidef.one.kronecker hΩ).smul (by exact_mod_cast hs)
  have hb := oneBadCoefficient_joint_budget v i K C (fun j => unpermuteSyndromeFlips π (mods j)) hJoint
  have hP (j : J) : refMass ρ (C j * (decoderTerminalPauli i (mods j) ⊗ₖ (1 : Matrix S S ℂ))) =
      refMass ρ (C j) :=
    terminalDecoderResidual_referenceMass i (mods j) (C j) Ω s
  simp only [hP]
  exact cvqcPrivate13_weightedRefMass_le ρ hρ C w hb

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZUsePlaintextBudget


set_option autoImplicit false

namespace QSampVerif.CCZInjection

open QAlgorithms
open scoped Matrix MatrixOrder ComplexOrder Classical

/-- Accepted local instrument families on disjoint coordinates give a joint
trace-nonincreasing instrument even when their inputs are entangled. -/
theorem tensorCopyKraus_accepted_budget {I K D : Type*}
    [Fintype I] [Fintype K] [Fintype D] [DecidableEq D]
    (family : I → K → Matrix D D ℂ)
    (hFamily : ∀ i, (∑ j, (family i j)ᴴ * family i j) ≤ 1) :
    (∑ j, (tensorCopyKraus family j)ᴴ * tensorCopyKraus family j) ≤ 1 := by
  classical
  have hExtra (i : I) : ∃ X : Matrix D D ℂ,
      1 - ∑ j, (family i j)ᴴ * family i j = Xᴴ * X := by
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.le_iff.mp (hFamily i)).nonneg
  choose X hX using hExtra
  let full (i : I) : Option K → Matrix D D ℂ := fun j => j.elim (X i) (family i)
  have hFull (i : I) : IsKrausFamily (full i) := by
    unfold IsKrausFamily
    rw [Fintype.sum_option]
    change (X i)ᴴ * X i + (∑ j, (family i j)ᴴ * family i j) = 1
    rw [← hX, sub_add_cancel]
  have hTotal := tensorCopyKraus_normalized full hFull
  unfold IsKrausFamily at hTotal
  let e : (I → K) ↪ (I → Option K) := ⟨fun j i => some (j i), by
    intro a b h
    funext i
    exact Option.some.inj (congrFun h i)⟩
  let S := (Finset.univ : Finset (I → K)).map e
  let G (j : I → Option K) := (tensorCopyKraus full j)ᴴ * tensorCopyKraus full j
  have hS : (∑ j ∈ S, G j) = ∑ j, (tensorCopyKraus family j)ᴴ * tensorCopyKraus family j := by
    rw [Finset.sum_map]
    rfl
  rw [← hS, Matrix.le_iff, ← hTotal,
    ← Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
  exact Matrix.posSemidef_sum _ (fun j _ => Matrix.posSemidef_conjTranspose_mul_self _)

/-- Moving an ideal unitary to the input of every accepted branch preserves
exactly the same joint trace-nonincreasing budget. -/
theorem postUnitary_accepted_budget {K D : Type*} [Fintype K] [Fintype D] [DecidableEq D]
    (family : K → Matrix D D ℂ) (U : Matrix D D ℂ) (hU : Uᴴ * U = 1)
    (hFamily : (∑ j, (family j)ᴴ * family j) ≤ 1) :
    (∑ j, (family j * U)ᴴ * (family j * U)) ≤ 1 := by
  have hPSD := (Matrix.le_iff.mp hFamily).conjTranspose_mul_mul_same U
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU] at hPSD
  apply Matrix.le_iff.mpr
  convert hPSD using 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Prepare independent normalized auxiliary inputs, retain accepted local
instrument branches, and move each ideal inverse to its input. The resulting
coordinatewise post-injection faults still form a joint plaintext instrument. -/
theorem contractUseBranches_postUnitary_budget {I K M D : Type*} [Fintype I] [Fintype K]
    [Fintype M] [Fintype D] [DecidableEq D]
    (family : I → K → Matrix D (M × D) ℂ) (φ : I → M → ℂ)
    (U : I → Matrix D D ℂ)
    (hφ : ∀ i, (∑ m, star (φ i m) * φ i m) = 1)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hFamily : ∀ i, (∑ j, (family i j)ᴴ * family i j) ≤ 1) :
    let post (i : I) (j : K) := contractUseBranch (family i j) (φ i) * U i
    (∑ j, (tensorCopyKraus post j)ᴴ * tensorCopyKraus post j) ≤ 1 := by
  dsimp only
  apply tensorCopyKraus_accepted_budget
  intro i
  apply postUnitary_accepted_budget _ (U i) (hU i)
  have h := contractUseBranch_budget (family i) (φ i) (hφ i) (by
    convert hFamily i using 1
    ext x y
    by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy])
  convert h using 1
  ext x y
  by_cases hxy : x = y <;> simp [Matrix.one_apply, hxy]

/-- Refining each earlier plaintext instrument outcome by a conditional
accepted instrument preserves the full joint effect bound. -/
theorem acceptedInstrument_comp_budget {I A B C : Type*}
    [Fintype I] [Finite A] [Fintype B] [Fintype C] [DecidableEq B]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (earlier : I → Matrix B A ℂ) (later : ∀ i, J i → Matrix C B ℂ)
    (hLater : ∀ i, (∑ j, (later i j)ᴴ * later i j) ≤ 1) :
    (∑ i, ∑ j, (later i j * earlier i)ᴴ * (later i j * earlier i)) ≤
      ∑ i, (earlier i)ᴴ * earlier i := by
  apply Matrix.le_iff.mpr
  rw [← Finset.sum_sub_distrib]
  apply Matrix.posSemidef_sum
  intro i _
  have h := (Matrix.le_iff.mp (hLater i)).conjTranspose_mul_mul_same (earlier i)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul] at h
  convert h using 2
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end QSampVerif.CCZInjection

end


