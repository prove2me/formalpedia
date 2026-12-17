-- Prove2me | Definitions.hex_23.hex_28.Def_CVQC_GraphState_0ae491a5fc
-- name    : CVQC_GraphState_0ae491a5fc
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:00:07.980355+00:00
-- url     : https://prove2.me/theorems/2328b6da-8fdc-56d6-84a3-a9403177b5fe
-- title:
--   MBQC Clipped Replay
-- statement:
--   - **MBQC Clipped Replay.** Appending any literal prover reply at the horizontal edge leaves its published command and pre-edge key fixed. The same clipped bit used by the native Pauli branch drives the exact successor key and trap check.
--   - **MBQC Interleaved Replay.** The same scalar phase on both sides leaves a native cross term unchanged.
--   - **MBQC Measured Chart.** Interpret the one measured binary Pauli coordinate as the verifier's bit.
--   - **MBQC Reconstructed Key.** Original private opening for one horizontal response, with the consumed input keys separate from the mask and clipped raw bit.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCClippedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCClippedReplay.lean), [Lem_QSampVerif_NativeMBQCInterleavedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCInterleavedReplay.lean), [Lem_QSampVerif_NativeMBQCMeasuredChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCMeasuredChart.lean), [Lem_QSampVerif_NativeMBQCReconstructedKey](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCReconstructedKey.lean), [Lem_QSampVerif_MBQCTrapPauliFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapPauliFactor.lean), [Lem_QSampVerif_NativeMBQCOriginalHorizontalTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalHorizontalTwirl.lean), [Lem_QSampVerif_MBQCTrapPauliChronology](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapPauliChronology.lean), [Lem_QSampVerif_NativeMBQCLiteralHorizontalAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCLiteralHorizontalAverage.lean), [Lem_QSampVerif_NativeMBQCReferenceInterleave](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCReferenceInterleave.lean), [Lem_QSampVerif_NativeMBQCUndoReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCUndoReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCClippedReplay.lean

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

import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCClippedReplay


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord

private theorem cvqcPrivate1_nativeMBQCRawWord_eq {n : ℕ} (s : RoundStep n) (y : Qubits n) :
    s.outW.map y = List.ofFn (fun i : Fin s.outW.length => y s.outW[i]) := by
  change s.outW.map y = List.ofFn (y ∘ s.outW.get)
  rw [← List.map_ofFn, show List.ofFn s.outW.get = s.outW from List.ofFn_getElem]

/-- Appending any literal prover reply at the horizontal edge leaves its
published command and pre-edge key fixed. The same clipped bit used by
the native Pauli branch drives the exact successor key and trap check. -/
theorem mbqcReplay_append_nativeHorizontal {n : ℕ} (s : RoundStep n) (L : MBQCCopyLayout)
    (choice : MBQCCopyChoice) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (history : Transcript) (row c : ℕ) (hr : row < L.rows)
    (hHistory : history.length = L.firstRound + brickworkHorizontalRound L.rows row c)
    (y : Qubits n) :
    let before := L.replay choice keys mask V x history
    let msg := List.ofFn (phaseBits (before.horizontalMessage row c))
    let raw := s.outW.map y
    let after := L.replay choice keys mask V x (history ++ [(msg,raw)])
    let result := mbqcHorizontalResult (choice.mode row c) (before.horizontalKey row c)
      (before.initial row (c+1)) (before.mask row c) (after.report row c)
    List.ofFn (phaseBits (after.horizontalMessage row c)) = msg ∧
    ((after.report row c).toNat : ZMod 2) = (nativeMBQCReportCopy s (V.msgBound x) y).1 0 ∧
    after.enteringKey row (c+1) = result.1 ∧
    (mbqcHorizontalResult (choice.mode row c) (after.horizontalKey row c)
      (after.initial row (c+1)) (after.mask row c) (after.report row c)).2 = result.2 := by
  intro before msg raw after result
  let full := history ++ [(msg,raw)]
  have hTake : full.take (L.firstRound + brickworkHorizontalRound L.rows row c) = history := by
    rw [← hHistory]
    simp [full]
  have hPast (r : ℕ) (hR : r < L.rows) (j : ℕ) (hj : j < c) :
      L.firstRound + brickworkHorizontalRound L.rows r j <
        L.firstRound + brickworkHorizontalRound L.rows row c := by
    have hRound := brickworkHorizontalRound_before hR hj
    unfold brickworkHorizontalRound at *
    omega
  have hKey : after.horizontalKey row c = before.horizontalKey row c := by
    have h := L.horizontalKey_take choice keys mask V x full _ row c hr hPast
    rw [hTake] at h
    exact h.symm
  have hCmd : List.ofFn (phaseBits (after.horizontalMessage row c)) = msg := by
    have h := L.horizontalMessage_take_round choice keys mask V x full row c hr
    change (L.replay choice keys mask V x (full.take _)).horizontalMessage row c =
      (L.replay choice keys mask V x full).horizontalMessage row c at h
    rw [hTake] at h
    exact congrArg (fun t => List.ofFn (phaseBits t)) h.symm
  refine ⟨hCmd,?_,?_,?_⟩
  · have hRead : after.report row c = ((raw.take (V.msgBound x)).getD 0 false) := by
      change ((((history ++ [(msg,raw)]).getD _ ([],[])).2.take _).getD 0 false) = _
      rw [← hHistory,List.getD_append_right _ _ _ _ (le_refl _),Nat.sub_self]
      rfl
    change ((after.report row c).toNat : ZMod 2) = _
    rw [hRead]
    change Nat.cast (((s.outW.map y).take (V.msgBound x)).getD 0 false).toNat = _
    rw [cvqcPrivate1_nativeMBQCRawWord_eq]
    rfl
  · rw [MBQCCopyReplay.enteringKey_horizontal,hKey]
    rfl
  · rw [hKey]
    rfl

private theorem cvqcPrivate1_decodedTeleportBit_add_raw (b m : Bool) :
    decodedTeleportBit b (m.toNat : ZMod 2) = (b.toNat : ZMod 2) + (m.toNat : ZMod 2) := by
  revert b m
  decide

/-- The exact original-key reindexing uses the published command of this
edge, the successor key in the actual verifier log, and the clipped
decoded report recorded by that edge. -/
theorem mbqcReplay_append_nativeMeasuredKey {n : ℕ} (s : RoundStep n) (L : MBQCCopyLayout)
    (choice : MBQCCopyChoice) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (history : Transcript) (row c : ℕ) (hr : row < L.rows)
    (hHistory : history.length = L.firstRound + brickworkHorizontalRound L.rows row c) (y : Qubits n) :
    let before := L.replay choice keys mask V x history
    let msg := List.ofFn (phaseBits (before.horizontalMessage row c))
    let raw := s.outW.map y
    let after := L.replay choice keys mask V x (history ++ [(msg,raw)])
    let left := before.horizontalKey row c
    let right := before.initial row (c+1)
    let r : ZMod 2 := (before.mask row c).toNat
    let opening := mbqcMeasuredKeyEquiv (choice.mode row c).angle choice.isReal
      (((left.1,left.2,right.1,right.2),r),after.report row c)
    opening.2.2.2.2.1 = before.horizontalMessage row c ∧
    (opening.2.2.1,opening.2.2.2.1) = after.enteringKey row (c+1) ∧
    opening.2.2.2.2.2 = (nativeMBQCReportCopy s (V.msgBound x) y).1 0 + r := by
  intro before msg raw after left right r opening
  have h := mbqcReplay_append_nativeHorizontal s L choice keys mask V x history row c hr hHistory y
  dsimp only at h
  refine ⟨rfl,?_,?_⟩
  · rw [h.2.2.1]
    dsimp only [opening,before,msg,raw,after,left,right,r]
    cases hChoice : choice <;> rfl
  · change decodedTeleportBit (after.report row c) r = _
    rw [show r = (before.mask row c).toNat from rfl,cvqcPrivate1_decodedTeleportBit_add_raw]
    rw [h.2.1]


end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCInterleavedReplay


set_option autoImplicit false
set_option maxHeartbeats 900000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

/-- The same scalar phase on both sides leaves a native cross term unchanged. -/
theorem nativeMBQCCross_of_common_phase {A B C : Type*} [Fintype A] [Fintype B]
    (M N : Matrix C B ℂ) (ρ : Matrix A A ℂ) (X Y : Matrix B A ℂ) (phase : ℂ)
    (hPhase : ‖phase‖ = 1) (h : X = phase • Y) :
    (M * X) * ρ * (N * X)ᴴ = (M * Y) * ρ * (N * Y)ᴴ := by
  have hUnit : star phase * phase = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hPhase,one_pow,Complex.ofReal_one]
  rw [h]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_smul,smul_smul,hUnit,one_smul]

private theorem cvqcPrivate2_controlledZ_square : controlled pauliZ * controlled pauliZ =
    (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled,pauliZ,Matrix.mul_apply,Fintype.sum_prod_type]

/-- For arbitrary physical cross-side operators, an unmeasured CZ can
be pulled into the plaintext while the verifier updates the two pads.
The inverse ciphertext CZ is retained in the physical attack operator. -/
theorem nativeMBQCCZ_replay_cross {R B : Type*} [Fintype R] [DecidableEq R]
    (M N : Matrix B ((Bool × Bool) × R) ℂ) (ρ : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ)
    (left right : MBQCPadWord.Key) (rest : Matrix R R ℂ) :
    let key := mbqcCZKeys left right
    let U := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
    let old := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest
    let new := (padXT key.1.1 key.1.2 ⊗ₖ padXT key.2.1 key.2.2) ⊗ₖ rest
    (M * old) * ρ * (N * old)ᴴ = (M * U * new * U) * ρ * (N * U * new * U)ᴴ := by
  intro key U old new
  have hU : U * U = 1 := by
    dsimp only [U]
    rw [← Matrix.mul_kronecker_mul,cvqcPrivate2_controlledZ_square,Matrix.one_mul,Matrix.one_kronecker_one]
  obtain ⟨c,hc,hT⟩ := encryptedVerticalCZ_transport left.1 right.1 left.2 right.2 rest
  change U * old = c • (new * U) at hT
  have hOld : old = c • (U * new * U) := by
    calc
      old = U * (U * old) := by rw [← Matrix.mul_assoc,hU,Matrix.one_mul]
      _ = _ := by rw [hT,Matrix.mul_smul,Matrix.mul_assoc]
  rw [nativeMBQCCross_of_common_phase M N ρ old (U * new * U) c hc hOld]
  simp only [Matrix.mul_assoc]

private theorem cvqcPrivate2_gateT_undo_downgrade (τ : ZMod 4) :
    gateT ^ (-(τ.val : ZMod 8)).val * gateT ^ τ.val = (1 : Matrix Bool Bool ℂ) := by
  have h : ((τ.val : ZMod 8)).val = τ.val := ZMod.val_natCast_of_lt (τ.isLt.trans (by decide))
  calc
    _ = gateT ^ (-(τ.val : ZMod 8)).val * gateT ^ ((τ.val : ZMod 8)).val := by rw [h]
    _ = gateT ^ (-(τ.val : ZMod 8) + (τ.val : ZMod 8)).val := (gateT_pow_add _ _).symm
    _ = _ := by simp

/-- Removing the published terminal correction leaves the old pad,
up to the one common phase, from its binary replacement. -/
theorem nativeMBQCDowngrade_inverse (key : MBQCPadWord.Key) :
    let τ := downgradeCommand key.1 key.2
    ∃ c : ℂ, ‖c‖ = 1 ∧ padXT key.1 key.2 = c • (gateT ^ (-(τ.val : ZMod 8)).val *
      (pauliX ^ key.1.val * pauliZ ^ (downgradePhase key.1 key.2).val)) := by
  intro τ
  obtain ⟨c,hc,hT⟩ := padDowngrade key.1 key.2
  refine ⟨c,hc,?_⟩
  calc
    _ = gateT ^ (-(τ.val : ZMod 8)).val * (gateT ^ τ.val * padXT key.1 key.2) := by
      rw [← Matrix.mul_assoc,cvqcPrivate2_gateT_undo_downgrade,Matrix.one_mul]
    _ = _ := by rw [hT,Matrix.mul_smul]

/-- The original public downgrade correction changes only the pad.
An arbitrary physical response is composed with the inverse published
correction and both private ciphertext phases cancel in the cross term. -/
theorem nativeMBQCDowngrade_replay_cross {R B : Type*} [Fintype R]
    (M N : Matrix B (Bool × R) ℂ) (ρ : Matrix (Bool × R) (Bool × R) ℂ)
    (key : MBQCPadWord.Key) (rest : Matrix R R ℂ) :
    let τ := downgradeCommand key.1 key.2
    let U := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
    let old := padXT key.1 key.2 ⊗ₖ rest
    let new := (pauliX ^ key.1.val * pauliZ ^ (downgradePhase key.1 key.2).val) ⊗ₖ rest
    (M * old) * ρ * (N * old)ᴴ = (M * U * new) * ρ * (N * U * new)ᴴ := by
  intro τ U old new
  obtain ⟨c,hc,hLocal⟩ := nativeMBQCDowngrade_inverse key
  have hOld : old = c • (U * new) := by
    dsimp only [old,new,U]
    rw [hLocal,Matrix.smul_kronecker,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [nativeMBQCCross_of_common_phase M N ρ old (U * new) c hc hOld]
  simp only [Matrix.mul_assoc]

/-- The prescribed basis update on a horizontal edge. The displayed angle
is public so the inverse can be included in a raw-prefix-dependent attack. -/
def mbqcHorizontalKnownTransform (angle : ZMod 8) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ((hadamard * gateT ^ angle.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ

def mbqcHorizontalKnownUndo (angle : ZMod 8) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  controlled pauliZ * ((gateT ^ (-angle).val * hadamard) ⊗ₖ (1 : Matrix Bool Bool ℂ))

theorem mbqcHorizontalKnownUndo_mul (angle : ZMod 8) :
    mbqcHorizontalKnownUndo angle * mbqcHorizontalKnownTransform angle = 1 := by
  unfold mbqcHorizontalKnownUndo mbqcHorizontalKnownTransform
  rw [Matrix.mul_assoc,← Matrix.mul_assoc _ _ (controlled pauliZ),← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc hadamard hadamard (gateT ^ angle.val),
    hadamard_mul_self,Matrix.one_mul,← gateT_pow_add,neg_add_cancel,ZMod.val_zero,pow_zero,
    Matrix.one_kronecker_one,Matrix.one_mul,cvqcPrivate2_controlledZ_square]

private theorem cvqcPrivate2_horizontalKnownTransport (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) :
    let k := mbqcCZKeys left right
    let δ := mbqcHorizontalInstruction mode left right mask
    let P := measurementPauliPad (mask.toNat : ZMod 2) k.1.1 ⊗ₖ padXT k.2.1 k.2.2
    ∃ c : ℂ, ‖c‖ = 1 ∧
      mbqcHorizontalKnownTransform δ * (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) =
        c • (P * mbqcHorizontalKnownTransform mode.angle) := by
  intro k δ P
  obtain ⟨c,hc,hCZ⟩ := encryptedCZ_pad_order left.1 right.1 left.2 right.2
  obtain ⟨d,hd,hM⟩ := teleportInstruction_pad mode.angle k.1.2 k.1.1 (mask.toNat : ZMod 2)
  change controlled pauliZ * (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) =
    c • ((padXT k.1.1 k.1.2 ⊗ₖ padXT k.2.1 k.2.2) * controlled pauliZ) at hCZ
  have hLocal : (hadamard * gateT ^ δ.val) * padXT k.1.1 k.1.2 =
      d • (measurementPauliPad (mask.toNat : ZMod 2) k.1.1 * (hadamard * gateT ^ mode.angle.val)) := by
    simpa only [δ, mbqcHorizontalInstruction,measurementPauliPad,Matrix.mul_assoc] using hM
  refine ⟨c*d,by simp [hc,hd],?_⟩
  unfold mbqcHorizontalKnownTransform
  rw [Matrix.mul_assoc,hCZ,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    hLocal,Matrix.smul_kronecker,Matrix.smul_mul,smul_smul]
  change _ = (c*d) • (P * (((hadamard * gateT ^ mode.angle.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ))
  rw [← Matrix.mul_assoc P,← Matrix.mul_kronecker_mul,Matrix.mul_one]

/-- Transport the original horizontal pad through its published
instruction with the same phase for every spectator coordinate. -/
theorem nativeMBQCHorizontal_replay {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let key := mbqcCZKeys left right
    let V := mbqcHorizontalKnownUndo (mbqcHorizontalInstruction mode left right mask) ⊗ₖ (1 : Matrix R R ℂ)
    let U := mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)
    let old := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest
    let new := (measurementPauliPad (mask.toNat : ZMod 2) key.1.1 ⊗ₖ padXT key.2.1 key.2.2) ⊗ₖ rest
    ∃ c : ℂ, ‖c‖ = 1 ∧ old = c • (V * new * U) := by
  intro key V U old new
  let T := mbqcHorizontalKnownTransform (mbqcHorizontalInstruction mode left right mask) ⊗ₖ (1 : Matrix R R ℂ)
  have hV : V*T = 1 := by
    dsimp only [V,T]
    rw [← Matrix.mul_kronecker_mul,mbqcHorizontalKnownUndo_mul,Matrix.one_mul,Matrix.one_kronecker_one]
  obtain ⟨c,hc,hT⟩ := cvqcPrivate2_horizontalKnownTransport mode left right mask
  have hTrans : T*old = c • (new * U) := by
    dsimp only [T,old,new,U]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,hT,Matrix.smul_kronecker,
      ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hOld : old = c • (V * new * U) := calc
    _ = V*(T*old) := by rw [← Matrix.mul_assoc,hV,Matrix.one_mul]
    _ = _ := by rw [hTrans,Matrix.mul_smul, Matrix.mul_assoc]
  exact ⟨c,hc,hOld⟩

/-- A horizontal edge's actual pre-read ciphertext with X/T keys can be
reindexed as a measured Pauli and one surviving X/T key for arbitrary
faulty or entangled data and any next raw response operator. -/
theorem nativeMBQCHorizontal_replay_cross {R B : Type*} [Fintype R] [DecidableEq R]
    (M N : Matrix B ((Bool × Bool) × R) ℂ) (ρ : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ)
    (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let key := mbqcCZKeys left right
    let V := mbqcHorizontalKnownUndo (mbqcHorizontalInstruction mode left right mask) ⊗ₖ (1 : Matrix R R ℂ)
    let U := mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)
    let old := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest
    let new := (measurementPauliPad (mask.toNat : ZMod 2) key.1.1 ⊗ₖ padXT key.2.1 key.2.2) ⊗ₖ rest
    (M * old) * ρ * (N * old)ᴴ = (M * V * new * U) * ρ * (N * V * new * U)ᴴ := by
  intro key V U old new
  obtain ⟨c,hc,hOld⟩ := nativeMBQCHorizontal_replay mode left right mask rest
  rw [nativeMBQCCross_of_common_phase M N ρ old (V * new * U) c hc hOld]
  simp only [Matrix.mul_assoc]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCMeasuredChart


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation PauliBinary
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate3_W := Fin 1 → ZMod 2

private def cvqcPrivate3_bitAsBool : ZMod 2 ≃ Bool where
  toFun b := decide (b = 1)
  invFun b := (b.toNat : ZMod 2)
  left_inv := by decide
  right_inv := by decide

/-- Interpret the one measured binary Pauli coordinate as the verifier's bit. -/
def nativeMBQCMeasuredBit : cvqcPrivate3_W ≃ Bool := (Equiv.funUnique (Fin 1) (ZMod 2)).trans cvqcPrivate3_bitAsBool

/-- The measured binary report coordinate and its teleportation successor
are the same two physical wires used in the native Boolean chart. -/
def nativeMBQCMeasuredPair : cvqcPrivate3_W × Bool ≃ Bool × Bool :=
  nativeMBQCMeasuredBit.prodCongr (Equiv.refl Bool)

def nativeMBQCMeasuredChart (R : Type*) : cvqcPrivate3_W × (Bool × R) ≃ (Bool × Bool) × R :=
  (Equiv.prodAssoc cvqcPrivate3_W Bool R).symm.trans (nativeMBQCMeasuredPair.prodCongr (Equiv.refl R))

private theorem cvqcPrivate3_word_eq_at_zero (x y : cvqcPrivate3_W) : x = y ↔ x 0 = y 0 := by
  constructor
  · intro h
    rw [h]
  · intro h
    funext j
    simpa only [Fin.eq_zero j] using h

private theorem cvqcPrivate3_horizontalMeasuredPad_entry (r x : ZMod 2) (p q : cvqcPrivate3_W) :
    measurementPauliPad r x (cvqcPrivate3_bitAsBool (p 0)) (cvqcPrivate3_bitAsBool (q 0)) =
      binaryPad (fun _ => r) (fun _ => x) p q := by
  simp only [binaryPad,Matrix.of_apply,cvqcPrivate3_word_eq_at_zero,Pi.add_apply,dotProduct,Fin.sum_univ_one]
  have cases₂ : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases cases₂ r with rfl | rfl <;> rcases cases₂ x with rfl | rfl <;>
    rcases cases₂ (p 0) with hp | hp <;> rcases cases₂ (q 0) with hq | hq <;>
    simp [hp,hq,cvqcPrivate3_bitAsBool,measurementPauliPad,Matrix.mul_apply,pauliX,pauliZ,ZMod.val_one,show (1:ZMod 2)+1=0 by decide]

/-- Relabel the actual one-qubit measured pad in the binary chart. -/
theorem nativeMBQCMeasuredPad (p : cvqcPrivate3_W × cvqcPrivate3_W) :
    (measurementPauliPad (p.1 0) (p.2 0)).submatrix nativeMBQCMeasuredBit nativeMBQCMeasuredBit =
      binaryPad p.1 p.2 := by
  have hWord (w : cvqcPrivate3_W) : (fun _ => w 0) = w := by
    funext j
    rw [Fin.eq_zero j]
  ext i j
  change measurementPauliPad (p.1 0) (p.2 0) (cvqcPrivate3_bitAsBool (i 0)) (cvqcPrivate3_bitAsBool (j 0)) = _
  rw [cvqcPrivate3_horizontalMeasuredPad_entry,hWord p.1,hWord p.2]

private theorem cvqcPrivate3_horizontalMeasuredPad_chart {R : Type*} (r x : ZMod 2) (P : Matrix Bool Bool ℂ)
    (rest : Matrix R R ℂ) :
    ((measurementPauliPad r x ⊗ₖ P) ⊗ₖ rest).submatrix (nativeMBQCMeasuredChart R) (nativeMBQCMeasuredChart R) =
      binaryPad (fun _ : Fin 1 => r) (fun _ => x) ⊗ₖ (P ⊗ₖ rest) := by
  ext ⟨b,c,j⟩ ⟨d,e,k⟩
  change (measurementPauliPad r x (cvqcPrivate3_bitAsBool (b 0)) (cvqcPrivate3_bitAsBool (d 0)) * P c e) * rest j k =
      binaryPad (fun _ : Fin 1 => r) (fun _ => x) b d * (P c e * rest j k)
  rw [cvqcPrivate3_horizontalMeasuredPad_entry,mul_assoc]

theorem selectOriginalRaw_pad {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (cvqcPrivate3_W × B) (cvqcPrivate3_W × A) ℂ) (d : cvqcPrivate3_W) (p : cvqcPrivate3_W × cvqcPrivate3_W) (P : Matrix A A ℂ) :
    (M * (binaryPad p.1 p.2 ⊗ₖ P)).submatrix (fun y => (d+p.1,y)) id =
      retainedPaddedBranch M d p * ((1 : Matrix cvqcPrivate3_W cvqcPrivate3_W ℂ) ⊗ₖ P) := by
  have hPad : binaryPad p.1 p.2 ⊗ₖ P =
      (binaryPad p.1 p.2 ⊗ₖ (1 : Matrix A A ℂ)) * ((1 : Matrix cvqcPrivate3_W cvqcPrivate3_W ℂ) ⊗ₖ P) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [hPad,← Matrix.mul_assoc,Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]
  congr 1
  ext y ⟨b,a⟩
  change (∑ q : cvqcPrivate3_W × A, M (d+p.1,y) q * (binaryPad p.1 p.2 ⊗ₖ (1 : Matrix A A ℂ)) q (b,a)) =
    M (d+p.1,y) (b+p.1,a) * sign (p.2 ⬝ᵥ b)
  simp only [Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,binaryPad,Matrix.of_apply]
  simp_rw [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hEq (q : cvqcPrivate3_W) : b = q + p.1 ↔ q = b + p.1 := by
    simp only [cvqcPrivate3_word_eq_at_zero,Pi.add_apply]
    exact (by decide : ∀ b q x : ZMod 2, b = q+x ↔ q = b+x) (b 0) (q 0) (p.1 0)
  simp only [hEq,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem nativeMBQCCarriedRound_comp {n : ℕ} {A C D : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate3_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) C ℂ) (V : Matrix C (cvqcPrivate3_W × D) ℂ) (a : Qubits s.outW.length) :
    nativeMBQCCarriedRound s cap msg physical (K * V) a =
      (nativeMBQCMeasuredRound s cap msg physical * (K.submatrix physical id)).submatrix
        (fun p : cvqcPrivate3_W × Qubits n => (p.1,p.2,a)) id * V := by
  rw [nativeMBQCCarriedRound,Matrix.submatrix_mul K V physical id id Function.bijective_id,Matrix.submatrix_id_id,
    ← Matrix.mul_assoc,Matrix.submatrix_mul _ V _ id id Function.bijective_id,Matrix.submatrix_id_id]

/-- The original X/T-padded row identity holds for a rectangular raw
response on an arbitrary prover basis. Only the output report coordinate
is split from that basis. -/
theorem nativeMBQCOriginalXT_branch {B R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let δ := mbqcHorizontalInstruction mode left right mask
    let key := mbqcCZKeys left right
    let p : cvqcPrivate3_W × cvqcPrivate3_W := (fun _ => (mask.toNat : ZMod 2),fun _ => key.1.1)
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := padXT key.2.1 key.2.2 ⊗ₖ rest
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (M : Matrix (cvqcPrivate3_W × B) (cvqcPrivate3_W × (Bool × R)) ℂ) (d : cvqcPrivate3_W),
      let N := M * V
      (M * old).submatrix (fun y => (d+p.1,y)) id =
        c • (retainedPaddedBranch N d p * ((1 : Matrix cvqcPrivate3_W cvqcPrivate3_W ℂ) ⊗ₖ P) * U) := by
  intro chart δ key p old V U P
  obtain ⟨c,hc,hEq⟩ := nativeMBQCHorizontal_replay mode left right mask rest
  refine ⟨c,hc,?_⟩
  have hOld : old = c • (V * (binaryPad p.1 p.2 ⊗ₖ P) * U) := by
    have h := congrArg (fun X => X.submatrix chart chart) hEq
    rw [Matrix.submatrix_smul] at h
    simp only [Pi.smul_apply, ← Matrix.submatrix_mul_equiv _ _ chart chart chart] at h
    change old = c • (V * (((measurementPauliPad (mask.toNat : ZMod 2) key.1.1 ⊗ₖ
      padXT key.2.1 key.2.2) ⊗ₖ rest).submatrix chart chart) * U) at h
    rwa [cvqcPrivate3_horizontalMeasuredPad_chart] at h
  intro M d N
  rw [hOld, Matrix.mul_smul,Matrix.submatrix_smul,← Matrix.mul_assoc M,← Matrix.mul_assoc M]
  change c • ((N * (binaryPad p.1 p.2 ⊗ₖ P) * U).submatrix (fun y => (d+p.1,y)) id) = _
  rw [Matrix.submatrix_mul _ U _ id id Function.bijective_id,Matrix.submatrix_id_id,selectOriginalRaw_pad]

/-- For each original mask and decoded horizontal result, the same
actual raw-report matrix and carried residual implement the original
X/T-padded branch. Its Pauli form uses only the public instruction in
the inverse ciphertext transformation and keeps the ideal gate local. -/
theorem nativeMBQCCarriedRound_originalXT {n : ℕ} {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (physical : cvqcPrivate3_W × A ≃ Qubits n)
    (a : Qubits s.outW.length) (mode : MBQCHorizontalMode) (left right : MBQCPadWord.Key) (mask : Bool) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let δ := mbqcHorizontalInstruction mode left right mask
    let msg := List.ofFn (MBQCPadWord.phaseBits δ)
    let key := mbqcCZKeys left right
    let p : cvqcPrivate3_W × cvqcPrivate3_W := (fun _ => (mask.toNat : ZMod 2),fun _ => key.1.1)
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := padXT key.2.1 key.2.2 ⊗ₖ rest
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (K : Matrix (Qubits n) (cvqcPrivate3_W × (Bool × R)) ℂ) (d : cvqcPrivate3_W),
      let M := nativeMBQCCarriedRound s cap msg physical K a
      let N := nativeMBQCCarriedRound s cap msg physical (K * V) a
      (M * old).submatrix (fun y => (d+p.1,y)) id =
        c • (retainedPaddedBranch N d p * ((1 : Matrix cvqcPrivate3_W cvqcPrivate3_W ℂ) ⊗ₖ P) * U) := by
  intro chart δ msg key p old V U P
  obtain ⟨c,hc,hRaw⟩ := nativeMBQCOriginalXT_branch (B := Qubits n) mode left right mask rest
  refine ⟨c,hc,?_⟩
  intro K d M N
  have hN : N = M * V := nativeMBQCCarriedRound_comp s cap msg physical K V a
  rw [hN]
  exact hRaw M d

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCReconstructedKey


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

private abbrev cvqcPrivate4_W := Fin 1 → ZMod 2

/-- Original private opening for one horizontal response, with the
consumed input keys separate from the mask and clipped raw bit. -/
structure MBQCHorizontalOpening where
  left : Key
  right : Key
  mask : Bool
  raw : Bool

/-- Recover the original keys at a fixed public angle and surviving pad.
The decoded measurement is kept as a private record and is not exposed
to the prover. -/
def mbqcOriginalHorizontalOpening (mode : MBQCHorizontalMode) (δ : ZMod 8) (new : Key)
    (p : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) : MBQCHorizontalOpening :=
  let real := match mode with | .real _ => true | .trap _ => false
  let o := (mbqcMeasuredKeyEquiv mode.angle real).symm
    (p.1 0,p.2 0,new.1,new.2,δ,d 0)
  ⟨(o.1.1.1,o.1.1.2.1),(o.1.1.2.2.1,o.1.1.2.2.2),decide (o.1.2 = 1),o.2⟩

private theorem cvqcPrivate4_cast_decide_bit (r : ZMod 2) : ((decide (r = 1)).toNat : ZMod 2) = r := by
  revert r
  decide

private theorem cvqcPrivate4_decode_plus_mask (b : Bool) (r : ZMod 2) :
    (b.toNat : ZMod 2) = decodedTeleportBit b r + r := by
  revert b r
  decide

private theorem cvqcPrivate4_const_bit_word (p : cvqcPrivate4_W) : (fun _ => p 0) = p := by
  funext j
  rw [Fin.eq_zero j]

/-- The reconstructed opening sends exactly the fixed command, recovers
the original raw bit, and recreates the measured pad labels. Its
successor key and private check agree with the exact edge replay. -/
theorem mbqcOriginalHorizontalOpening_data (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (new : Key) (p : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) :
    let o := mbqcOriginalHorizontalOpening mode δ new p d
    let after := mbqcCZKeys o.left o.right
    mbqcHorizontalInstruction mode o.left o.right o.mask = δ ∧
    ((fun _ => (o.mask.toNat : ZMod 2)),(fun _ => after.1.1)) = p ∧
    (o.raw.toNat : ZMod 2) = (d+p.1) 0 ∧
    mbqcHorizontalResult mode o.left o.right o.mask o.raw =
      (new,match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)) := by
  intro o after
  let real := match mode with | .real _ => true | .trap _ => false
  let e := mbqcMeasuredKeyEquiv mode.angle real
  let w := (p.1 0,p.2 0,new.1,new.2,δ,d 0)
  let a := e.symm w
  have hApply : e a = w := e.apply_symm_apply w
  have hOpen : o = ⟨(a.1.1.1,a.1.1.2.1),(a.1.1.2.2.1,a.1.1.2.2.2),decide (a.1.2 = 1),a.2⟩ := rfl
  have hMask : (o.mask.toNat : ZMod 2) = p.1 0 := by
    rw [hOpen]
    change ((decide (a.1.2 = 1)).toNat : ZMod 2) = p.1 0
    rw [cvqcPrivate4_cast_decide_bit]
    exact congrArg Prod.fst hApply
  have hLeft : after.1.1 = p.2 0 := congrArg (fun z => z.2.1) hApply
  have hDec : decodedTeleportBit o.raw (o.mask.toNat : ZMod 2) = d 0 := by
    rw [hOpen]
    change decodedTeleportBit a.2 ((decide (a.1.2 = 1)).toNat : ZMod 2) = d 0
    rw [cvqcPrivate4_cast_decide_bit]
    exact congrArg (fun z => z.2.2.2.2.2) hApply
  refine ⟨?_,?_,?_,?_⟩
  · unfold mbqcHorizontalInstruction
    rw [hOpen]
    change teleportInstruction mode.angle _ _ ((decide (a.1.2 = 1)).toNat : ZMod 2) = δ
    rw [cvqcPrivate4_cast_decide_bit]
    exact congrArg (fun z => z.2.2.2.2.1) hApply
  · apply Prod.ext
    · simp only [hMask,cvqcPrivate4_const_bit_word]
    · simp only [hLeft,cvqcPrivate4_const_bit_word]
  · rw [cvqcPrivate4_decode_plus_mask,hDec,hMask]
    rfl
  · have hNew : (if real then teleportOutputKeyEquiv (d 0) after.2 else after.2) = new := by
      rw [← hDec,hOpen]
      change (if real then teleportOutputKeyEquiv (decodedTeleportBit a.2
        ((decide (a.1.2 = 1)).toNat : ZMod 2)) _ else _) = new
      rw [cvqcPrivate4_cast_decide_bit]
      exact congrArg (fun z => (z.2.2.1,z.2.2.2.1)) hApply
    have hCheck : (o.raw == o.mask) = decide (d 0 = 0) := by
      rw [← hDec]
      exact (by decide : ∀ b m : Bool, (b == m) = decide (decodedTeleportBit b (m.toNat : ZMod 2) = 0)) _ _
    change mbqcHorizontalResult mode o.left o.right o.mask o.raw = _
    cases hMode : mode with
    | real γ =>
      simpa only [mbqcHorizontalResult,hDec,real,hMode,if_true] using congrArg (fun k => (k,true)) hNew
    | trap checked =>
      simpa only [mbqcHorizontalResult,real,hMode,Bool.false_eq_true,if_false,hCheck] using
        congrArg (fun k => (k,!checked || decide (d 0 = 0))) hNew

/-- The pre-feedback surviving pad in the original opening is the
precise pad used by the measured Pauli branch, including its phase. -/
theorem mbqcOriginalHorizontalOpening_survivingPad (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (new : Key) (p : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) :
    let o := mbqcOriginalHorizontalOpening mode δ new p d
    let k := (mbqcCZKeys o.left o.right).2
    padXT k.1 k.2 = match mode with
      | .real _ => survivingPadBeforeFeedback new.1 (d 0) new.2
      | .trap _ => padXT new.1 new.2 := by
  intro o k
  have h := mbqcOriginalHorizontalOpening_data mode δ new p d
  rcases h with ⟨_,hPads,hRaw,hResult⟩
  have hMask : (o.mask.toNat : ZMod 2) = p.1 0 := congrFun (congrArg Prod.fst hPads) 0
  have hDec : decodedTeleportBit o.raw (o.mask.toNat : ZMod 2) = d 0 := by
    have h := cvqcPrivate4_decode_plus_mask o.raw (o.mask.toNat : ZMod 2)
    rw [hRaw,hMask] at h
    rw [hMask]
    exact add_right_cancel (show decodedTeleportBit o.raw (p.1 0) + p.1 0 = d 0 + p.1 0 from h.symm)
  have hK : (mbqcHorizontalResult mode o.left o.right o.mask o.raw).1 = new := congrArg Prod.fst hResult
  cases hMode : mode with
  | real γ =>
    simp only [hMode,mbqcHorizontalResult] at hK
    change padXT k.1 k.2 = survivingPadBeforeFeedback new.1 (d 0) new.2
    change teleportOutputKeyEquiv (decodedTeleportBit o.raw (o.mask.toNat : ZMod 2)) k = new at hK
    rw [hDec] at hK
    rw [← hK,survivingPadBeforeFeedback_eq]
    simp only [Prod.mk.eta,Equiv.symm_apply_apply]
  | trap checked =>
    simp only [hMode,mbqcHorizontalResult] at hK
    change k = new at hK
    rw [hK]

private def cvqcPrivate4_originalOpeningTupleEquiv :
    (((ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8) × ZMod 2) × Bool) ≃ MBQCHorizontalOpening where
  toFun a := ⟨(a.1.1.1,a.1.1.2.1),(a.1.1.2.2.1,a.1.1.2.2.2),decide (a.1.2 = 1),a.2⟩
  invFun a := (((a.left.1,a.left.2,a.right.1,a.right.2),(a.mask.toNat : ZMod 2)),a.raw)
  left_inv := by
    rintro ⟨⟨⟨x,t,y,u⟩,r⟩,b⟩
    simp only [cvqcPrivate4_cast_decide_bit]
  right_inv := by
    rintro ⟨left,right,r,b⟩
    cases r <;> rfl

private def cvqcPrivate4_reindexedOpeningTupleEquiv :
    (ZMod 8 × Key × (cvqcPrivate4_W × cvqcPrivate4_W) × cvqcPrivate4_W) ≃ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8 × ZMod 2) where
  toFun a := (a.2.2.1.1 0,a.2.2.1.2 0,a.2.1.1,a.2.1.2,a.1,a.2.2.2 0)
  invFun a := (a.2.2.2.2.1,(a.2.2.1,a.2.2.2.1),
    (fun _ => a.1,fun _ => a.2.1),fun _ => a.2.2.2.2.2)
  left_inv := by
    rintro ⟨δ,⟨x,t⟩,⟨r,y⟩,d⟩
    simp only [cvqcPrivate4_const_bit_word]
  right_inv := by rintro ⟨r,y,x,t,δ,d⟩; rfl

/-- Original private key openings are in bijection with the full public
angle, surviving key, measured-pad and decoded-report coordinates. -/
def mbqcOriginalHorizontalOpeningEquiv (mode : MBQCHorizontalMode) :
    (ZMod 8 × Key × (cvqcPrivate4_W × cvqcPrivate4_W) × cvqcPrivate4_W) ≃ MBQCHorizontalOpening :=
  let real := match mode with | .real _ => true | .trap _ => false
  cvqcPrivate4_reindexedOpeningTupleEquiv.trans ((mbqcMeasuredKeyEquiv mode.angle real).symm.trans cvqcPrivate4_originalOpeningTupleEquiv)

noncomputable instance : Fintype MBQCHorizontalOpening :=
  Fintype.ofEquiv _ cvqcPrivate4_originalOpeningTupleEquiv

/-- Every original pad and mask is summed exactly once, and the raw
branch remains part of the same quantum sum. The identity is valid for
arbitrary continuation values associated with each private opening. -/
theorem mbqcOriginalHorizontalOpening_sum {B : Type*} [AddCommMonoid B] (mode : MBQCHorizontalMode)
    (f : MBQCHorizontalOpening → B) :
    (∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool, f ⟨left,right,mask,raw⟩) =
      ∑ δ : ZMod 8, ∑ key : Key, ∑ p : cvqcPrivate4_W × cvqcPrivate4_W, ∑ d : cvqcPrivate4_W, f (mbqcOriginalHorizontalOpening mode δ key p d) := by
  let e : Key × Key × Bool × Bool ≃ MBQCHorizontalOpening := {
    toFun := fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
    invFun := fun o => (o.left,o.right,o.mask,o.raw)
    left_inv := by rintro ⟨l,r,m,b⟩; rfl
    right_inv := by rintro ⟨l,r,m,b⟩; rfl }
  calc
    _ = ∑ o : Key × Key × Bool × Bool, f (e o) := by
      simp only [Fintype.sum_prod_type]
      rfl
    _ = ∑ o : MBQCHorizontalOpening, f o := e.sum_comp f
    _ = ∑ o : ZMod 8 × Key × (cvqcPrivate4_W × cvqcPrivate4_W) × cvqcPrivate4_W, f (mbqcOriginalHorizontalOpeningEquiv mode o) :=
      ((mbqcOriginalHorizontalOpeningEquiv mode).sum_comp f).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      rfl


end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapPauliFactor


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms
open scoped Matrix Classical

noncomputable section

/-- The measured factor of the plaintext trap branch. The Pauli is the
isolated operator on the consumed vertex, after its basis change. -/
def trapMeasuredKet (checked flip sign : Bool) : Bool → ℂ :=
  measuredTrapPauli flip sign *ᵥ (hadamard *ᵥ vertexKet checked)

/-- The checked plaintext wire has a deterministic decoded bit given by
the measured Pauli's X label. -/
theorem trapMeasuredKet_checked (flip sign b : Bool) :
    trapMeasuredKet true flip sign b = if b = flip then 1 else 0 := by
  unfold trapMeasuredKet
  rw [hadamard_trapKet]
  cases flip <;> cases sign <;> cases b <;>
    simp [measuredTrapPauli,pauliX,pauliZ,vertexKet,Matrix.mul_apply,Matrix.mulVec,dotProduct]

private theorem cvqcPrivate5_trapMeasuredKet_unchecked (flip sign b : Bool) :
    ‖trapMeasuredKet false flip sign b‖ = (Real.sqrt 2)⁻¹ := by
  have hPos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  cases flip <;> cases sign <;> cases b <;>
    simp [trapMeasuredKet,measuredTrapPauli,pauliX,pauliZ,vertexKet,hadamard,
      Matrix.mul_apply,Matrix.mulVec,dotProduct,abs_of_nonneg hPos]

theorem bornWeight_trapMeasuredKet (checked flip sign : Bool) : bornWeight (trapMeasuredKet checked flip sign) = 1 := by
  cases checked
  · simp only [bornWeight,cvqcPrivate5_trapMeasuredKet_unchecked,inv_pow,Fintype.sum_bool,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  · cases flip <;> simp [bornWeight,trapMeasuredKet_checked]

theorem bornWeight_vertexKet (checked : Bool) : bornWeight (vertexKet checked) = 1 := by
  cases checked
  · simp [bornWeight,vertexKet]
  · simp [bornWeight,vertexKet,equatorialState,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]

private abbrev cvqcPrivate5_Measured (rows cols : ℕ) := Fin rows × Fin (cols-1)

/-- Plaintext trap-copy vector with each decoded outcome retained. Each
vertex's measured degree is consumed exactly once in the brickwork sweep.
Only the last column remains in the ciphertext output bank. -/
def trapPauliCopyBranch (rows cols : ℕ) (color : Bool)
    (flip sign : cvqcPrivate5_Measured rows cols → Bool) (decoded : cvqcPrivate5_Measured rows cols → Bool) (out : Qubits rows) : ℂ :=
  (∏ v : cvqcPrivate5_Measured rows cols,
      trapMeasuredKet (brickColor v == color) (flip v) (sign v) (decoded v)) *
    ∏ r : Fin rows, vertexKet (decide ((r.val+(cols-1))%2 = 1) == color) (out r)

theorem bornWeight_trapPauliCopyBranch {rows cols : ℕ} (color : Bool)
    (flip sign : cvqcPrivate5_Measured rows cols → Bool) :
    bornWeight (fun p : (cvqcPrivate5_Measured rows cols → Bool) × Qubits rows =>
      trapPauliCopyBranch rows cols color flip sign p.1 p.2) = 1 := by
  let m (v : cvqcPrivate5_Measured rows cols) := trapMeasuredKet (brickColor v == color) (flip v) (sign v)
  let u (r : Fin rows) := vertexKet (decide ((r.val+(cols-1))%2 = 1) == color)
  have hm (v : cvqcPrivate5_Measured rows cols) : (∑ b, ‖m v b‖ ^ 2) = 1 := bornWeight_trapMeasuredKet _ _ _
  have hu (r : Fin rows) : (∑ b, ‖u r b‖ ^ 2) = 1 := bornWeight_vertexKet _
  change (∑ p : (cvqcPrivate5_Measured rows cols → Bool) × Qubits rows,
    ‖(∏ v, m v (p.1 v)) * ∏ r, u r (p.2 r)‖ ^ 2) = 1
  rw [Fintype.sum_prod_type]
  simp only [norm_mul,mul_pow,norm_prod,← Finset.prod_pow,← Finset.mul_sum,← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun v b => ‖m v b‖ ^ 2), ← Fintype.prod_sum (fun r b => ‖u r b‖ ^ 2)]
  simp only [hm,hu,Finset.prod_const_one,mul_one]

/-- The verifier's original mask and the selected decoded outcome produce
its chronological raw report word. -/
def trapReplayReport {rows cols : ℕ} (B : MBQCCopyReplay) (decoded : cvqcPrivate5_Measured rows cols → Bool) : MBQCCopyReplay :=
  { B with report := fun r c =>
      if h : r < rows ∧ c < cols-1 then xor (decoded (⟨r,h.1⟩,⟨c,h.2⟩)) (B.mask r c) else B.report r c }

/-- The private local copy vector carries the postselected record of the
actual verifier's check, rather than normalizing it. -/
def trapPauliCopyVector (rows cols : ℕ) (color : Bool)
    (B : MBQCCopyReplay) (flip sign : cvqcPrivate5_Measured rows cols → Bool) :
    ((cvqcPrivate5_Measured rows cols → Bool) × Qubits rows) → ℂ :=
  decodedCopyVector (fun decoded => (trapReplayReport B decoded).accepts cols)
    (trapPauliCopyBranch rows cols color flip sign)

theorem bornWeight_trapPauliCopyVector_le {rows cols : ℕ} (color : Bool)
    (B : MBQCCopyReplay) (flip sign : cvqcPrivate5_Measured rows cols → Bool) :
    bornWeight (trapPauliCopyVector rows cols color B flip sign) ≤ 1 := by
  rw [← bornWeight_trapPauliCopyBranch color flip sign, bornWeight, bornWeight]
  apply Finset.sum_le_sum
  rintro ⟨d,out⟩ _
  by_cases hd : (trapReplayReport B d).accepts cols = true <;> simp [trapPauliCopyVector, decodedCopyVector, hd]

theorem trapReplayReport_accepts_iff {rows cols : ℕ} (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hTrap : B.choice = .trap color) (decoded : cvqcPrivate5_Measured rows cols → Bool) :
    (trapReplayReport B decoded).accepts cols = true ↔
      ∀ v : cvqcPrivate5_Measured rows cols, brickColor v = color → decoded v = false := by
  rw [mbqcCopyReplay_accepts_iff_decodedTrapColor (trapReplayReport B decoded) cols color
    (show (trapReplayReport B decoded).choice = .trap color from hTrap)]
  change (∀ r < B.rows, ∀ c < cols-1,
    decide ((r+c)%2 = 1) = color → xor ((trapReplayReport B decoded).report r c) (B.mask r c) = false) ↔ _
  rw [hRows]
  have hRead (r c : ℕ) (hr : r < rows) (hc : c < cols-1) :
      xor ((trapReplayReport B decoded).report r c) (B.mask r c) = decoded (⟨r,hr⟩,⟨c,hc⟩) := by
    simp only [trapReplayReport,dif_pos (And.intro hr hc)]
    cases B.mask r c <;> cases decoded (⟨r,hr⟩,⟨c,hc⟩) <;> rfl
  constructor
  · rintro h ⟨r,c⟩ hv
    exact (hRead r.val c.val r.isLt c.isLt).symm.trans (h r.val r.isLt c.val c.isLt hv)
  · intro h r hr c hc hv
    exact (hRead r c hr hc).trans (h (⟨r,hr⟩,⟨c,hc⟩) hv)

/-- For a fixed Pauli sequence an attacked trap color has an identically
zero accepted local factor, with the exact replay of the verifier flags. -/
theorem trapPauliCopyVector_color_zero {rows cols : ℕ} (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hTrap : B.choice = .trap color) (flip sign : cvqcPrivate5_Measured rows cols → Bool)
    (hReject : ¬ acceptsTrapColor Finset.univ brickColor flip color) :
    trapPauliCopyVector rows cols color B flip sign = 0 := by
  apply decodedCopyVector_trapColor_zero (Finset.univ : Finset (cvqcPrivate5_Measured rows cols)) brickColor flip color
    (fun read v => read v)
  · intro decoded out hNonzero v _ hColor
    by_contra hWrong
    apply hNonzero
    unfold trapPauliCopyBranch
    have hKet : trapMeasuredKet (brickColor v == color) (flip v) (sign v) (decoded v) = 0 := by
      simp [hColor,trapMeasuredKet_checked,hWrong]
    rw [Finset.prod_eq_zero (Finset.mem_univ v) hKet,zero_mul]
  · intro decoded hd v _ hv
    exact (trapReplayReport_accepts_iff B hRows color hTrap decoded).mp hd v hv
  · exact hReject

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalTwirl


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate6_W := Fin 1 → ZMod 2

/-- The literal private opening applies the original X/T pads, invokes
the prover on the published command, and selects the compatible raw
response. A conflicting copied report has zero amplitude. -/
def nativeMBQCOriginalHorizontalBranch {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (s : RoundStep n) (cap : ℕ) (physical : cvqcPrivate6_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : cvqcPrivate6_W × cvqcPrivate6_W) (d : cvqcPrivate6_W) (rest : Matrix R R ℂ) :
    Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ :=
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  let chart := nativeMBQCMeasuredChart R
  let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
  let msg := List.ofFn (phaseBits δ)
  (nativeMBQCCarriedRound s cap msg physical K a * old).submatrix (fun y => ((fun _ => (o.raw.toNat : ZMod 2)),y)) id

/-- The original pad opening and its measured form differ by a single
phase shared by all carried ciphertext operators. -/
theorem nativeMBQCOriginalHorizontalBranch_factor {n : ℕ} {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (physical : cvqcPrivate6_W × A ≃ Qubits n) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : cvqcPrivate6_W × cvqcPrivate6_W) (d : cvqcPrivate6_W) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := (match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest
    let oldP := (1 : Matrix cvqcPrivate6_W cvqcPrivate6_W ℂ) ⊗ₖ P
    let msg := List.ofFn (phaseBits δ)
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ K : Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ,
      nativeMBQCOriginalHorizontalBranch s cap physical K a mode δ key p d rest =
        c • (retainedPaddedBranch (nativeMBQCCarriedRound s cap msg physical (K * V) a) d p * oldP * U) := by
  intro chart V U P oldP msg
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  have h := mbqcOriginalHorizontalOpening_data mode δ key p d
  rcases h with ⟨hCommand,hPads,hRaw,_⟩
  have hPad := mbqcOriginalHorizontalOpening_survivingPad mode δ key p d
  have hRaw' : (fun _ : Fin 1 => (o.raw.toNat : ZMod 2)) = d+p.1 := by
    funext j
    rw [Fin.eq_zero j]
    exact hRaw
  obtain ⟨c,hc,h⟩ := nativeMBQCCarriedRound_originalXT s cap physical a mode o.left o.right o.mask rest
  refine ⟨c,hc,fun K => ?_⟩
  specialize h K d
  dsimp only at h
  rw [hCommand,hPads,hPad] at h
  have hMask : (fun _ : Fin 1 => (o.mask.toNat : ZMod 2)) = p.1 := congrArg Prod.fst hPads
  rw [hMask] at h
  dsimp only [nativeMBQCOriginalHorizontalBranch]
  rw [hRaw']
  exact h

private theorem cvqcPrivate6_phaseDyad {A : Type*} (u v : A → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    Matrix.vecMulVec (c • u) (star (c • v)) = Matrix.vecMulVec u (star v) := by
  have hNorm : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  ext i j
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  rw [show c * u i * (star (v j) * star c) = (c * star c) * (u i * star (v j)) by ring,hNorm,one_mul]

/-- Average the physical original-key cross term for any actual raw response.
The private decoded branches become a common measured Pauli history,
while the public inverse and the updated key remain in the carried operator.
This holds with distinct incoming operators and arbitrary entangled or faulty
plaintext on the two sides, for both real and trap copies. -/
theorem nativeMBQCOriginalHorizontal_twirl {n : ℕ} {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (physical : cvqcPrivate6_W × A ≃ Qubits n)
    (K L : Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate6_W × (Bool × R) → ℂ) (pass : cvqcPrivate6_W → Bool) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let msg := List.ofFn (phaseBits δ)
    let P := padXT key.1 key.2 ⊗ₖ rest
    let localPart (F : cvqcPrivate6_W × (Bool × R) → ℂ) (q : cvqcPrivate6_W × cvqcPrivate6_W) :=
      let input := U *ᵥ F
      decodedCopyVector pass (match mode with
        | .real _ => teleportCopyBranch q input
        | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
    let physicalBranch (M : Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ) (p : cvqcPrivate6_W × cvqcPrivate6_W) (d : cvqcPrivate6_W) :=
      nativeMBQCOriginalHorizontalBranch s cap physical M a mode δ key p d rest
    (Fintype.card (cvqcPrivate6_W × cvqcPrivate6_W) : ℂ)⁻¹ • (∑ p : cvqcPrivate6_W × cvqcPrivate6_W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ))) =
      ∑ q : cvqcPrivate6_W × cvqcPrivate6_W, (nativeMBQCPauliRawBranch s cap msg physical (K * V) q a * P) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativeMBQCPauliRawBranch s cap msg physical (L * V) q a * P)ᴴ := by
  intro chart V U msg P localPart physicalBranch
  let oldP (d : cvqcPrivate6_W) := (1 : Matrix cvqcPrivate6_W cvqcPrivate6_W ℂ) ⊗ₖ
    ((match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest)
  let B (M : Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ) (p : cvqcPrivate6_W × cvqcPrivate6_W) (d : cvqcPrivate6_W) :=
    retainedPaddedBranch (nativeMBQCCarriedRound s cap msg physical (M * V) a) d p * oldP d
  have hc (p : cvqcPrivate6_W × cvqcPrivate6_W) (d : cvqcPrivate6_W) :
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ)) =
        Matrix.vecMulVec (B K p d *ᵥ (U *ᵥ ψ)) (star (B L p d *ᵥ (U *ᵥ φ))) := by
    obtain ⟨c,hc,h⟩ := nativeMBQCOriginalHorizontalBranch_factor s cap physical a mode δ key p d rest
    have hK : physicalBranch K p d = c • (B K p d * U) := h K
    have hL : physicalBranch L p d = c • (B L p d * U) := h L
    rw [hK,hL]
    simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,cvqcPrivate6_phaseDyad _ _ c hc]
  simp_rw [hc]
  cases hMode : mode with
  | real γ =>
    have h := nativeMBQCCarriedRound_teleportation_cross s cap msg physical (K * V) (L * V) a
      (U *ᵥ ψ) (U *ᵥ φ) key.1 key.2 rest pass
    simpa only [B,oldP,localPart,P,hMode] using h
  | trap checked =>
    have h := nativeMBQCCarriedRound_trap_cross s cap msg physical (K * V) (L * V) a
      P (U *ᵥ ψ) (U *ᵥ φ) pass
    simpa only [B,oldP,localPart,P,hMode] using h

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapPauliChronology


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity NativeControlledGates
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate7_wireProduct_eq_prod_erase_mul {n : ℕ} (ket : Fin n → Bool → ℂ)
    (q : Fin n) (x : Qubits n) :
    wireProduct ket x = (∏ i ∈ Finset.univ.erase q, ket i (x i)) * ket q (x q) :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ q)).symm

theorem apply1_wireProduct {n : ℕ} (H : Matrix Bool Bool ℂ) (q : Fin n) (ket : Fin n → Bool → ℂ) :
    apply1 H q (wireProduct ket) = wireProduct (Function.update ket q (H *ᵥ ket q)) := by
  funext x
  simp only [apply1,cvqcPrivate7_wireProduct_eq_prod_erase_mul ket q,Function.update_self]
  have hOff (b : Bool) :
      (∏ i ∈ Finset.univ.erase q, ket i (Function.update x q b i)) = ∏ i ∈ Finset.univ.erase q, ket i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [hOff]
  rw [cvqcPrivate7_wireProduct_eq_prod_erase_mul _ q]
  have hRest : (∏ i ∈ Finset.univ.erase q, (Function.update ket q (H *ᵥ ket q)) i (x i)) =
      ∏ i ∈ Finset.univ.erase q, ket i (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [hRest,Function.update_self,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem cvqcPrivate7_wireProduct_trapDummy_zero {n : ℕ} (ket : Fin n → Bool → ℂ)
    (q : Fin n) (hKet : ket q = vertexKet false) (x : Qubits n) (hq : x q = true) : wireProduct ket x = 0 := by
  rw [cvqcPrivate7_wireProduct_eq_prod_erase_mul ket q,hKet,hq]
  simp [vertexKet]

/-- A plaintext trap graph edge between opposite colors leaves its entire
product state unchanged, including earlier measured wires carried along
as private record coordinates. -/
theorem controlledZ_trapWireProduct {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (ket : Fin n → Bool → ℂ) (checked : Bool)
    (ha : ket a = vertexKet checked) (hb : ket b = vertexKet (!checked)) :
    runLayer (controlledZ a b hab) (wireProduct ket) = wireProduct ket := by
  funext x
  rw [run_controlledZ]
  split_ifs with h
  · obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
    cases checked
    · rw [cvqcPrivate7_wireProduct_trapDummy_zero ket a ha x hx,neg_zero]
    · rw [cvqcPrivate7_wireProduct_trapDummy_zero ket b hb x hy,neg_zero]
  · rfl

/-- The chronological horizontal operation on the plaintext trap factors
applies the isolated Pauli on the just-consumed vertex. Its fresh neighbor
and every earlier private decoded coordinate keep their old amplitudes. -/
theorem horizontalPauli_trapWireProduct {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (ket : Fin n → Bool → ℂ) (checked flip sign : Bool)
    (ha : ket a = vertexKet checked) (hb : ket b = vertexKet (!checked)) :
    apply1 (measuredTrapPauli flip sign * hadamard) a (runLayer (controlledZ a b hab) (wireProduct ket)) =
      wireProduct (Function.update ket a (trapMeasuredKet checked flip sign)) := by
  rw [controlledZ_trapWireProduct a b hab ket checked ha hb,apply1_wireProduct]
  simp only [ha, trapMeasuredKet, Matrix.mulVec_mulVec]

variable {rows cols n : ℕ}

/-- The plaintext horizontal operations of one native brickwork column,
keeping measured wires as the common private outcome register. -/
def trapPauliHorizontalResponse (L : MBQCQuantumGrid rows cols n) (c : Fin cols) (hc : c.val+1 < cols)
    (flip sign : Fin rows → Bool) (ψ : QState n) (r : Fin rows) : QState n :=
  let P := HorizontalSweep.ports L c hc r
  apply1 (measuredTrapPauli (flip r) (sign r) * hadamard) P.left
    (runLayer (controlledZ P.left P.right P.leftRight) ψ)

def trapPauliHorizontalKets (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (color : Bool) (flip sign : Fin rows → Bool) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Fin n → Bool → ℂ :=
  Function.update ket (L.data (r,c)) (trapMeasuredKet (brickColor (r,c) == color) (flip r) (sign r))

private theorem cvqcPrivate7_brickColor_horizontal_flip (r : Fin rows) (c : Fin cols) (hc : c.val+1 < cols) (color : Bool) :
    (brickColor (r,HorizontalSweep.successor c hc) == color) = !(brickColor (r,c) == color) := by
  have h := brickColor_neighbor (m := rows) (L := cols) (r,c) (r,HorizontalSweep.successor c hc)
  have hne : brickColor (r,c) ≠ brickColor (r,HorizontalSweep.successor c hc) := by
    apply h
    exact Or.inl ⟨rfl,rfl⟩
  cases h₁ : brickColor (r,c) <;> cases h₂ : brickColor (r,HorizontalSweep.successor c hc) <;>
    cases color <;> simp_all

/-- The actual row order in a column gives the product of the measured
factors on precisely those rows. The next column remains in its original
trap/dummy product, and every earlier outcome register is untouched. -/
theorem trapPauliHorizontalSweep_product (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (hc : c.val+1 < cols) (color : Bool) (flip sign : Fin rows → Bool) (rs : List (Fin rows)) (hRows : rs.Nodup)
    (ket : Fin n → Bool → ℂ)
    (hActive : ∀ r ∈ rs, ket (L.data (r,c)) = vertexKet (brickColor (r,c) == color) ∧
      ket (L.data (r,HorizontalSweep.successor c hc)) = vertexKet (brickColor (r,HorizontalSweep.successor c hc) == color)) :
    let out := rs.foldl (trapPauliHorizontalKets L c color flip sign) ket
    rs.foldl (trapPauliHorizontalResponse L c hc flip sign) (wireProduct ket) = wireProduct out ∧
      (∀ r ∈ rs, out (L.data (r,c)) = trapMeasuredKet (brickColor (r,c) == color) (flip r) (sign r)) ∧
      (∀ q, (∀ r ∈ rs, q ≠ L.data (r,c)) → out q = ket q) := by
  induction rs generalizing ket with
  | nil => simp
  | cons r rs ih =>
    let next := trapPauliHorizontalKets L c color flip sign ket r
    have hNodup := List.nodup_cons.mp hRows
    obtain ⟨ha,hb⟩ := hActive r List.mem_cons_self
    let P := HorizontalSweep.ports L c hc r
    have hAlong : trapPauliHorizontalResponse L c hc flip sign (wireProduct ket) r = wireProduct next := by
      change apply1 _ P.left (runLayer (controlledZ P.left P.right P.leftRight) (wireProduct ket)) = _
      apply horizontalPauli_trapWireProduct _ _ _ _ _ _ _ ha
      rw [← cvqcPrivate7_brickColor_horizontal_flip r c hc color]
      exact hb
    have hActiveNext : ∀ j ∈ rs, next (L.data (j,c)) = vertexKet (brickColor (j,c) == color) ∧
        next (L.data (j,HorizontalSweep.successor c hc)) = vertexKet (brickColor (j,HorizontalSweep.successor c hc) == color) := by
      intro j hj
      have hOff (c' : Fin cols) : L.data (j,c') ≠ L.data (r,c) := by
        intro he
        have he' : j = r := congrArg Prod.fst (L.data.injective he)
        exact hNodup.1 (he' ▸ hj)
      simp only [next, trapPauliHorizontalKets, Function.update_of_ne (hOff c),
        Function.update_of_ne (hOff (HorizontalSweep.successor c hc))]
      exact hActive j (List.mem_cons_of_mem _ hj)
    obtain ⟨hExec,hMeasured,hOther⟩ := ih hNodup.2 next hActiveNext
    simp only [List.foldl_cons,hAlong]
    refine ⟨hExec,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with he | hj
      · subst j
        rw [hOther]
        · simp [next,trapPauliHorizontalKets]
        · intro j hj he
          have hEq : r = j := congrArg Prod.fst (L.data.injective he)
          exact hNodup.1 (hEq.symm ▸ hj)
      · exact hMeasured j hj
    · intro q hq
      rw [hOther q (fun j hj => hq j (List.mem_cons_of_mem _ hj))]
      simp [next,trapPauliHorizontalKets,hq r List.mem_cons_self]

/-- Each actual vertical matching of the column acts trivially on the
plaintext checkerboard product. Prior measured wires are spectators. -/
theorem trapPauliVerticalSweep_product (L : MBQCQuantumGrid rows cols n) (c : Fin cols)
    (color : Bool) (ps : List (VerticalSweep.Pair rows c.val)) (ket : Fin n → Bool → ℂ)
    (hCurrent : ∀ r : Fin rows, ket (L.data (r,c)) = vertexKet (brickColor (r,c) == color)) :
    ps.foldl (VerticalSweep.response L c) (wireProduct ket) = wireProduct ket := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    let a := VerticalSweep.upper p
    let b := VerticalSweep.lower p
    have hab : L.data (a,c) ≠ L.data (b,c) := by
      intro he
      have hVal := congrArg (fun v : Fin rows × Fin cols => v.1.val) (L.data.injective he)
      change p.val = p.val+1 at hVal
      omega
    have hColor : (brickColor (b,c) == color) = !(brickColor (a,c) == color) := by
      have hne := brickColor_neighbor (a,c) (b,c) (Or.inr ⟨rfl,rfl⟩)
      cases h₁ : brickColor (a,c) <;> cases h₂ : brickColor (b,c) <;> cases color <;> simp_all
    have hStep : VerticalSweep.response L c (wireProduct ket) p = wireProduct ket := by
      change runLayer (controlledZ (L.data (a,c)) (L.data (b,c)) hab) (wireProduct ket) = _
      apply controlledZ_trapWireProduct _ _ _ _ _ (hCurrent a)
      rw [← hColor]
      exact hCurrent b
    simp only [List.foldl_cons,hStep,ih]

/-- The actual plaintext operations follow the vertical matching and then
horizontal row order of `brickworkColumnEdges`. The final column has no
horizontal measurements. -/
def trapPauliColumnResponse (L : MBQCQuantumGrid rows cols n) (flip sign : Fin rows → ℕ → Bool)
    (ψ : QState n) (j : ℕ) : QState n :=
  if h : j < cols then
    let c : Fin cols := ⟨j,h⟩
    let afterCZ := (Column.pairs rows j).foldl (VerticalSweep.response L c) ψ
    if hc : j+1 < cols then (List.finRange rows).foldl
      (trapPauliHorizontalResponse L c hc (flip · j) (sign · j)) afterCZ else afterCZ
  else ψ

/-- The literal native edge list with its plaintext, fixed-Pauli local
operator at each measured response. -/
def trapPauliEdgeResponse (L : MBQCQuantumGrid rows cols n) (flip sign : Fin rows → ℕ → Bool)
    (ψ : QState n) (edge : BrickworkEdge) : QState n :=
  match edge with
  | .vertical r c =>
    if h : (BrickworkEdge.vertical r c).inGrid rows cols then runLayered (L.edgeStep (.vertical r c) h).circ ψ else ψ
  | .horizontal r c =>
    if h : (BrickworkEdge.horizontal r c).inGrid rows cols then
      trapPauliHorizontalResponse L ⟨c,h.2.1⟩ h.2.2.2 (flip · c) (sign · c) ψ ⟨r,h.1⟩
    else ψ

private theorem cvqcPrivate7_map_finRange_value (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The column recursion uses the exact published `brickworkEdges` order
and its original measured addresses. -/
theorem trapPauliBrickwork_eq_edgeList (L : MBQCQuantumGrid rows cols n) (flip sign : Fin rows → ℕ → Bool)
    (ψ : QState n) :
    (brickworkEdges rows cols).foldl (trapPauliEdgeResponse L flip sign) ψ =
      (List.range cols).foldl (trapPauliColumnResponse L flip sign) ψ := by
  rw [brickworkEdges,← cvqcPrivate7_map_finRange_value cols,List.foldl_flatMap,List.foldl_map,List.foldl_map]
  congr 1
  funext φ c
  unfold brickworkColumnEdges trapPauliColumnResponse
  rw [dif_pos c.isLt]
  have hV : (((List.range (rows-1)).filter fun r => brickworkVertical r c.val).map
      fun r => BrickworkEdge.vertical r c.val).foldl (trapPauliEdgeResponse L flip sign) φ =
      (Column.pairs rows c.val).foldl (VerticalSweep.response L c) φ := by
    rw [← Column.pairs_values rows c.val,List.map_map,List.foldl_map]
    congr 1
    funext state p
    have hp : (BrickworkEdge.vertical p.val c.val).inGrid rows cols :=
      ⟨Nat.lt_of_succ_lt p.property.1,c.isLt,p.property.1,c.isLt⟩
    simp only [Function.comp_def,trapPauliEdgeResponse,dif_pos hp,VerticalSweep.response,VerticalSweep.round]
  rw [List.foldl_append,hV]
  by_cases hc : c.val+1 < cols
  · rw [if_pos hc,dif_pos hc,← cvqcPrivate7_map_finRange_value rows,List.map_map,List.foldl_map]
    congr 1
    funext state r
    have hr : (BrickworkEdge.horizontal r.val c.val).inGrid rows cols := ⟨r.isLt,c.isLt,r.isLt,hc⟩
    simp only [Function.comp_def,trapPauliEdgeResponse,dif_pos hr]
  · simp only [if_neg hc,dif_neg hc,List.foldl_nil]

/-- After the first `k` measured columns, every consumed coordinate stores
its true decoded Pauli-modified local amplitude and all remaining columns
retain their original trap/dummy kets. -/
theorem trapPauliBrickworkPrefix_product (L : MBQCQuantumGrid rows cols n) (color : Bool)
    (flip sign : Fin rows → ℕ → Bool) (initial : Fin n → Bool → ℂ)
    (hInitial : ∀ r c, initial (L.data (r,c)) = vertexKet (brickColor (r,c) == color))
    (k : ℕ) (hk : k ≤ cols-1) :
    ∃ ket : Fin n → Bool → ℂ,
      (List.range k).foldl (trapPauliColumnResponse L flip sign) (wireProduct initial) = wireProduct ket ∧
      (∀ r (c : Fin cols), ket (L.data (r,c)) =
        if c.val < k then trapMeasuredKet (brickColor (r,c) == color) (flip r c.val) (sign r c.val)
        else vertexKet (brickColor (r,c) == color)) ∧
      (∀ q ∉ Set.range L.data, ket q = initial q) := by
  induction k with
  | zero => exact ⟨initial,rfl,by simpa using hInitial,fun q _ => rfl⟩
  | succ k ih =>
    obtain ⟨before,hBefore,hData,hOther⟩ := ih (by omega)
    have hc₀ : k < cols := by omega
    let c : Fin cols := ⟨k,hc₀⟩
    have hc : c.val+1 < cols := by change k+1 < cols; omega
    have hCurrent (r : Fin rows) : before (L.data (r,c)) = vertexKet (brickColor (r,c) == color) := by
      simpa only [c,lt_irrefl,if_false] using hData r c
    have hNext (r : Fin rows) : before (L.data (r,HorizontalSweep.successor c hc)) =
        vertexKet (brickColor (r,HorizontalSweep.successor c hc) == color) := by
      have h : ¬ (HorizontalSweep.successor c hc).val < k := by change ¬ k+1 < k; omega
      rw [hData,if_neg h]
    obtain ⟨hExec,hMeasured,hOutside⟩ := trapPauliHorizontalSweep_product L c hc color (flip · k) (sign · k)
      (List.finRange rows) (List.nodup_finRange rows) before (fun r _ => ⟨hCurrent r,hNext r⟩)
    let out := (List.finRange rows).foldl (trapPauliHorizontalKets L c color (flip · k) (sign · k)) before
    refine ⟨out,?_,?_,?_⟩
    · rw [List.range_succ,List.foldl_append,hBefore,List.foldl_cons,List.foldl_nil,
        trapPauliColumnResponse,dif_pos hc₀,dif_pos hc]
      rw [trapPauliVerticalSweep_product L c color _ before hCurrent]
      exact hExec
    · intro r c'
      by_cases he : c' = c
      · subst c'
        rw [if_pos (show c.val < k+1 by change k < k+1; omega)]
        exact hMeasured r (List.mem_finRange r)
      · have hd (j : Fin rows) (_ : j ∈ List.finRange rows) : L.data (r,c') ≠ L.data (j,c) := by
          intro h
          exact he (congrArg Prod.snd (L.data.injective h))
        rw [show out (L.data (r,c')) = before (L.data (r,c')) from hOutside _ hd,hData]
        have hne : c'.val ≠ k := fun h => he (Fin.ext h)
        have hLt : c'.val < k+1 ↔ c'.val < k := by omega
        simp only [hLt]
    · intro q hq
      exact (hOutside q (fun j _ he => hq ⟨(j,c),he.symm⟩)).trans (hOther q hq)

/-- The complete trap plaintext brickwork, with every isolated measured
Pauli, splits exactly into the chronological decoded-record vector and
untouched work coordinates. -/
theorem trapPauliBrickwork_complete_factor {last : ℕ} (L : MBQCQuantumGrid rows (last+1) n) (color : Bool)
    (flip sign : Fin rows → ℕ → Bool) (initial : Fin n → Bool → ℂ)
    (hInitial : ∀ r c, initial (L.data (r,c)) = vertexKet (brickColor (r,c) == color)) (x : Qubits n) :
    let decoded (v : Fin rows × Fin ((last+1)-1)) := x (L.data (v.1,Fin.castLE (by omega) v.2))
    let out (r : Fin rows) := x (L.data (r,Fin.last last))
    ((brickworkEdges rows (last+1)).foldl (trapPauliEdgeResponse L flip sign) (wireProduct initial)) x =
      trapPauliCopyBranch rows (last+1) color (fun v => flip v.1 v.2.val) (fun v => sign v.1 v.2.val) decoded out *
        ∏ q ∈ (Finset.univ.map L.data)ᶜ, initial q (x q) := by
  intro decoded out
  rw [trapPauliBrickwork_eq_edgeList]
  obtain ⟨ket,hRun,hData,hOther⟩ := trapPauliBrickworkPrefix_product L color flip sign initial hInitial
    last (by omega)
  have hLast (r : Fin rows) : ket (L.data (r,Fin.last last)) = vertexKet (brickColor (r,Fin.last last) == color) := by
    simp only [hData,Fin.val_last,lt_irrefl,if_false]
  have hEnd : trapPauliColumnResponse L flip sign (wireProduct ket) last = wireProduct ket := by
    rw [trapPauliColumnResponse,dif_pos (Nat.lt_succ_self last),dif_neg (Nat.lt_irrefl (last+1))]
    exact trapPauliVerticalSweep_product L (Fin.last last) color _ ket hLast
  rw [List.range_succ,List.foldl_append,hRun,List.foldl_cons,List.foldl_nil,hEnd]
  unfold wireProduct
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map L.data), Finset.prod_map]
  have hOff : (∏ q ∈ (Finset.univ.map L.data)ᶜ, ket q (x q)) =
      ∏ q ∈ (Finset.univ.map L.data)ᶜ, initial q (x q) := by
    apply Finset.prod_congr rfl
    intro q hq
    apply congrArg (fun u : Bool → ℂ => u (x q))
    apply hOther
    intro h
    obtain ⟨v,rfl⟩ := h
    exact (Finset.mem_compl.mp hq) (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)
  rw [hOff]
  congr 1
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_castSucc, Finset.prod_mul_distrib, trapPauliCopyBranch]
  rw [Fintype.prod_prod_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro r _
    apply Finset.prod_congr rfl
    intro c _
    have h := hData r c.castSucc
    simp only [Fin.val_castSucc,if_pos c.isLt] at h
    rw [h]
    rfl
  · apply Finset.prod_congr rfl
    intro r _
    rw [hLast]
    rfl

/-- If a fixed measured Pauli history attacks this trap color, the complete
native plaintext brickwork contribution filtered by the verifier's actual
raw replay is zero on every private decoded outcome. -/
theorem trapPauliBrickwork_checked_color_zero {last : ℕ} (L : MBQCQuantumGrid rows (last+1) n) (color : Bool)
    (flip sign : Fin rows → ℕ → Bool) (initial : Fin n → Bool → ℂ)
    (hInitial : ∀ r c, initial (L.data (r,c)) = vertexKet (brickColor (r,c) == color))
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (hTrap : B.choice = .trap color)
    (hReject : ¬ acceptsTrapColor (V := Fin rows × Fin ((last+1)-1)) Finset.univ brickColor (fun v => flip v.1 v.2.val) color) :
    (fun x : Qubits n =>
      let decoded (v : Fin rows × Fin ((last+1)-1)) := x (L.data (v.1,Fin.castLE (by omega) v.2))
      if (trapReplayReport B decoded).accepts (last+1) then
        ((brickworkEdges rows (last+1)).foldl (trapPauliEdgeResponse L flip sign) (wireProduct initial)) x
      else 0) = 0 := by
  funext x
  let decoded (v : Fin rows × Fin ((last+1)-1)) := x (L.data (v.1,Fin.castLE (by omega) v.2))
  let out (r : Fin rows) := x (L.data (r,Fin.last last))
  let residual := ∏ q ∈ (Finset.univ.map L.data)ᶜ, initial q (x q)
  have hFactor : ((brickworkEdges rows (last+1)).foldl (trapPauliEdgeResponse L flip sign) (wireProduct initial)) x =
      trapPauliCopyBranch rows (last+1) color (fun v => flip v.1 v.2.val) (fun v => sign v.1 v.2.val) decoded out * residual :=
    trapPauliBrickwork_complete_factor L color flip sign initial hInitial x
  have hZero : trapPauliCopyVector rows (last+1) color B (fun v => flip v.1 v.2.val) (fun v => sign v.1 v.2.val) (decoded,out) = 0 :=
    congrFun (trapPauliCopyVector_color_zero B hRows color hTrap _ _ hReject) (decoded,out)
  change (if (trapReplayReport B decoded).accepts (last+1) then _ else 0) = 0
  rw [hFactor]
  by_cases h : (trapReplayReport B decoded).accepts (last+1) = true
  · simp [trapPauliCopyVector,decodedCopyVector,h] at hZero
    rw [if_pos h,hZero,zero_mul]
  · rw [if_neg h]

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCLiteralHorizontalAverage


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord HNTest.NativeMeasurement
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate8_W := Fin 1 → ZMod 2

/-- The exact first bit consumed by the verifier after its reply cap. -/
def nativeMBQCClippedFirst {m : ℕ} (cap : ℕ) (a : Qubits m) : Bool :=
  ((List.ofFn a).take cap).getD 0 false

private theorem cvqcPrivate8_clippedRow_select_raw {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate8_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate8_W × C) ℂ) (a : Qubits s.outW.length) (b : Bool) :
    (nativeMBQCCarriedRound s cap msg physical K a).submatrix (fun y => ((fun _ => (b.toNat : ZMod 2)),y)) id =
      (if nativeMBQCClippedFirst cap a = b then answerOperator s msg a * K else 0) := by
  ext y x
  simp only [Matrix.submatrix_apply,id_eq,nativeMBQCCarriedRound_apply]
  let report (j : Fin s.outW.length) := y (s.outW.get j)
  have hBit : ∀ u v : Bool, ((u.toNat : ZMod 2) = (v.toNat : ZMod 2)) ↔ u = v := by decide
  have hSupport : nativeMBQCReportCopy s cap y = ((fun _ => (b.toNat : ZMod 2)),y,a) ↔
      nativeMBQCClippedFirst cap a = b ∧ report = a := by
    change ((fun _ : Fin 1 => ((nativeMBQCClippedFirst cap report).toNat : ZMod 2)),y,report) =
      ((fun _ => (b.toNat : ZMod 2)),y,a) ↔ _
    constructor
    · intro h
      have hr : report = a := congrArg (fun p => p.2.2) h
      refine ⟨?_,hr⟩
      have h := congrFun (congrArg Prod.fst h) 0
      simpa only [hBit,hr] using h
    · rintro ⟨hb,hr⟩
      simp only [hr,hb]
  by_cases hr : (fun j : Fin s.outW.length => y s.outW[j.val]) = a <;>
    by_cases hb : nativeMBQCClippedFirst cap a = b <;>
    simp [hSupport,report,hr,hb,answerOperator,reportRows,Matrix.mul_apply]

/-- The actual horizontal raw operator uses the full prover reply, and
only its clipped first bit is compared with the reindexed mask and
decoded outcome. This equality keeps repeated and empty reports. -/
theorem nativeMBQCOriginalHorizontal_eq_rawOperator {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (s : RoundStep n) (cap : ℕ) (physical : cvqcPrivate8_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate8_W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : cvqcPrivate8_W × cvqcPrivate8_W) (d : cvqcPrivate8_W) (rest : Matrix R R ℂ) :
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let chart := nativeMBQCMeasuredChart R
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    nativeMBQCOriginalHorizontalBranch s cap physical K a mode δ key p d rest =
      (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s (List.ofFn (phaseBits δ)) a * K else 0) * old := by
  intro o chart old
  unfold nativeMBQCOriginalHorizontalBranch
  dsimp only
  rw [Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id,cvqcPrivate8_clippedRow_select_raw]

/-- Raw averaging through the measured Pauli twirl may be followed by
any native continuation chosen from the actual public reply and updated
private key. The original pad average and the reindexed density give the
same accepted cross contribution for each output. -/
theorem nativeMBQCOriginalHorizontal_accepted {O A R : Type*} [DecidableEq O] [Fintype A]
    [Fintype R] [DecidableEq R] (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : cvqcPrivate8_W × A ≃ Qubits P.n)
    (K L : Matrix (Qubits P.n) (cvqcPrivate8_W × (Bool × R)) ℂ) (mode : MBQCHorizontalMode)
    (δ : ZMod 8) (key : Key) (rest : Matrix R R ℂ) (ψ φ : cvqcPrivate8_W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Transcript → Str) (output : Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let msg := List.ofFn (phaseBits δ)
    let S := padXT key.1 key.2 ⊗ₖ rest
    let pass (d : cvqcPrivate8_W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
    let localPart (F : cvqcPrivate8_W × (Bool × R) → ℂ) (q : cvqcPrivate8_W × cvqcPrivate8_W) :=
      let input := U *ᵥ F
      decodedCopyVector pass (match mode with
        | .real _ => teleportCopyBranch q input
        | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
    let original (M : Matrix (Qubits P.n) (cvqcPrivate8_W × (Bool × R)) ℂ) (a : Qubits s.outW.length) (p : cvqcPrivate8_W × cvqcPrivate8_W) (d : cvqcPrivate8_W) :=
      let o := mbqcOriginalHorizontalOpening mode δ key p d
      let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
      (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0) * old
    let accept (a : Qubits s.outW.length) := nativeAcceptedOutput P next output start rounds
      (history ++ [(msg,List.ofFn a)])
    (∑ a : Qubits s.outW.length, accept a ((Fintype.card (cvqcPrivate8_W × cvqcPrivate8_W) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate8_W × cvqcPrivate8_W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
        Matrix.vecMulVec (original K a p d *ᵥ ψ) (star (original L a p d *ᵥ φ))))) =
    ∑ a : Qubits s.outW.length, ∑ q : cvqcPrivate8_W × cvqcPrivate8_W,
      accept a ((nativeMBQCPauliRawBranch s cap msg physical (K * V) q a * S) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativeMBQCPauliRawBranch s cap msg physical (L * V) q a * S)ᴴ) := by
  intro chart V U msg S pass localPart original accept
  apply Finset.sum_congr rfl
  intro a _
  rw [← map_sum]
  have h (M : Matrix (Qubits P.n) (cvqcPrivate8_W × (Bool × R)) ℂ) (p : cvqcPrivate8_W × cvqcPrivate8_W) (d : cvqcPrivate8_W) :
      original M a p d = nativeMBQCOriginalHorizontalBranch s cap physical M a mode δ key p d rest :=
    (nativeMBQCOriginalHorizontal_eq_rawOperator s cap physical M a mode δ key p d rest).symm
  simp_rw [h]
  exact congrArg (accept a) (nativeMBQCOriginalHorizontal_twirl s cap physical K L a mode δ key rest ψ φ pass)

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCReferenceInterleave


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate9_W := Fin 1 → ZMod 2

/-- A complete outer Kraus instrument preserves the input reference mass. -/
theorem refMass_complete_outer {I A B C : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq B] [Fintype C]
    (Ω : Matrix A A ℂ) (K : Matrix B A ℂ) (M : I → Matrix C B ℂ) (hM : (∑ i, (M i)ᴴ * M i) = 1) :
    (∑ i, refMass Ω (M i * K)) = refMass Ω K := by
  let X := K * Ω * Kᴴ
  unfold refMass
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  calc
    _ = ∑ i, (((M i)ᴴ * M i) * X).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_mul]
      have hEval : (M i * K) * Ω * (Kᴴ * (M i)ᴴ) = (M i * X) * (M i)ᴴ := by
        unfold X
        simp only [Matrix.mul_assoc]
      rw [hEval,Matrix.trace_mul_comm,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.trace_sum,← Matrix.sum_mul,hM,Matrix.one_mul]

private theorem cvqcPrivate9_refMass_undo_preserves {A B : Type*} [Fintype A] [Fintype B]
    (Ω : Matrix A A ℂ) (K : Matrix B A ℂ) (undo : Matrix A A ℂ)
    (hUndo : undo * Ω * undoᴴ = Ω) : refMass Ω (K * undo) = refMass Ω K := by
  unfold refMass
  rw [Matrix.conjTranspose_mul]
  have h : (K * undo) * Ω * (undoᴴ * Kᴴ) = K * (undo * Ω * undoᴴ) * Kᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h,hUndo]

/-- Each unmeasured step keeps the plaintext width. Its actual raw
reports and any public virtual inverse preserve the carried reference. -/
theorem nativeMBQCUnmeasuredRaw_reference {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (msg : Str) (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ)
    (Ω : Matrix C C ℂ) (plain : C ≃ A)
    (hUndo : undo * (Ω.submatrix plain.symm plain.symm) * undoᴴ = Ω.submatrix plain.symm plain.symm) :
    (∑ a : Qubits s.outW.length, refMass Ω (answerOperator s msg a * (K * undo).submatrix id plain)) =
      refMass (Ω.submatrix plain.symm plain.symm) K := by
  rw [refMass_complete_outer Ω _ _ (answerOperator_gram s msg),refMass_reindex_columns,cvqcPrivate9_refMass_undo_preserves _ _ _ hUndo]

/-- Each measured step consumes one binary plaintext coordinate. Its
raw-response and measured-Pauli refinements preserve the incoming
reference after any public virtual inverse that preserves that reference. -/
theorem nativeMBQCMeasuredRaw_reference {n : ℕ} {A C D : Type*} [Fintype A] [Fintype C] [Fintype D]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate9_W × A ≃ Qubits n) (plain : cvqcPrivate9_W × C ≃ D)
    (K : Matrix (Qubits n) D ℂ) (undo : Matrix D D ℂ) (Ω : Matrix C C ℂ)
    (hUndo : let prior := (((Fintype.card cvqcPrivate9_W : ℂ)⁻¹ • (1 : Matrix cvqcPrivate9_W cvqcPrivate9_W ℂ)) ⊗ₖ Ω).submatrix plain.symm plain.symm
      undo * prior * undoᴴ = prior) :
    (∑ q : cvqcPrivate9_W × cvqcPrivate9_W, ∑ a : Qubits s.outW.length,
      refMass Ω (nativeMBQCPauliRawBranch s cap msg physical ((K * undo).submatrix id plain) q a)) =
      refMass ((((Fintype.card cvqcPrivate9_W : ℂ)⁻¹ • (1 : Matrix cvqcPrivate9_W cvqcPrivate9_W ℂ)) ⊗ₖ Ω).submatrix plain.symm plain.symm) K := by
  rw [nativeMBQCPauliRawBranch_reference]
  exact cvqcPrivate9_refMass_undo_preserves _ _ _ hUndo

/-- A physical preparation step either preserves the live plaintext
register or consumes one measured coordinate. This selects the actual
raw-only or raw-plus-Pauli history type. -/
inductive NativeMBQCReferenceLayout (A B : Type*) where
  | raw (chart : B ≃ A)
  | measured (chart : cvqcPrivate9_W × B ≃ A)

namespace NativeMBQCReferenceLayout

variable {A B : Type*}

abbrev Label : NativeMBQCReferenceLayout A B → Type
  | .raw _ => Unit
  | .measured _ => cvqcPrivate9_W × cvqcPrivate9_W

noncomputable instance labelFintype (L : NativeMBQCReferenceLayout A B) : Fintype L.Label :=
  match L with
  | .raw _ => inferInstanceAs (Fintype Unit)
  | .measured _ => inferInstanceAs (Fintype (cvqcPrivate9_W × cvqcPrivate9_W))

/-- The earlier reference is the successor reference expressed in its
previous coordinate system, with a maximally mixed coordinate restored
only at a measured step. -/
def prior (L : NativeMBQCReferenceLayout A B) (Ω : Matrix B B ℂ) : Matrix A A ℂ :=
  match L with
  | .raw e => Ω.submatrix e.symm e.symm
  | .measured e => ((((Fintype.card cvqcPrivate9_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate9_W cvqcPrivate9_W ℂ)) ⊗ₖ Ω).submatrix e.symm e.symm

def branch {n : ℕ} {C : Type*} [Fintype C] [Fintype A]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (physical : cvqcPrivate9_W × C ≃ Qubits n) (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ)
    (q : L.Label) (a : Qubits s.outW.length) : Matrix (Qubits n) B ℂ :=
  match L with
  | .raw e => answerOperator s msg a * (K * undo).submatrix id e
  | .measured e => nativeMBQCPauliRawBranch s cap msg physical ((K * undo).submatrix id e) q a

theorem branch_reference {n : ℕ} {C : Type*} [Fintype C] [Fintype A] [Fintype B]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate9_W × C ≃ Qubits n)
    (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ) (Ω : Matrix B B ℂ)
    (hUndo : undo * L.prior Ω * undoᴴ = L.prior Ω) :
    (∑ q : L.Label, ∑ a : Qubits s.outW.length, refMass Ω (L.branch s cap msg physical K undo q a)) =
      refMass (L.prior Ω) K := by
  cases L with
  | raw e =>
    change (∑ _ : Unit, ∑ a, refMass Ω (answerOperator s msg a * (K * undo).submatrix id e)) = _
    rw [Fintype.sum_unique]
    exact nativeMBQCUnmeasuredRaw_reference s msg K undo Ω e hUndo
  | measured e =>
    exact nativeMBQCMeasuredRaw_reference s cap msg physical e K undo Ω hUndo

end NativeMBQCReferenceLayout

abbrev NativeMBQCInterleavedHistory {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) : ℕ → Type
  | 0 => Unit
  | k+1 => NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length)

noncomputable instance nativeMBQCInterleavedHistoryFintype {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) :
    (k : ℕ) → Fintype (NativeMBQCInterleavedHistory step layout k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (NativeMBQCInterleavedHistory step layout k)
      ((layout k).Label × Qubits (step k).outW.length) (nativeMBQCInterleavedHistoryFintype step layout k) inferInstance

/-- The virtual measured labels never enter the classical adaptive
prover transcript. All previous raw reply bits remain available. -/
def nativeMBQCInterleavedTranscript {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (history : Transcript) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k → Transcript
  | 0, _ => history
  | k+1, (h,_,a) =>
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    tr ++ [(next tr,List.ofFn a)]

/-- Follow the actual public chronology, moving each published inverse
into the carried ciphertext operator before refining the raw response. -/
def nativeMBQCInterleavedOperator {n : ℕ} {C : Type*} [Fintype C] {D : ℕ → Type*} [∀ k,Fintype (D k)]
    (step : ℕ → RoundStep n) (cap : ℕ) (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (next : Transcript → Str) (history : Transcript) (physical : ℕ → cvqcPrivate9_W × C ≃ Qubits n)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k → Matrix (Qubits n) (D k) ℂ
  | 0, _ => initial
  | k+1, (h,q,a) =>
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedOperator step cap layout next history physical undo initial k h
    (layout k).branch (step k) cap (next tr) (physical k) K (undo k tr) q a

/-- Summing all measured and unmeasured refinements of the adaptive
history preserves one common initial reference, provided each public
inverse preserves its current reference. -/
theorem nativeMBQCInterleavedOperator_reference {n : ℕ} {C : Type*} [Fintype C]
    {D : ℕ → Type*} [∀ k,Fintype (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str)
    (history : Transcript) (physical : ℕ → cvqcPrivate9_W × C ≃ Qubits n)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ)
    (Ω : (k : ℕ) → Matrix (D k) (D k) ℂ) (limit : ℕ)
    (hRef : ∀ k < limit, (layout k).prior (Ω (k+1)) = Ω k)
    (hUndo : ∀ k < limit, ∀ tr, undo k tr * Ω k * (undo k tr)ᴴ = Ω k) (k : ℕ) (hk : k ≤ limit) :
    ∑ h : NativeMBQCInterleavedHistory step layout k,
      refMass (Ω k) (nativeMBQCInterleavedOperator step cap layout next history physical undo initial k h) =
        refMass (Ω 0) initial := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) initial) = _
    exact Fintype.sum_unique _
  | succ k ih =>
    have hlt : k < limit := by omega
    rw [← ih hlt.le]
    change (∑ p : NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedOperator step cap layout next history physical undo initial k h
    change (∑ q : (layout k).Label, ∑ a : Qubits (step k).outW.length,
      refMass (Ω (k+1)) ((layout k).branch (step k) cap (next tr) (physical k) K (undo k tr) q a)) =
      refMass (Ω k) K
    rw [(layout k).branch_reference _ _ _ _ K (undo k tr) (Ω (k+1)) (by rw [hRef k hlt]; exact hUndo k hlt tr),
      hRef k hlt]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCUndoReference


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

noncomputable section

private theorem cvqcPrivate10_rightGram_mul {D : Type*} [Fintype D] [DecidableEq D] (A B : Matrix D D ℂ)
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A*B)*(A*B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᴴ, hB, Matrix.one_mul, hA]

private theorem cvqcPrivate10_rightGram_tensor {D R : Type*} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : Matrix D D ℂ) (B : Matrix R R ℂ)
    (hA : A * Aᴴ = 1) (hB : B * Bᴴ = 1) : (A ⊗ₖ B)*(A ⊗ₖ B)ᴴ = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hA, hB, Matrix.one_kronecker_one]

private theorem cvqcPrivate10_rightGram_pow {D : Type*} [Fintype D] [DecidableEq D] (A : Matrix D D ℂ)
    (hA : A * Aᴴ = 1) (m : ℕ) : A^m*(A^m)ᴴ = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simpa only [pow_succ] using cvqcPrivate10_rightGram_mul _ _ ih hA

private theorem cvqcPrivate10_hadamard_rightGram : hadamard * hadamardᴴ = 1 := by
  have h : hadamardᴴ = hadamard := by
    ext x y
    cases x <;> cases y <;> simp [hadamard, Matrix.conjTranspose_apply]
  rw [h,hadamard_mul_self]

private theorem cvqcPrivate10_gateT_rightGram : gateT * gateTᴴ = 1 := by
  have h : eighthRoot * star eighthRoot = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,eighthRoot_norm,one_pow,Complex.ofReal_one]
  dsimp only [eighthRoot] at h
  ext x y
  cases x <;> cases y <;> simp [gateT,Matrix.mul_apply]
  exact h

private theorem cvqcPrivate10_controlledZ_rightGram : controlled pauliZ * (controlled pauliZ)ᴴ = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled,pauliZ,Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.mul_apply,Fintype.sum_prod_type]

/-- The inverse of the published horizontal instruction is unitary
before extending it by identities on the remaining ciphertext. -/
theorem mbqcHorizontalKnownUndo_rightGram (δ : ZMod 8) :
    mbqcHorizontalKnownUndo δ * (mbqcHorizontalKnownUndo δ)ᴴ = 1 := by
  unfold mbqcHorizontalKnownUndo
  apply cvqcPrivate10_rightGram_mul _ _ cvqcPrivate10_controlledZ_rightGram
  apply cvqcPrivate10_rightGram_tensor
  · exact cvqcPrivate10_rightGram_mul _ _ (cvqcPrivate10_rightGram_pow gateT cvqcPrivate10_gateT_rightGram _) cvqcPrivate10_hadamard_rightGram
  · simp

/-- The local plaintext horizontal gate preserves the full amplitude
before the measured coordinate is read into the private record. -/
theorem mbqcHorizontalKnownTransform_rightGram (γ : ZMod 8) :
    mbqcHorizontalKnownTransform γ * (mbqcHorizontalKnownTransform γ)ᴴ = 1 := by
  unfold mbqcHorizontalKnownTransform
  apply cvqcPrivate10_rightGram_mul _ _ _ cvqcPrivate10_controlledZ_rightGram
  apply cvqcPrivate10_rightGram_tensor
  · exact cvqcPrivate10_rightGram_mul _ _ cvqcPrivate10_hadamard_rightGram (cvqcPrivate10_rightGram_pow gateT cvqcPrivate10_gateT_rightGram _)
  · simp

/-- Acting on only the encrypted data preserves its uniform reference
for any fixed spectator density, also for entangled memory later. -/
theorem nativeMeasuredUniformReference_unitary {D R : Type*}
    [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (U : Matrix D D ℂ) (hU : U * Uᴴ = 1) (ρ : Matrix R R ℂ) :
    let E := U ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := D) ρ
    E * Ω * Eᴴ = Ω := by
  intro E Ω
  unfold E Ω nativeMeasuredUniformReference
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul,hU]
  ext ⟨x,r⟩ ⟨y,t⟩
  by_cases hxy : x = y <;> simp [Matrix.smul_apply,hxy]


/-- The known vertical CZ preserves the same uniform reference when the
physical ciphertext operator is changed to account for that round. -/
theorem nativeMBQCVerticalUndo_reference {R : Type*} [Fintype R] [DecidableEq R] (ρ : Matrix R R ℂ) :
    let E := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := Bool × Bool) ρ
    E * Ω * Eᴴ = Ω :=
  nativeMeasuredUniformReference_unitary _ cvqcPrivate10_controlledZ_rightGram ρ

/-- Inverting the public terminal correction preserves the reference on
the encrypted output and every retained auxiliary state. -/
theorem nativeMBQCDowngradeUndo_reference {R : Type*} [Fintype R] [DecidableEq R]
    (τ : ZMod 4) (ρ : Matrix R R ℂ) :
    let E := (gateT ^ (-(τ.val : ZMod 8)).val) ⊗ₖ (1 : Matrix R R ℂ)
    let Ω := nativeMeasuredUniformReference (A := Bool) ρ
    E * Ω * Eᴴ = Ω :=
  nativeMeasuredUniformReference_unitary _ (cvqcPrivate10_rightGram_pow gateT cvqcPrivate10_gateT_rightGram _) ρ

/-- The public inverse at a measured horizontal edge preserves precisely
the uniform reference after changing to its native binary chart. -/
theorem nativeMBQCHorizontalUndo_reference {R : Type*} [Fintype R] [DecidableEq R]
    (δ : ZMod 8) (ρ : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let E := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let Ω := (nativeMeasuredUniformReference (A := Bool × Bool) ρ).submatrix chart chart
    E * Ω * Eᴴ = Ω := by
  intro chart E Ω
  have h := nativeMeasuredUniformReference_unitary (mbqcHorizontalKnownUndo δ)
    (mbqcHorizontalKnownUndo_rightGram δ) ρ
  dsimp only at h
  unfold E Ω
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h]

private abbrev cvqcPrivate10_W := Fin 1 → ZMod 2

/-- The binary measured chart restores one maximally mixed input qubit
to the surviving maximally mixed successor, with exactly the same
normalization as the chronological reference. -/
theorem nativeMBQCMeasuredChart_uniformReference {R : Type*} [Fintype R] (ρ : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    (nativeMeasuredUniformReference (A := Bool × Bool) ρ).submatrix chart chart =
      (((Fintype.card cvqcPrivate10_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate10_W cvqcPrivate10_W ℂ)) ⊗ₖ nativeMeasuredUniformReference (A := Bool) ρ := by
  exact (nativeMeasuredUniformReference_split nativeMBQCMeasuredPair ρ).symm


/-- The horizontal inverse therefore preserves the exact prior reference
required by a genuinely consumed measured row. -/
theorem nativeMBQCHorizontalUndo_measuredReference {R : Type*} [Fintype R] [DecidableEq R]
    (δ : ZMod 8) (ρ : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let E := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let Ω := (((Fintype.card cvqcPrivate10_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate10_W cvqcPrivate10_W ℂ)) ⊗ₖ nativeMeasuredUniformReference (A := Bool) ρ
    E * Ω * Eᴴ = Ω := by
  intro chart E Ω
  have h := nativeMBQCHorizontalUndo_reference δ ρ
  dsimp only at h
  rw [nativeMBQCMeasuredChart_uniformReference] at h
  exact h

end

end QSampVerif.NativeFixedTranscript

end


