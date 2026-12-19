-- Prove2me | Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
-- name    : CVQC_QuantumCircuits_24f3c66b91
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:55:09.020177+00:00
-- url     : https://prove2.me/theorems/863d2dfa-e356-59cd-aa02-15db8ddd4422
-- title:
--   Packet Accepted Actual
-- statement:
--   - **Packet Accepted Actual.** One fixed native report path. The payloads are the original message and the complete original reply at each physical cut.
--   - **Packet Original Pad Replay.** The actual arbitrary-prover raw suffix, averaged over the original reindexed pad tape, is a sum of chronological Pauli diagonals. The input pad need only be identified through its genuine local physical transports and its actual surviving keys at the last cut.
--   - **Packet Complete Paths.** All original recorded replies have the full length of their actual native step, whenever those steps exist.
--   - **Packet Mask Split.** Split the original tape at the indicated absolute read boundary.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativePacketAcceptedActual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketAcceptedActual.lean), [Lem_QSampVerif_NativePacketOriginalPadReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketOriginalPadReplay.lean), [Lem_QSampVerif_NativePacketCompletePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketCompletePaths.lean), [Lem_QSampVerif_NativePacketMaskSplit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketMaskSplit.lean), [Lem_QSampVerif_NativeArenaObservedCounters](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeArenaObservedCounters.lean), [Lem_QSampVerif_NativeFourFramedSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourFramedSuffix.lean), [Lem_QSampVerif_NativePacketCoherentSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketCoherentSuffix.lean), [Lem_QSampVerif_NativePacketCoherentFinish](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketCoherentFinish.lean), [Lem_QSampVerif_NativePacketCoherentHistories](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketCoherentHistories.lean), [Lem_QSampVerif_NativeFourFramedHistories](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourFramedHistories.lean), [Lem_QSampVerif_NativeFourFramedVariableHistories](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourFramedVariableHistories.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketAcceptedActual.lean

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

import Definitions.hex_8e.hex_4b.Def_CVQC_Authentication_b90d056b27
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_2a.hex_28.Def_CVQC_StatePreparation_2b8cc07fb3
import Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_58.hex_9f.Def_CVQC_QuantumCircuits_78a26fb0a2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketAcceptedActual


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9200
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix Classical

/-- One fixed native report path. The payloads are the original message
and the complete original reply at each physical cut. -/
structure NativePacketReadPath (n : ℕ) (m : ℕ → ℕ) where
  step : ℕ → RoundStep n
  msg : ℕ → Str
  raw : ∀ k, Qubits (step k).outW.length
  select : ∀ k, Qubits (step k).outW.length → NativeMeasuredWord (m k)
  accept : ∀ k, Finset (NativeMeasuredWord (m k))

def NativePacketReadPath.records {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m) :
    ℕ → ℕ → List (RoundRecord n)
  | _,0 => []
  | k,h+1 => (some (R.step k),R.msg k,List.ofFn (R.raw k)) :: R.records (k+1) h

def NativePacketReadPath.passes {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m) :
    (k h : ℕ) → FutureUseMasks m k h → Prop
  | _,0,_ => True
  | k,h+1,(p,tail) => (R.select k (R.raw k)+p.1 ∈ R.accept k) ∧ R.passes (k+1) h tail

/-- Before twirling, the guarded physical packet suffix is exactly the
original sequence of native reply projections. -/
theorem NativePacketReadPath.physicalSuffix_eq_replay {n : ℕ} {m : ℕ → ℕ}
    (R : NativePacketReadPath n m) (k h : ℕ) (pad : FutureUseMasks m k h) (ψ : QState n) :
    let φ := (R.records k h).foldl replayRecord ψ
    nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h pad (Matrix.vecMulVec ψ (star ψ)) =
      if R.passes k h pad then Matrix.vecMulVec φ (star φ) else 0 := by
  induction h generalizing k ψ with
  | zero =>
    simp only [nativePacketPhysicalSuffix,LinearMap.id_apply,NativePacketReadPath.records,List.foldl_nil,
      NativePacketReadPath.passes,if_true]
  | succ h ih =>
    obtain ⟨p,tail⟩ := pad
    rw [nativePacketPhysicalSuffix]
    let K := answerOperator (R.step k) (R.msg k) (R.raw k)
    let next := rawResponse (some (R.step k)) (R.msg k) (List.ofFn (R.raw k)) ψ
    have hNext : K *ᵥ ψ = next :=
      (answerOperator_apply _ _ _ _).trans (rawResponse_reply (some (R.step k)) _ _ _).symm
    by_cases hp : R.select k (R.raw k)+p.1 ∈ R.accept k
    · rw [if_pos hp,LinearMap.comp_apply]
      change nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept (k+1) h tail
        (physicalConjugation K (Matrix.vecMulVec ψ (star ψ))) = _
      rw [physicalConjugation_dyad,hNext,ih (k+1) tail next]
      simp only [NativePacketReadPath.passes,hp,true_and,NativePacketReadPath.records,List.foldl_cons,next,replayRecord]
    · simp only [LinearMap.zero_apply,NativePacketReadPath.passes,hp,false_and,if_false]

/-- Two later linear readouts that agree on an accepted private branch
give the same contribution from its physical path instrument. -/
theorem NativePacketReadPath.physicalSuffix_readout_congr {n : ℕ} {m : ℕ → ℕ} {A : Type*}
    [AddCommMonoid A] [Module ℂ A] (R : NativePacketReadPath n m) (k h : ℕ)
    (pad : FutureUseMasks m k h) (ψ : QState n)
    (left right : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] A)
    (hReadout : R.passes k h pad → left = right) :
    let ρ := nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h pad (Matrix.vecMulVec ψ (star ψ))
    left ρ = right ρ := by
  intro ρ
  by_cases hp : R.passes k h pad
  · rw [hReadout hp]
  · have hZero : ρ = 0 := (R.physicalSuffix_eq_replay k h pad ψ).trans (if_neg hp)
    rw [hZero,map_zero,map_zero]

/-- Apply the exact packet replay to an original arbitrary prover path.
A successful physical verification check is an equality on that actual
public trace, with the same literal message and reply bytes at every cut. -/
theorem NativePacketReadPath.physicalSuffix_eq_adaptivePath {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (start h : ℕ) (initial : Transcript)
    (a : Path P start h) (R : NativePacketReadPath P.n m) (pad : FutureUseMasks m 0 h)
    (ψ : QState P.n) (checks : Transcript → Prop)
    (hRecord : adaptiveRecords P next start h a initial = R.records 0 h)
    (hPass : R.passes 0 h pad ↔ checks (adaptivePath P next start h a initial ψ).1) :
    let leaf := adaptivePath P next start h a initial ψ
    nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept 0 h pad (Matrix.vecMulVec ψ (star ψ)) =
      if checks leaf.1 then Matrix.vecMulVec leaf.2 (star leaf.2) else 0 := by
  intro leaf
  rw [R.physicalSuffix_eq_replay,if_congr hPass rfl rfl]
  have hLeaf := congrArg Prod.snd (adaptivePath_eq_replay P next start h a initial ψ)
  change leaf.2 = (adaptiveRecords P next start h a initial).foldl replayRecord ψ at hLeaf
  rw [hRecord] at hLeaf
  rw [hLeaf]

private theorem cvqcPrivate1_nativePacketTrace_dyad {n : ℕ} (ψ : QState n) :
    (Matrix.vecMulVec ψ (star ψ)).trace.re = bornWeight ψ := by
  simp only [Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- A pure input's forward trace on a fixed native Kraus path equals
its original Born weight, without any normalization of the branch. -/
theorem adaptivePathKraus_trace_dyad (P : Prover) (next : Transcript → Str)
    (start count : ℕ) (a : Path P start count) (past : Transcript) (ψ : QState P.n) :
    let K := adaptivePathKraus P next start count a past
    (K * Matrix.vecMulVec ψ (star ψ) * Kᴴ).trace.re = bornWeight (adaptivePath P next start count a past ψ).2 := by
  intro K
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  exact (cvqcPrivate1_nativePacketTrace_dyad (K *ᵥ ψ)).trans (congrArg bornWeight (adaptivePathKraus_apply P next start count a past ψ))

/-- Split the actual accepted output of the arbitrary prover into its
literal physical packet paths. Each path uses its original transcript,
chosen verified cuts and exact private decoder fibers. -/
theorem nativeAcceptedOutput_eq_packetPhysicalPaths {O : Type*} [DecidableEq O] {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start h : ℕ) (initial : Transcript) (ψ : QState P.n) (o : O)
    (R : Path P start h → NativePacketReadPath P.n m)
    (pad : Path P start h → FutureUseMasks m 0 h)
    (hRecord : ∀ a, adaptiveRecords P next start h a initial = (R a).records 0 h)
    (hPass : ∀ a, (R a).passes 0 h (pad a) ↔ output (adaptivePath P next start h a initial ψ).1 = some o) :
    (nativeAcceptedOutput P next output start h initial (Matrix.vecMulVec ψ (star ψ)) o).re =
      ∑ a : Path P start h, let Q := R a
        ((nativePacketPhysicalSuffix m Q.step Q.msg Q.raw Q.select Q.accept 0 h (pad a))
          (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [nativeAcceptedOutput_dyad]
  change runFrom (adaptiveParty next (fun tr => some [decide (output tr = some o)])) P (some [true])
    start h initial ψ = _
  rw [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next start h a initial ψ
  have hPath := NativePacketReadPath.physicalSuffix_eq_adaptivePath P next start h initial a (R a) (pad a) ψ
    (fun tr => output tr = some o) (hRecord a) (hPass a)
  dsimp only at hPath ⊢
  rw [hPath]
  by_cases hOut : output (adaptivePath P next start h a initial ψ).1 = some o
  · rw [if_pos (by simp [hOut]),if_pos hOut,cvqcPrivate1_nativePacketTrace_dyad]
  · simp [hOut]

/-- Missing native rounds and short replies can simply have no packet
chart. Such paths contribute zero if the original verifier rejects them.
Every represented path retains all its original replies. -/
theorem nativeAcceptedOutput_eq_optionalPacketPhysicalPaths {O : Type*} [DecidableEq O] {m : ℕ → ℕ}
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start h : ℕ) (initial : Transcript) (ψ : QState P.n) (o : O)
    (R : Path P start h → Option (NativePacketReadPath P.n m))
    (pad : Path P start h → FutureUseMasks m 0 h)
    (hReject : ∀ a, R a = none → output (adaptivePath P next start h a initial ψ).1 ≠ some o)
    (hRecord : ∀ a Q, R a = some Q → adaptiveRecords P next start h a initial = Q.records 0 h)
    (hPass : ∀ a Q, R a = some Q → (Q.passes 0 h (pad a) ↔ output (adaptivePath P next start h a initial ψ).1 = some o)) :
    (nativeAcceptedOutput P next output start h initial (Matrix.vecMulVec ψ (star ψ)) o).re =
      ∑ a : Path P start h, (R a).elim 0 fun Q =>
        ((nativePacketPhysicalSuffix m Q.step Q.msg Q.raw Q.select Q.accept 0 h (pad a))
          (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [nativeAcceptedOutput_dyad]
  change runFrom (adaptiveParty next (fun tr => some [decide (output tr = some o)])) P (some [true])
    start h initial ψ = _
  rw [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next start h a initial ψ
  change (if some [decide (output leaf.1 = some o)] = some [true] then bornWeight leaf.2 else 0) = _
  cases he : R a with
  | none =>
    have hn : output (adaptivePath P next start h a initial ψ).1 ≠ some o := hReject a he
    simp [leaf,hn]
  | some Q =>
    simp only [Option.elim_some]
    have hPath := NativePacketReadPath.physicalSuffix_eq_adaptivePath P next start h initial a Q (pad a) ψ
      (fun tr => output tr = some o) (hRecord a Q he) (hPass a Q he)
    dsimp only at hPath
    rw [hPath]
    by_cases hOut : output (adaptivePath P next start h a initial ψ).1 = some o
    · rw [if_pos (by simp [leaf,hOut]),if_pos hOut,cvqcPrivate1_nativePacketTrace_dyad]
    · simp [leaf,hOut]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketOriginalPadReplay


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate2_Wd (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate2_Pk (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate2_Wd m k × cvqcPrivate2_Wd m k

theorem nativePacketInputPad_tensor {m : ℕ} {R : Type*} [Fintype R]
    (p : NativeMeasuredWord m × NativeMeasuredWord m) (S : Matrix R R ℂ) :
    nativePacketInputPad p * ((1 : Matrix (NativeMeasuredWord m) (NativeMeasuredWord m) ℂ) ⊗ₖ S) =
      wordPadMatrix p ⊗ₖ S := by
  have h : nativePacketInputPad p = wordPadMatrix p ⊗ₖ (1 : Matrix R R ℂ) := by
    ext x y
    rcases x with ⟨x,r⟩
    rcases y with ⟨y,s⟩
    simp only [nativePacketInputPad,Matrix.of_apply,Matrix.kroneckerMap_apply,wordPadMatrix_entry,Matrix.one_apply]
    by_cases hy : y = x+p.1 <;> by_cases hs : r = s <;> simp [Prod.ext_iff,hy,hs,eq_comm]
  rw [h,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

/-- The actual arbitrary-prover raw suffix, averaged over the original
reindexed pad tape, is a sum of chronological Pauli diagonals. The input
pad need only be identified through its genuine local physical transports
and its actual surviving keys at the last cut. -/
theorem NativePacketReadPath.physicalSuffix_directOriginalPads {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (cvqcPrivate2_Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
        (amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)))) =
    nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ := by
  let Q := backwardLoadedPads m C W U terminal
  have hId (p : FutureUseMasks m k h) :
      amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)) = amplitudeDensity (G *ᵥ (Q k h p *ᵥ ψ)) := by
    obtain ⟨phase,he⟩ := backwardLoadedPads_identify m W U (P p) terminal k h p hW (hLocal p)
    rw [he,Matrix.smul_mulVec,Matrix.mulVec_smul,amplitudeDensity_sign]
  simp only [hId]
  refine nativePacketPhysicalSuffix_eq_directTwirled m R.step R.msg R.raw R.select R.accept U
    (fun j => (W j)ᴴ) Q (fun _ _ _ _ => 0) ?_ k h G ψ
  intro i j p rest φ
  simp only [PauliBinary.sign_zero,one_smul]
  change (((W i)ᴴ * (wordPadMatrix p ⊗ₖ Q (i+1) j rest)) * U i) *ᵥ φ =
    (W i)ᴴ *ᵥ (nativePacketInputPad p *ᵥ
      (((1 : Matrix (cvqcPrivate2_Wd m i) (cvqcPrivate2_Wd m i) ℂ) ⊗ₖ Q (i+1) j rest) *ᵥ (U i *ᵥ φ)))
  simp only [Matrix.mulVec_mulVec]
  rw [← Matrix.mul_assoc (nativePacketInputPad p),nativePacketInputPad_tensor,Matrix.mul_assoc]

theorem NativePacketReadPath.physicalSuffix_originalPads {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Wd m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (cvqcPrivate2_Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ p : FutureUseMasks m k h, nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
        (amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)))) =
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ := by
  simpa only [nativePacketTwirledSuffix_eq_direct] using R.physicalSuffix_directOriginalPads W U terminal k h P hW hLocal G ψ

private theorem cvqcPrivate2_nativePacket_originalTrace {n : ℕ} (ξ : QState n) :
    (amplitudeDensity ξ).trace.re = bornWeight ξ := by
  simp only [amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The actual Born weight on the complete native raw transcript is the
trace of the exact Pauli expansion. The original arbitrary prover replies
are replayed with their full widths and the original messages. -/
theorem NativePacketReadPath.bornReplay_directOriginalPads {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (cvqcPrivate2_Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℝ)⁻¹ *
      (∑ p : FutureUseMasks m k h, if R.passes k h p then
        bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
    (nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ).trace.re := by
  have hh := congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => M.trace.re)
    (R.physicalSuffix_directOriginalPads W U terminal k h P hW hLocal G ψ)
  have hTerm (p : FutureUseMasks m k h) :
      (nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
        (amplitudeDensity (G *ᵥ (P p k *ᵥ ψ)))).trace.re =
      if R.passes k h p then bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0 := by
    change (nativePacketPhysicalSuffix m R.step R.msg R.raw R.select R.accept k h p
      (Matrix.vecMulVec (G *ᵥ (P p k *ᵥ ψ)) (star (G *ᵥ (P p k *ᵥ ψ))))).trace.re = _
    rw [R.physicalSuffix_eq_replay]
    split
    · exact cvqcPrivate2_nativePacket_originalTrace _
    · simp only [Matrix.trace_zero,Complex.zero_re]
  simpa only [Matrix.trace_smul,Matrix.trace_sum,smul_eq_mul,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.re_sum,hTerm] using hh

theorem NativePacketReadPath.bornReplay_originalPads {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Wd m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (cvqcPrivate2_Wd m k × C (k+1)) (C k) ℂ)
    (terminal : ∀ k, Matrix (C k) (C k) ℂ) (k h : ℕ)
    (P : FutureUseMasks m k h → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : FutureUseMasks m k h, loadedPadTransportAlong m C W U (P p) terminal k h p)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℝ)⁻¹ *
      (∑ p : FutureUseMasks m k h, if R.passes k h p then
        bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
    (nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun j => (W j)ᴴ)
      terminal k h G ψ).trace.re := by
  simpa only [nativePacketTwirledSuffix_eq_direct] using R.bornReplay_directOriginalPads W U terminal k h P hW hLocal G ψ

/-- The uniform original key average can be taken before any coordinate
change. An exact tape equivalence and original physical transports suffice
to evaluate it on the complete native raw path. -/
theorem NativePacketReadPath.bornReplay_directEquivOriginalPads {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {O S : Type*} [Fintype O] [Fintype S] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (cvqcPrivate2_Wd m k × C (k+1)) (C k) ℂ)
    (k h : ℕ) (E : O ≃ FutureUseMasks m k h × S)
    (P : O → ∀ j, Matrix (C j) (C j) ℂ) (terminal : S → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : O, loadedPadTransportAlong m C W U (P p) (terminal (E p).2) k h (E p).1)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card O : ℝ)⁻¹ * (∑ p : O, if R.passes k h (E p).1 then
      bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        (nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
          (terminal s) k h G ψ).trace.re := by
  let f (q : FutureUseMasks m k h × S) : ℝ := if R.passes k h q.1 then
    bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P (E.symm q) k *ᵥ ψ))) else 0
  have hTerm (s : S) : (Fintype.card (FutureUseMasks m k h) : ℝ)⁻¹ * ∑ q, f (q,s) =
      (nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun j => (W j)ᴴ)
        (terminal s) k h G ψ).trace.re := by
    exact R.bornReplay_directOriginalPads W U (terminal s) k h (fun q => P (E.symm (q,s))) hW
      (fun q => by simpa only [Equiv.apply_symm_apply] using hLocal (E.symm (q,s))) G ψ
  have hReindex : (∑ p : O, if R.passes k h (E p).1 then
      bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
      ∑ q : FutureUseMasks m k h × S, f q := by
    simpa only [f,Equiv.symm_apply_apply] using (E.sum_comp f)
  rw [hReindex,Fintype.card_congr E,Fintype.sum_prod_type,Finset.sum_comm,Fintype.card_prod,Nat.cast_mul,
    mul_inv_rev,mul_assoc,Finset.mul_sum]
  exact congrArg ((Fintype.card S : ℝ)⁻¹ * ·) (Finset.sum_congr rfl (fun s _ => hTerm s))

theorem NativePacketReadPath.bornReplay_equivOriginalPads {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {O S : Type*} [Fintype O] [Fintype S] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Wd m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (cvqcPrivate2_Wd m k × C (k+1)) (C k) ℂ)
    (k h : ℕ) (E : O ≃ FutureUseMasks m k h × S)
    (P : O → ∀ j, Matrix (C j) (C j) ℂ) (terminal : S → ∀ j, Matrix (C j) (C j) ℂ)
    (hW : ∀ i, k ≤ i → i < k+h → (W i)ᴴ * W i = 1)
    (hLocal : ∀ p : O, loadedPadTransportAlong m C W U (P p) (terminal (E p).2) k h (E p).1)
    (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card O : ℝ)⁻¹ * (∑ p : O, if R.passes k h (E p).1 then
      bornWeight ((R.records k h).foldl replayRecord (G *ᵥ (P p k *ᵥ ψ))) else 0) =
      (Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        (nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun j => (W j)ᴴ)
          (terminal s) k h G ψ).trace.re := by
  simpa only [nativePacketTwirledSuffix_eq_direct] using R.bornReplay_directEquivOriginalPads W U k h E P terminal hW hLocal G ψ

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketCompletePaths


set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection

private def cvqcPrivate3_completeRoundRecord {n : ℕ} (r : RoundRecord n) : Prop :=
  ∃ step, r.1 = some step ∧ r.2.2.length = step.outW.length

private theorem cvqcPrivate3_reply_length_some {n : ℕ} {s : Option (RoundStep n)} {step : RoundStep n}
    (he : s = some step) (q : Outcome s) : (reply s q).length = step.outW.length := by
  cases he
  exact List.length_ofFn

/-- All original recorded replies have the full length of their actual
native step, whenever those steps exist. -/
private theorem cvqcPrivate3_adaptiveRecords_complete {P : Prover} (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (hLen : start+h ≤ P.steps.length) :
    (adaptiveRecords P next start h a tr).length = h ∧
      ∀ r ∈ adaptiveRecords P next start h a tr, cvqcPrivate3_completeRoundRecord r := by
  induction h generalizing start tr with
  | zero => simp [adaptiveRecords]
  | succ h ih =>
    obtain ⟨q,tail⟩ := a
    let s := P.steps[start]?
    let head := (next tr,reply s q)
    change ((s,head) :: adaptiveRecords P next (start+1) h tail (tr++[head])).length = h+1 ∧ _
    have hTail := ih (start+1) tail (tr++[head]) (by omega)
    rw [List.length_cons,hTail.1]
    refine ⟨rfl,?_⟩
    intro r hr
    change r ∈ (s,head) :: adaptiveRecords P next (start+1) h tail (tr++[head]) at hr
    rw [List.mem_cons] at hr
    rcases hr with rfl | hr
    · have hs : start < P.steps.length := by omega
      obtain ⟨step,he⟩ : ∃ step, s = some step := ⟨P.steps[start]'hs,List.getElem?_eq_getElem hs⟩
      exact ⟨step,he,cvqcPrivate3_reply_length_some he q⟩
    · exact hTail.2 r hr

/-- An arbitrary complete native record reconstructed from its literal
step and raw reply fields. Outside the finite observed window no reply
is read. -/
structure NativePacketPathFields (n : ℕ) where
  step : ℕ → RoundStep n
  msg : ℕ → Str
  raw : ∀ k, Qubits (step k).outW.length

def NativePacketPathFields.record {n : ℕ} (S : NativePacketPathFields n) (k : ℕ) : RoundRecord n :=
  (some (S.step k), S.msg k, List.ofFn (S.raw k))

private def NativePacketPathFields.cvqcPrivate3_fromRecords {n : ℕ} (tr : List (RoundRecord n)) : NativePacketPathFields n :=
  let r (k : ℕ) := tr.getD k (none,[],[])
  let step (k : ℕ) := (r k).1.getD ⟨[],[],[]⟩
  ⟨step, fun k => (r k).2.1, fun k i => (r k).2.2.getD i.val false⟩

private theorem NativePacketPathFields.cvqcPrivate3_record_fromRecords {n : ℕ} (tr : List (RoundRecord n))
    (k : Fin tr.length) (h : cvqcPrivate3_completeRoundRecord tr[k]) :
    (NativePacketPathFields.cvqcPrivate3_fromRecords tr).record k = tr[k] := by
  obtain ⟨s,hStep,hReply⟩ := h
  let r := tr[k]
  have hr : tr.getD k.val (none,[],[]) = r := List.getD_eq_getElem _ _ k.isLt
  have hf : ((NativePacketPathFields.cvqcPrivate3_fromRecords tr).step k) = s := by
    change (tr.getD k.val (none,[],[])).1.getD ⟨[],[],[]⟩ = _
    rw [hr,hStep]
    rfl
  have hMsg : (NativePacketPathFields.cvqcPrivate3_fromRecords tr).msg k = r.2.1 := congrArg (fun a => a.2.1) hr
  have hRaw : (List.ofFn ((NativePacketPathFields.cvqcPrivate3_fromRecords tr).raw k)) = r.2.2 := by
    apply List.ext_getElem
    · rw [List.length_ofFn,hf]
      exact hReply.symm
    · intro i hi hi'
      rw [List.getElem_ofFn]
      change ((tr.getD k.val (none,[],[])).2.2).getD i false = _
      rw [hr,List.getD_eq_getElem _ _ hi']
  exact Prod.ext ((congrArg some hf).trans hStep.symm) (Prod.ext hMsg hRaw)

theorem NativePacketReadPath.records_ofFn {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m) (k h : ℕ) :
    R.records k h = List.ofFn (fun i : Fin h => (some (R.step (k+i)),R.msg (k+i),List.ofFn (R.raw (k+i)))) := by
  induction h generalizing k with
  | zero => simp only [NativePacketReadPath.records,List.ofFn_zero]
  | succ h ih =>
    rw [NativePacketReadPath.records,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [show k+(i.val+1) = k+1+i.val by omega]

/-- Recover the step, message and complete raw response at each original
cut of the arbitrary prover's actual chronological path. -/
def NativePacketPathFields.adaptive (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) : NativePacketPathFields P.n :=
  NativePacketPathFields.cvqcPrivate3_fromRecords (adaptiveRecords P next start h a tr)

/-- The native fields on the suffix of an original joined path use
exactly the predecessor's complete actual transcript. -/
theorem NativePacketPathFields.adaptive_suffix_appendPath (P : Prover) (next : Transcript → Str)
    (start k m : ℕ) (a : Path P start k) (b : Path P (start+k) m) (tr : Transcript) :
    let F := NativePacketPathFields.adaptive P next start (k+m) (appendPath P start k m a b) tr
    let headRecords := adaptiveRecords P next start k a tr
    (⟨fun j => F.step (k+j),fun j => F.msg (k+j),fun j => F.raw (k+j)⟩ : NativePacketPathFields P.n) =
      NativePacketPathFields.adaptive P next (start+k) m b (tr++headRecords.map Prod.snd) := by
  intro F headRecords
  let left := adaptiveRecords P next start (k+m) (appendPath P start k m a b) tr
  let right := adaptiveRecords P next (start+k) m b (tr++headRecords.map Prod.snd)
  have hRecs : left = headRecords ++ right := adaptiveRecords_appendPath P next start k m a b tr
  have hLength : headRecords.length = k := adaptiveRecords_length P next start k a tr
  let empty : RoundRecord P.n := (none,[],[])
  have hAt (j : ℕ) : left.getD (k+j) empty = right.getD j empty := by
    rw [hRecs,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),hLength,Nat.add_sub_cancel_left]
    rfl
  let build (record : ℕ → RoundRecord P.n) : NativePacketPathFields P.n :=
    ⟨fun j => (record j).1.getD ⟨[],[],[]⟩,fun j => (record j).2.1,fun j i => (record j).2.2.getD i.val false⟩
  exact congrArg build (funext hAt)

/-- For a fixed original path, changing the adaptive sender or prior
preserves all scheduled steps and complete raw response words. -/
theorem NativePacketPathFields.adaptive_changeMessage (P : Prover) (next other : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr tr' : Transcript) :
    let X := NativePacketPathFields.adaptive P next start h a tr
    let Y := NativePacketPathFields.adaptive P other start h a tr'
    {X with msg := Y.msg} = Y := by
  intro X Y
  let takeRaw (r : RoundRecord P.n) := (r.1,r.2.2)
  have hRaw : (adaptiveRecords P next start h a tr).map takeRaw =
      (adaptiveRecords P other start h a tr').map takeRaw := by
    induction h generalizing start tr tr' with
    | zero => rfl
    | succ h ih =>
      obtain ⟨a,tail⟩ := a
      simp only [adaptiveRecords,List.map_cons,takeRaw]
      exact congrArg (List.cons (P.steps[start]?,reply P.steps[start]? a)) (ih (start+1) tail _ _)
  let l := adaptiveRecords P next start h a tr
  let r := adaptiveRecords P other start h a tr'
  let fallback : RoundRecord P.n := (none,[],[])
  have he : (fun k => takeRaw (l.getD k fallback)) = (fun k => takeRaw (r.getD k fallback)) := by
    funext k
    have hh := congrArg (fun (q : List (Option (RoundStep P.n) × Str)) => q.getD k (takeRaw fallback)) hRaw
    simpa only [List.getD_map] using hh
  let make (data : ℕ → Option (RoundStep P.n) × Str) (msg : ℕ → Str) : NativePacketPathFields P.n :=
    ⟨fun k => (data k).1.getD ⟨[],[],[]⟩,msg,fun k j => (data k).2.getD j.val false⟩
  change make (fun k => takeRaw (l.getD k fallback)) Y.msg = make (fun k => takeRaw (r.getD k fallback)) Y.msg
  exact congrArg (make · Y.msg) he

/-- The adaptive field reader uses the actual scheduled step, with the
empty response clock only when the original schedule has run out. -/
theorem NativePacketPathFields.adaptive_step (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (k : ℕ) (hk : k < h) :
    (NativePacketPathFields.adaptive P next start h a tr).step k = P.steps[start+k]?.getD ⟨[],[],[]⟩ := by
  let L := adaptiveRecords P next start h a tr
  have hp : k < L.length := (adaptiveRecords_length P next start h a tr).symm ▸ hk
  have hAt := (adaptiveRecords_at P next start h a tr k L[k] (List.getElem?_eq_getElem hp)).1
  change (L.getD k (none,[],[])).1.getD ⟨[],[],[]⟩ = _
  rw [List.getD_eq_getElem _ _ hp,hAt]

/-- At a scheduled native step, the fields recover the original whole
record on the observed adaptive word. -/
theorem NativePacketPathFields.adaptive_record_eq_getD (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (hLen : start+h ≤ P.steps.length) (k : ℕ) (hk : k < h) :
    (NativePacketPathFields.adaptive P next start h a tr).record k =
      (adaptiveRecords P next start h a tr).getD k (none,[],[]) := by
  let rows := adaptiveRecords P next start h a tr
  obtain ⟨hSize,hComplete⟩ := cvqcPrivate3_adaptiveRecords_complete next start h a tr hLen
  have hj : k < rows.length := hSize.symm ▸ hk
  change _ = rows.getD k (none,[],[])
  rw [List.getD_eq_getElem _ _ hj]
  exact NativePacketPathFields.cvqcPrivate3_record_fromRecords rows ⟨k,hj⟩ (hComplete _ (List.getElem_mem hj))

/-- The packet field reader has the same complete raw reply as the
literal adaptive path, including its empty reply at a missing step. -/
theorem NativePacketPathFields.adaptive_raw_at (P : Prover) (next : Transcript → Str) (start h : ℕ)
    (a : Path P start h) (tr : Transcript) (k : ℕ) (hk : k < h) :
    let full := tr ++ (adaptiveRecords P next start h a tr).map Prod.snd
    List.ofFn ((NativePacketPathFields.adaptive P next start h a tr).raw k) =
      (full.getD (tr.length+k) ([],[])).2 := by
  intro full
  let records := adaptiveRecords P next start h a tr
  have hk' : k < records.length := (adaptiveRecords_length P next start h a tr).symm ▸ hk
  let r := records[k]'hk'
  have hRecord : records[k]? = some r := List.getElem?_eq_getElem hk'
  have hLength := (adaptiveRecords_at P next start h a tr k r hRecord).2.2
  have hFull : full[tr.length+k]? = some r.2 := by
    change (tr++records.map Prod.snd)[tr.length+k]? = _
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,List.getElem?_map,hRecord]
    rfl
  rw [List.getD_eq_getElem?_getD,hFull,Option.getD_some]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    change ((records.getD k (none,[],[])).1.getD ⟨[],[],[]⟩).outW.length = r.2.2.length
    rw [List.getD_eq_getElem _ _ hk']
    change (r.1.getD ⟨[],[],[]⟩).outW.length = r.2.2.length
    cases he : r.1 <;> simpa [he] using hLength.symm
  · intro i hi hi'
    rw [List.getElem_ofFn]
    change (records.getD k (none,[],[])).2.2.getD i false = r.2.2[i]
    rw [List.getD_eq_getElem _ _ hk']
    exact List.getD_eq_getElem _ _ hi'

def NativePacketPathFields.readPath {n : ℕ} {m : ℕ → ℕ} (S : NativePacketPathFields n)
    (select : ∀ k, Qubits (S.step k).outW.length → NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k))) : NativePacketReadPath n m :=
  ⟨S.step,S.msg,S.raw,select,accept⟩

/-- The first part of a joined original path reads exactly the
complete scheduled records of its original first part. -/
theorem NativePacketPathFields.adaptive_readPath_records_appendPath_left (P : Prover) (next : Transcript → Str)
    (start k m : ℕ) (a : Path P start k) (b : Path P (start+k) m) (tr : Transcript)
    (hLength : start+(k+m) ≤ P.steps.length) {w : ℕ → ℕ} :
    let F := NativePacketPathFields.adaptive P next start (k+m) (appendPath P start k m a b) tr
    ∀ (select : ∀ j, Qubits (F.step j).outW.length → NativeMeasuredWord (w j))
      (accept : ∀ j, Finset (NativeMeasuredWord (w j))),
    (F.readPath select accept).records 0 k = adaptiveRecords P next start k a tr := by
  intro F select accept
  let all := adaptiveRecords P next start (k+m) (appendPath P start k m a b) tr
  let headRecords := adaptiveRecords P next start k a tr
  let tail := adaptiveRecords P next (start+k) m b (tr++headRecords.map Prod.snd)
  have hAll : all = headRecords ++ tail := adaptiveRecords_appendPath P next start k m a b tr
  have hHead : headRecords.length = k := adaptiveRecords_length P next start k a tr
  have hComplete := cvqcPrivate3_adaptiveRecords_complete next start (k+m) (appendPath P start k m a b) tr hLength
  rw [NativePacketReadPath.records_ofFn]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hHead.symm
  · intro i hi hj
    change i < headRecords.length at hj
    have hAll' : i < all.length := by
      rw [hAll,List.length_append]
      exact hj.trans_le (Nat.le_add_right _ _)
    have h := NativePacketPathFields.cvqcPrivate3_record_fromRecords all ⟨i,hAll'⟩
      (hComplete.2 _ (List.getElem_mem hAll'))
    rw [List.getElem_ofFn]
    change F.record (0+i) = headRecords[i]
    rw [Nat.zero_add]
    have he : F.record i = all[i] := h
    have hFind : all[i]? = headRecords[i]? := by rw [hAll,List.getElem?_append_left hj]
    exact he.trans (Option.some.inj ((List.getElem?_eq_getElem hAll').symm.trans
      (hFind.trans (List.getElem?_eq_getElem hj))))

/-- The packet read chart of an actual complete path has exactly the
verifier announcements and full prover reports of the literal record. -/
theorem NativePacketPathFields.adaptive_readPath_records (P : Prover) (next : Transcript → Str)
    (start h : ℕ) (a : Path P start h) (tr : Transcript) (hLen : start+h ≤ P.steps.length)
    {m : ℕ → ℕ}
    (select : ∀ k, Qubits (((NativePacketPathFields.adaptive P next start h a tr).step k).outW.length) →
      NativeMeasuredWord (m k))
    (accept : ∀ k, Finset (NativeMeasuredWord (m k))) :
    ((NativePacketPathFields.adaptive P next start h a tr).readPath select accept).records 0 h =
      adaptiveRecords P next start h a tr := by
  let L := adaptiveRecords P next start h a tr
  have hL := cvqcPrivate3_adaptiveRecords_complete next start h a tr hLen
  let S := NativePacketPathFields.adaptive P next start h a tr
  rw [NativePacketReadPath.records_ofFn]
  change List.ofFn (fun i : Fin h => S.record (0+i.val)) = L
  simp only [Nat.zero_add]
  apply List.ext_getElem
  · rw [List.length_ofFn]
    exact hL.1.symm
  · intro i hi hi'
    rw [List.getElem_ofFn]
    exact NativePacketPathFields.cvqcPrivate3_record_fromRecords L ⟨i,hi'⟩ (hL.2 _ (List.getElem_mem hi'))

private abbrev cvqcPrivate3_WordPad (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

/-- The sorted original tape tests every cut with that cut's complete
native reply and the corresponding strict hidden acceptance fibre. -/
theorem NativePacketReadPath.passes_table {n : ℕ} {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (k h : ℕ) (p : ∀ i : Fin h, cvqcPrivate3_WordPad m (k+i)) :
    R.passes k h (futureUseMasksEquiv m k h p) ↔
      ∀ i : Fin h, R.select (k+i) (R.raw (k+i)) + (p i).1 ∈ R.accept (k+i) := by
  induction h generalizing k with
  | zero => exact ⟨fun _ i => i.elim0, fun _ => trivial⟩
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by
      simp only [Fin.val_succ]
      omega
    let tail (i : Fin h) : cvqcPrivate3_WordPad m ((k+1)+i) := cast (congrArg (cvqcPrivate3_WordPad m) (e i)) (p i.succ)
    let zero : Fin (h+1) := ⟨0,Nat.zero_lt_succ _⟩
    change ((R.select (k+zero.val) (R.raw (k+zero.val)) + (p zero).1 ∈ R.accept (k+zero.val)) ∧
      R.passes (k+1) h (futureUseMasksEquiv m (k+1) h tail)) ↔ _
    rw [ih (k+1) tail,Fin.forall_fin_succ]
    refine and_congr Iff.rfl (forall_congr' fun i => ?_)
    have hCast {a b : ℕ} (eq : a = b) (q : cvqcPrivate3_WordPad m a) :
        R.select b (R.raw b) + (cast (congrArg (cvqcPrivate3_WordPad m) eq) q).1 ∈ R.accept b ↔
          R.select a (R.raw a) + q.1 ∈ R.accept a := by cases eq; rfl
    exact hCast (e i) (p i.succ)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketMaskSplit


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection NativeFixedTranscript
open scoped Matrix Classical

/-- Split the original tape at the indicated absolute read boundary. -/
def splitFutureUseMasks (m : ℕ → ℕ) (k : ℕ) :
    (a b : ℕ) → FutureUseMasks m k (a+b) ≃ FutureUseMasks m k a × FutureUseMasks m (k+a) b
  | 0,b => (Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))).trans {
      toFun := fun x => ((),x)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun ⟨(),_⟩ => rfl }
  | a+1,b =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    (Equiv.cast (congrArg (FutureUseMasks m k) length)).trans
      ((((Equiv.refl _).prodCongr (splitFutureUseMasks m (k+1) a b)).trans (Equiv.prodAssoc _ _ _).symm).trans
        ((Equiv.refl _).prodCongr (Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start))))

private theorem cvqcPrivate4_physicalSuffix_lengthCast {n k a b : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ j, Qubits (step j).outW.length)
    (select : ∀ j, Qubits (step j).outW.length → NativeMeasuredWord (m j))
    (accept : ∀ j, Finset (NativeMeasuredWord (m j))) (e : a = b) (p : FutureUseMasks m k a) :
    nativePacketPhysicalSuffix m step msg raw select accept k b (Equiv.cast (congrArg (FutureUseMasks m k) e) p) =
      nativePacketPhysicalSuffix m step msg raw select accept k a p := by
  cases e
  rfl

private theorem cvqcPrivate4_physicalSuffix_startCast {n k j h : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ i, Qubits (step i).outW.length)
    (select : ∀ i, Qubits (step i).outW.length → NativeMeasuredWord (m i))
    (accept : ∀ i, Finset (NativeMeasuredWord (m i))) (e : k = j) (p : FutureUseMasks m k h) :
    nativePacketPhysicalSuffix m step msg raw select accept j h
      (Equiv.cast (congrArg (fun i => FutureUseMasks m i h) e) p) =
    nativePacketPhysicalSuffix m step msg raw select accept k h p := by
  cases e
  rfl

/-- The complete native accepted Kraus map splits at a chronological
boundary without dropping any original raw response or private test. -/
theorem nativePacketPhysicalSuffix_split {n : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ i, Qubits (step i).outW.length)
    (select : ∀ i, Qubits (step i).outW.length → NativeMeasuredWord (m i))
    (accept : ∀ i, Finset (NativeMeasuredWord (m i))) (k a b : ℕ) (p : FutureUseMasks m k (a+b)) :
    let r := splitFutureUseMasks m k a b p
    nativePacketPhysicalSuffix m step msg raw select accept k (a+b) p =
      (nativePacketPhysicalSuffix m step msg raw select accept (k+a) b r.2).comp
        (nativePacketPhysicalSuffix m step msg raw select accept k a r.1) := by
  induction a generalizing k with
  | zero =>
    let q := (Equiv.cast (congrArg (FutureUseMasks m k) (Nat.zero_add b))) p
    have h := cvqcPrivate4_physicalSuffix_lengthCast step msg raw select accept (Nat.zero_add b) p
    change nativePacketPhysicalSuffix m step msg raw select accept k (0+b) p =
      (nativePacketPhysicalSuffix m step msg raw select accept k b q).comp LinearMap.id
    rw [LinearMap.comp_id]
    exact h.symm
  | succ a ih =>
    let length : a+1+b = a+b+1 := by omega
    let start : k+1+a = k+(a+1) := by omega
    let t := (Equiv.cast (congrArg (FutureUseMasks m k) length)) p
    let tail := splitFutureUseMasks m (k+1) a b t.2
    let q := (Equiv.cast (congrArg (fun r => FutureUseMasks m r b) start)) tail.2
    let phys := nativePacketPhysicalSuffix m step msg raw select accept
    let A := physicalConjugation (answerOperator (step k) (msg k) (raw k))
    let good := select k (raw k)+t.1.1 ∈ accept k
    refine (cvqcPrivate4_physicalSuffix_lengthCast step msg raw select accept length p).symm.trans ?_
    change (if good then (phys (k+1) (a+b) t.2).comp A else 0) =
      (phys (k+(a+1)) b q).comp (if good then (phys (k+1) a tail.1).comp A else 0)
    have hStart : phys (k+(a+1)) b q = phys (k+1+a) b tail.2 :=
      cvqcPrivate4_physicalSuffix_startCast step msg raw select accept start tail.2
    rw [hStart]
    by_cases h : good
    · simp only [if_pos h]
      change (phys (k+1) (a+b) t.2).comp A =
        (phys (k+1+a) b tail.2).comp ((phys (k+1) a tail.1).comp A)
      exact (congrArg (fun L => L.comp A) (ih (k+1) t.2)).trans (LinearMap.comp_assoc _ _ _)
    · simp only [if_neg h,LinearMap.comp_zero]

/-- Average two successive native pad blocks in their original order.
The initial joint density may depend on both parts of the original
pad tape, so this reindexing preserves cross-block correlations. -/
theorem nativePacketPhysicalSuffix_average_split {n : ℕ} {m : ℕ → ℕ}
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ i, Qubits (step i).outW.length)
    (select : ∀ i, Qubits (step i).outW.length → NativeMeasuredWord (m i))
    (accept : ∀ i, Finset (NativeMeasuredWord (m i))) (k a b : ℕ)
    (seed : FutureUseMasks m k a → FutureUseMasks m (k+a) b → Matrix (Qubits n) (Qubits n) ℂ) :
    let e := splitFutureUseMasks m k a b
    let suffix := nativePacketPhysicalSuffix m step msg raw select accept
    (Fintype.card (FutureUseMasks m k (a+b)) : ℂ)⁻¹ • (∑ p : FutureUseMasks m k (a+b),
      suffix k (a+b) p (seed (e p).1 (e p).2)) =
    (Fintype.card (FutureUseMasks m (k+a) b) : ℂ)⁻¹ • (∑ t : FutureUseMasks m (k+a) b,
      suffix (k+a) b t ((Fintype.card (FutureUseMasks m k a) : ℂ)⁻¹ •
        (∑ s : FutureUseMasks m k a, suffix k a s (seed s t)))) := by
  intro e suffix
  let H := FutureUseMasks m k a
  let T := FutureUseMasks m (k+a) b
  have hCard : (Fintype.card (FutureUseMasks m k (a+b)) : ℂ) = (Fintype.card T : ℂ) * (Fintype.card H : ℂ) := by
    rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,mul_comm]
  have hReplay (p : H × T) :
      suffix k (a+b) (e.symm p) (seed (e (e.symm p)).1 (e (e.symm p)).2) =
        suffix (k+a) b p.2 (suffix k a p.1 (seed p.1 p.2)) := by
    have he : suffix k (a+b) (e.symm p) =
        (suffix (k+a) b (e (e.symm p)).2).comp (suffix k a (e (e.symm p)).1) :=
      nativePacketPhysicalSuffix_split step msg raw select accept k a b (e.symm p)
    rw [he,Equiv.apply_symm_apply,LinearMap.comp_apply]
  rw [hCard,mul_inv,← smul_smul,← e.symm.sum_comp,Fintype.sum_prod_type]
  simp only [hReplay,map_smul,map_sum]
  rw [Finset.sum_comm,Finset.smul_sum]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeArenaObservedCounters


set_option autoImplicit false
set_option maxRecDepth 7600
set_option maxHeartbeats 1350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout NativePacket MarkedRuntimeAttempt MarkedReplyPorts
open Turing NativeTapeTemplate BoundedStackExecution E261Clock

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- The original counter and attempt-tag decoders read only fixed
classical spectators of the elapsed source charts. -/
theorem nativeMarkedRunHistory_agree {S : QFHEScheme} {n rounds extra seedWidth k : ℕ}
    (A : Fin rounds → MarkedRuntimeAttempt n rounds extra) (decode : RSPFirstDecoder)
    (C₀ d κ L bits clip : ℕ) (modes : List RSPComputationMode) (seed : Fin seedWidth ↪ Fin extra)
    (tape : Qubits (arenaWidth n rounds extra) → RSPMarkedTape modes.length)
    (i : ℕ) (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (x y : Qubits (arenaWidth n rounds extra))
    (h : ∀ j, j ∉ Set.range live → x j = y j) (hTape : tape x = tape y) :
    nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x =
        nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i y ∧
      nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i x =
        nativeMarkedRunAttempt (S := S) A decode C₀ d κ L bits clip modes seed tape i y := by
  have hSeed : x ∘ arenaTail n rounds extra ∘ seed = y ∘ arenaTail n rounds extra ∘ seed :=
    funext (fun j => h _ (nativeArenaChartSupport_tail hLive (seed j)))
  have hGood : goodHistoryRead x = goodHistoryRead y := by
    funext j
    by_cases hj : j < rounds
    · simp only [goodHistoryRead,dif_pos hj]
      exact h _ (nativeArenaChartSupport_record hLive ⟨j,hj⟩ _ (kept n).historyOffData)
    · simp only [goodHistoryRead,dif_neg hj]
  have hExpected : outcomeRead x .expectedBad = outcomeRead y .expectedBad := by
    funext j
    by_cases hj : j < rounds
    · simp only [outcomeRead,dif_pos hj]
      exact h _ (nativeArenaChartSupport_record hLive ⟨j,hj⟩ _ ((kept n).outcomeOff .expectedBad (by decide)))
    · simp only [outcomeRead,dif_neg hj]
  have hRaw : rawReply A clip x = rawReply A clip y := by
    funext j
    by_cases hj : j < rounds
    · let a := A ⟨j,hj⟩
      have h₀ : x ∘ arenaTail n rounds extra ∘ a.firstPorts.report = y ∘ arenaTail n rounds extra ∘ a.firstPorts.report :=
        funext (fun r => h _ (nativeArenaChartSupport_tail hLive (a.firstPorts.report r)))
      have h₁ : x ∘ arenaTail n rounds extra ∘ a.secondPorts.report = y ∘ arenaTail n rounds extra ∘ a.secondPorts.report :=
        funext (fun r => h _ (nativeArenaChartSupport_tail hLive (a.secondPorts.report r)))
      simp only [rawReply,dif_pos hj]
      exact Prod.ext (congrArg (fun f => (List.ofFn f).take clip) h₀) (congrArg (fun f => (List.ofFn f).take clip) h₁)
    · simp only [rawReply,dif_neg hj]
  have hCounts : nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i x =
      nativeMarkedRunCounters (S := S) A decode C₀ d κ L bits clip modes seed tape i y := by
    unfold nativeMarkedRunCounters
    rw [hSeed,hGood,hExpected,hRaw,hTape]
  refine ⟨hCounts,?_⟩
  unfold nativeMarkedRunAttempt
  dsimp only
  rw [hCounts,hSeed,hGood,hExpected,hRaw,hTape]

namespace MarkedSourcePrepass

/-- Every saved raw reply, sign, and label is a spectator of the
entangled quantum history. -/
theorem scheduledHistoryRead_agree {rounds cap time k : ℕ} {f : Str → Str} (P : Prover) (base : ℕ)
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)] (hWidth : P.size ≤ 2*cap) :
    let extra := base+(2*rounds)*(Padded.width M.toTM2ComputableAux cap time+P.size+4)
    ∀ (live : Fin k ↪ Fin (arenaWidth P.n rounds extra)) (used : Set (Fin rounds)), nativeArenaChartSupport live used →
      ∀ x y : Qubits (arenaWidth P.n rounds extra), (∀ j, j ∉ Set.range live → x j = y j) →
        (fun j => scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth j x) =
          (fun j => scheduledHistoryRead (rounds := rounds) (time := time) P base M hWidth j y) := by
  intro extra live used hLive x y h
  funext j
  by_cases hj : j < rounds
  · let i : Fin rounds := ⟨j,hj⟩
    let p := scheduledPorts (time := time) P base M hWidth i false
    let q := scheduledPorts (time := time) P base M hWidth i true
    simp only [scheduledHistoryRead,dif_pos hj]
    exact nativeArenaAttemptRead_congr live (attemptPlacement P.n rounds extra i)
      (p.report.trans (arenaTail P.n rounds extra)) (q.report.trans (arenaTail P.n rounds extra))
      (fun _ => nativeArenaChartSupport_tail hLive _) (fun _ => nativeArenaChartSupport_tail hLive _)
      (nativeArenaChartSupport_record hLive i _ (kept P.n).historyOffData)
      (fun j => nativeArenaChartSupport_record hLive i _ ((reentry P.n).answerOff j)) x y h
  · simp only [scheduledHistoryRead,dif_neg hj]

end MarkedSourcePrepass

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourFramedSuffix


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8800

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate6_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate6_Key (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate6_Word m k × cvqcPrivate6_Word m k
private abbrev cvqcPrivate6_Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Logical survivor and ciphertext changes can be applied together after
one accepted Four twirl. Each physical raw report is fixed at its own
original position; only private Pauli and clear refinements are summed. -/
noncomputable def nativeFourFramedSuffix {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate6_Word m k))
    (Gnext : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → cvqcPrivate6_Key m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → cvqcPrivate6_Key m k → cvqcPrivate6_Word m k → S (k+1))
    (finish : ∀ k, S k → C k → ℂ) :
    (k h : ℕ) → Matrix (Qubits n) (C k) ℂ → S k → cvqcPrivate6_Density n
  | k,0,G,ψ => amplitudeDensity (G *ᵥ finish k ψ)
  | k,h+1,G,ψ => ∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k,
      nativeFourFramedSuffix m accept Gnext clear finish (k+1) h (Gnext k G ψ q) (clear k ψ q y)

private theorem cvqcPrivate6_fourFramed_conjugation_dyad {n : ℕ} (A : cvqcPrivate6_Density n) (ψ : QState n) :
    physicalConjugation A (amplitudeDensity ψ) = amplitudeDensity (A *ᵥ ψ) := by
  change A * Matrix.vecMulVec ψ (star ψ) * Aᴴ = _
  rw [amplitudeDensity,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- Local mixed Four Kraus equalities compose along the exact original
native raw suffix. Keeping the entire residual and clear branch in the
induction retains the other trees and every still-encrypted resource. -/
theorem nativeFourFramedSuffix_eq_original {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate6_Word m k)
    (accept : ∀ k, Finset (cvqcPrivate6_Word m k))
    (Gnext : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → cvqcPrivate6_Key m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → cvqcPrivate6_Key m k → cvqcPrivate6_Word m k → S (k+1))
    (seed : ∀ k h, FutureUseMasks m k h → S k → C k → ℂ) (limit : ℕ)
    (hLocal : ∀ k h, k+1+h ≤ limit → ∀ (tail : FutureUseMasks m (k+1) h) (G : Matrix (Qubits n) (C k) ℂ) (ψ : S k),
      (Fintype.card (cvqcPrivate6_Key m k) : ℂ)⁻¹ • (∑ p : cvqcPrivate6_Key m k,
        if select k (raw k)+p.1 ∈ accept k then
          amplitudeDensity (answerOperator (step k) (msg k) (raw k) *ᵥ (G *ᵥ seed k (h+1) (p,tail) ψ))
        else 0) =
      ∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k,
        amplitudeDensity (Gnext k G ψ q *ᵥ seed (k+1) h tail (clear k ψ q y)))
    (k h : ℕ) (hk : k+h ≤ limit) (G : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (amplitudeDensity (G *ᵥ seed k h tape ψ))) =
    nativeFourFramedSuffix m accept Gnext clear (fun j => seed j 0 ()) k h G ψ := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ •
      (∑ tape : Unit, amplitudeDensity (G *ᵥ seed k 0 tape ψ)) = amplitudeDensity (G *ᵥ seed k 0 () ψ)
    simp
  | succ h ih =>
    let Tail := FutureUseMasks m (k+1) h
    let L (t : Tail) := nativePacketPhysicalSuffix m step msg raw select accept (k+1) h t
    let A := answerOperator (step k) (msg k) (raw k)
    let E (p : cvqcPrivate6_Key m k) (t : Tail) :=
      if select k (raw k)+p.1 ∈ accept k then amplitudeDensity (A *ᵥ (G *ᵥ seed k (h+1) (p,t) ψ)) else 0
    let Q (t : Tail) (q : cvqcPrivate6_Key m k) (y : cvqcPrivate6_Word m k) :=
      L t (amplitudeDensity (Gnext k G ψ q *ᵥ seed (k+1) h t (clear k ψ q y)))
    have hStep (p : cvqcPrivate6_Key m k) (t : Tail) :
        nativePacketPhysicalSuffix m step msg raw select accept k (h+1) (p,t)
          (amplitudeDensity (G *ᵥ seed k (h+1) (p,t) ψ)) = L t (E p t) := by
      change (if select k (raw k)+p.1 ∈ accept k then (L t).comp (physicalConjugation A) else 0)
        (amplitudeDensity (G *ᵥ seed k (h+1) (p,t) ψ)) = L t (E p t)
      by_cases hp : select k (raw k)+p.1 ∈ accept k
      · simp only [hp,if_true,LinearMap.comp_apply,cvqcPrivate6_fourFramed_conjugation_dyad,E,L,A]
      · simp only [hp,if_false,LinearMap.zero_apply,E,map_zero]
    have hExpand : (Fintype.card (FutureUseMasks m k (h+1)) : ℂ) =
        (Fintype.card (cvqcPrivate6_Key m k) : ℂ) * (Fintype.card Tail : ℂ) := by
      change (Fintype.card (cvqcPrivate6_Key m k × Tail) : ℂ) = _
      rw [Fintype.card_prod,Nat.cast_mul]
    rw [hExpand,mul_inv_rev]
    change ((_ * _) : ℂ) • (∑ tape : cvqcPrivate6_Key m k × Tail, _) = _
    rw [Fintype.sum_prod_type]
    simp only [hStep]
    rw [Finset.sum_comm,← smul_smul]
    let pScale := (Fintype.card (cvqcPrivate6_Key m k) : ℂ)⁻¹
    let tScale := (Fintype.card Tail : ℂ)⁻¹
    have hOne (t : Tail) : pScale • (∑ p : cvqcPrivate6_Key m k, L t (E p t)) = ∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k, Q t q y := by
      simp only [← map_sum,← map_smul,pScale,Q]
      rw [hLocal k h (by omega) t G ψ]
    have hAll : pScale • (∑ t : Tail, ∑ p : cvqcPrivate6_Key m k, L t (E p t)) =
        ∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k, ∑ t : Tail, Q t q y := by
      calc
        _ = ∑ t : Tail, pScale • (∑ p : cvqcPrivate6_Key m k, L t (E p t)) := Finset.smul_sum ..
        _ = ∑ t : Tail, ∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k, Q t q y := Finset.sum_congr rfl (fun t _ => hOne t)
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
    rw [hAll]
    change tScale • (∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k, ∑ t : Tail, Q t q y) =
      ∑ q : cvqcPrivate6_Key m k, ∑ y ∈ accept k,
        nativeFourFramedSuffix m accept Gnext clear (fun j => seed j 0 ()) (k+1) h (Gnext k G ψ q) (clear k ψ q y)
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun y _ => ih (k+1) (by omega) (Gnext k G ψ q) (clear k ψ q y))

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketCoherentSuffix


set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 9900

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection Distillation
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate7_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate7_Pad (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate7_Word m k × cvqcPrivate7_Word m k
private abbrev cvqcPrivate7_Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- Expand an outer product of two finite coherent sums, retaining
every pair of ket and bra choices. -/
theorem nativeCoherentDyad_sum {A B C : Type*} [Fintype B] [Fintype C]
    (u : B → A → ℂ) (v : C → A → ℂ) :
    Matrix.vecMulVec (∑ b, u b) (star (∑ c, v c)) =
      ∑ b, ∑ c, Matrix.vecMulVec (u b) (star (v c)) := by
  ext i j
  simp only [Finset.sum_apply,Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,star_sum,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

/-- A pair of coherent source terms follows the same exact Pauli and
copied decoded choices, with independent finite Fourier choices on
its two sides. The final branch keeps the pair's cross density. -/
def nativeCoherentFramedSuffix {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate7_Word m k))
    (left : ∀ k, L k → cvqcPrivate7_Pad m k → cvqcPrivate7_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate7_Pad m k → cvqcPrivate7_Word m k → C → R (k+1))
    (finish : ∀ k, L k → R k → cvqcPrivate7_Density n) : (k h : ℕ) → L k → R k → cvqcPrivate7_Density n
  | k,0,u,v => finish k u v
  | k,h+1,u,v => ∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C,
      nativeCoherentFramedSuffix m accept left right finish (k+1) h (left k u q y b) (right k v q y c)

/-- Exact local coherent physical averages compose in the original raw
chronology. Both sides use the same actual native continuation, so this
identity preserves every cross term and every private check. -/
theorem nativeCoherentFramedSuffix_eq_physical {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → cvqcPrivate7_Word m k) (accept : ∀ k, Finset (cvqcPrivate7_Word m k))
    (left : ∀ k, L k → cvqcPrivate7_Pad m k → cvqcPrivate7_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate7_Pad m k → cvqcPrivate7_Word m k → C → R (k+1))
    (seed : ∀ k h, FutureUseMasks m k h → L k → R k → cvqcPrivate7_Density n) (limit : ℕ)
    (hLocal : ∀ k h, k+1+h ≤ limit → ∀ (tail : FutureUseMasks m (k+1) h) (u : L k) (v : R k),
      (Fintype.card (cvqcPrivate7_Pad m k) : ℂ)⁻¹ • (∑ p : cvqcPrivate7_Pad m k,
        if select k (raw k)+p.1 ∈ accept k then
          physicalConjugation (answerOperator (step k) (msg k) (raw k)) (seed k (h+1) (p,tail) u v) else 0) =
      ∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C,
        seed (k+1) h tail (left k u q y b) (right k v q y c))
    (k h : ℕ) (hk : k+h ≤ limit) (u : L k) (v : R k) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h,
        nativePacketPhysicalSuffix m step msg raw select accept k h tape (seed k h tape u v)) =
    nativeCoherentFramedSuffix m accept left right (fun j => seed j 0 ()) k h u v := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ • (∑ tape : Unit, seed k 0 tape u v) = seed k 0 () u v
    simp
  | succ h ih =>
    let Tail := FutureUseMasks m (k+1) h
    let F (t : Tail) := nativePacketPhysicalSuffix m step msg raw select accept (k+1) h t
    let A := answerOperator (step k) (msg k) (raw k)
    let E (p : cvqcPrivate7_Pad m k) (t : Tail) :=
      if select k (raw k)+p.1 ∈ accept k then physicalConjugation A (seed k (h+1) (p,t) u v) else 0
    let Q (t : Tail) (q : cvqcPrivate7_Pad m k) (y : cvqcPrivate7_Word m k) (b : B) (c : C) :=
      F t (seed (k+1) h t (left k u q y b) (right k v q y c))
    have hStep (p : cvqcPrivate7_Pad m k) (t : Tail) :
        nativePacketPhysicalSuffix m step msg raw select accept k (h+1) (p,t) (seed k (h+1) (p,t) u v) =
          F t (E p t) := by
      change (if select k (raw k)+p.1 ∈ accept k then (F t).comp (physicalConjugation A) else 0)
        (seed k (h+1) (p,t) u v) = F t (E p t)
      by_cases hp : select k (raw k)+p.1 ∈ accept k
      · simp only [hp,if_true,LinearMap.comp_apply,E]
      · simp only [hp,if_false,LinearMap.zero_apply,E,map_zero]
    have hCard : (Fintype.card (FutureUseMasks m k (h+1)) : ℂ) =
        (Fintype.card (cvqcPrivate7_Pad m k) : ℂ) * (Fintype.card Tail : ℂ) := by
      change (Fintype.card (cvqcPrivate7_Pad m k × Tail) : ℂ) = _
      rw [Fintype.card_prod,Nat.cast_mul]
    rw [hCard,mul_inv_rev]
    change ((_ * _) : ℂ) • (∑ tape : cvqcPrivate7_Pad m k × Tail, _) = _
    rw [Fintype.sum_prod_type]
    simp only [hStep]
    rw [Finset.sum_comm,← smul_smul]
    let pScale := (Fintype.card (cvqcPrivate7_Pad m k) : ℂ)⁻¹
    let tScale := (Fintype.card Tail : ℂ)⁻¹
    have hOne (t : Tail) : pScale • (∑ p : cvqcPrivate7_Pad m k, F t (E p t)) =
        ∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, Q t q y b c := by
      simp only [← map_sum,← map_smul,pScale,Q]
      rw [hLocal k h (by omega) t u v]
    have hAll : pScale • (∑ t : Tail, ∑ p : cvqcPrivate7_Pad m k, F t (E p t)) =
        ∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, ∑ t : Tail, Q t q y b c := by
      calc
        _ = ∑ t : Tail, pScale • (∑ p : cvqcPrivate7_Pad m k, F t (E p t)) := Finset.smul_sum ..
        _ = ∑ t : Tail, ∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, Q t q y b c :=
          Finset.sum_congr rfl (fun t _ => hOne t)
        _ = _ := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset Tail))]
          apply Finset.sum_congr rfl
          intro q _
          rw [Finset.sum_comm (s := (Finset.univ : Finset Tail))]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.sum_comm (s := (Finset.univ : Finset Tail))]
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
    rw [hAll]
    change tScale • (∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C, ∑ t : Tail, Q t q y b c) =
      ∑ q : cvqcPrivate7_Pad m k, ∑ y ∈ accept k, ∑ b : B, ∑ c : C,
        nativeCoherentFramedSuffix m accept left right (fun j => seed j 0 ()) (k+1) h
          (left k u q y b) (right k v q y c)
    simp only [Finset.smul_sum (s := (Finset.univ : Finset (cvqcPrivate7_Pad m k))),
      Finset.smul_sum (s := accept k),Finset.smul_sum (s := (Finset.univ : Finset B)),
      Finset.smul_sum (s := (Finset.univ : Finset C))]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl (fun c _ => ih (k+1) (by omega) (left k u q y b) (right k v q y c))

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketCoherentFinish


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate8_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate8_Pad (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate8_Word m k × cvqcPrivate8_Word m k
private abbrev cvqcPrivate8_Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- A common exact downstream linear continuation can be applied to
every final coherent branch before or after their native sum. -/
theorem nativeCoherentFramedSuffix_finishMap {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate8_Word m k))
    (left : ∀ k, L k → cvqcPrivate8_Pad m k → cvqcPrivate8_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate8_Pad m k → cvqcPrivate8_Word m k → C → R (k+1))
    (finish : ∀ k, L k → R k → cvqcPrivate8_Density n) (F : cvqcPrivate8_Density n →ₗ[ℂ] cvqcPrivate8_Density n)
    (k h : ℕ) (u : L k) (v : R k) :
    F (nativeCoherentFramedSuffix m accept left right finish k h u v) =
      nativeCoherentFramedSuffix m accept left right (fun j l r => F (finish j l r)) k h u v := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih => simp only [nativeCoherentFramedSuffix,map_sum,ih]

/-- The end of the exact native branch sum depends only on the final
clock's continuation. -/
theorem nativeCoherentFramedSuffix_finishCongr {n : ℕ} {L R : ℕ → Type*} {B C : Type*} [Fintype B] [Fintype C]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate8_Word m k))
    (left : ∀ k, L k → cvqcPrivate8_Pad m k → cvqcPrivate8_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate8_Pad m k → cvqcPrivate8_Word m k → C → R (k+1))
    (f g : ∀ k, L k → R k → cvqcPrivate8_Density n) (k h : ℕ)
    (he : ∀ l r, f (k+h) l r = g (k+h) l r) (u : L k) (v : R k) :
    nativeCoherentFramedSuffix m accept left right f k h u v =
      nativeCoherentFramedSuffix m accept left right g k h u v := by
  induction h generalizing k with
  | zero => exact he u v
  | succ h ih =>
    have hEnd : ∀ a b, f (k+1+h) a b = g (k+1+h) a b := by
      rw [show k+1+h = k+(h+1) by omega]
      exact he
    simp only [nativeCoherentFramedSuffix,ih (k+1) hEnd]

/-- A finite common terminal key or correction average can be moved
through the native coherent branch sum. The chronological advances on
both sides stay fixed while this independent terminal average is taken. -/
theorem nativeCoherentFramedSuffix_finishAverage {n : ℕ} {L R : ℕ → Type*}
    {B C E : Type*} [Fintype B] [Fintype C] [Fintype E]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate8_Word m k))
    (left : ∀ k, L k → cvqcPrivate8_Pad m k → cvqcPrivate8_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate8_Pad m k → cvqcPrivate8_Word m k → C → R (k+1))
    (finish : E → ∀ k, L k → R k → cvqcPrivate8_Density n) (k h : ℕ) (u : L k) (v : R k) :
    (Fintype.card E : ℂ)⁻¹ • (∑ e : E, nativeCoherentFramedSuffix m accept left right (finish e) k h u v) =
      nativeCoherentFramedSuffix m accept left right
        (fun j l r => (Fintype.card E : ℂ)⁻¹ • ∑ e : E, finish e j l r) k h u v := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let T (e : E) (q : cvqcPrivate8_Pad m k) (d : cvqcPrivate8_Word m k) (b : B) (c : C) :=
      nativeCoherentFramedSuffix m accept left right (finish e) (k+1) h (left k u q d b) (right k v q d c)
    change (Fintype.card E : ℂ)⁻¹ • (∑ e : E, ∑ q : cvqcPrivate8_Pad m k, ∑ d ∈ accept k, ∑ b : B, ∑ c : C, T e q d b c) = _
    have hSum : (∑ e : E, ∑ q : cvqcPrivate8_Pad m k, ∑ d ∈ accept k, ∑ b : B, ∑ c : C, T e q d b c) =
        ∑ q : cvqcPrivate8_Pad m k, ∑ d ∈ accept k, ∑ b : B, ∑ c : C, ∑ e : E, T e q d b c := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm (s := (Finset.univ : Finset E))]
      apply Finset.sum_congr rfl
      intro b _
      exact Finset.sum_comm
    rw [hSum]
    simp only [nativeCoherentFramedSuffix,Finset.smul_sum (s := (Finset.univ : Finset (cvqcPrivate8_Pad m k))),
      Finset.smul_sum (s := accept k),Finset.smul_sum (s := (Finset.univ : Finset B)),
      Finset.smul_sum (s := (Finset.univ : Finset C))]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl (fun c _ => ih (k+1) (left k u q d b) (right k v q d c))

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketCoherentHistories


set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate9_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate9_Pad (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate9_Word m k × cvqcPrivate9_Word m k
private abbrev cvqcPrivate9_Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- The chronological physical history has one shared Pauli and an
admitted copied decoded row at each original clock, with one separate
coherent label on each side. -/
def NativeCoherentHistory (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate9_Word m j)) (B C : Type) : ℕ → ℕ → Type
  | _,0 => Unit
  | k,h+1 => (cvqcPrivate9_Pad m k × {d : cvqcPrivate9_Word m k // d ∈ accept k} × B × C) × NativeCoherentHistory m accept B C (k+1) h

instance nativeCoherentHistory_fintype (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate9_Word m j))
    (B C : Type) [Fintype B] [Fintype C] : (k h : ℕ) → Fintype (NativeCoherentHistory m accept B C k h)
  | _,0 => inferInstanceAs (Fintype Unit)
  | k,h+1 => @instFintypeProd (cvqcPrivate9_Pad m k × {d : cvqcPrivate9_Word m k // d ∈ accept k} × B × C)
      (NativeCoherentHistory m accept B C (k+1) h) inferInstance (nativeCoherentHistory_fintype m accept B C (k+1) h)

/-- The exact paired endpoint along a specified original chronological
history, before applying any final density or output effect. -/
def nativeCoherentHistory_end {L R : ℕ → Type*} {B C : Type}
    (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate9_Word m j))
    (left : ∀ k, L k → cvqcPrivate9_Pad m k → cvqcPrivate9_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate9_Pad m k → cvqcPrivate9_Word m k → C → R (k+1)) :
    (k h : ℕ) → NativeCoherentHistory m accept B C k h → L k → R k →
      L (physicalReadPathEnd k h) × R (physicalReadPathEnd k h)
  | _,0,_,u,v => (u,v)
  | k,h+1,((q,d,b,c),tail),u,v =>
    nativeCoherentHistory_end m accept left right (k+1) h tail (left k u q d.val b) (right k v q d.val c)

/-- The chronological coherent fold is the sum over its complete
original refinement histories, carrying the proper endpoint types and
every pair of independent coherent choices. -/
theorem nativeCoherentFramedSuffix_complete_histories {n : ℕ} {L R : ℕ → Type*}
    {B C : Type} [Fintype B] [Fintype C] (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate9_Word m j))
    (left : ∀ k, L k → cvqcPrivate9_Pad m k → cvqcPrivate9_Word m k → B → L (k+1))
    (right : ∀ k, R k → cvqcPrivate9_Pad m k → cvqcPrivate9_Word m k → C → R (k+1))
    (finish : ∀ k, L k → R k → cvqcPrivate9_Den n) (k h : ℕ) (u : L k) (v : R k) :
    nativeCoherentFramedSuffix m accept left right finish k h u v =
      ∑ t : NativeCoherentHistory m accept B C k h,
        let out := nativeCoherentHistory_end m accept left right k h t u v
        finish (physicalReadPathEnd k h) out.1 out.2 := by
  induction h generalizing k with
  | zero =>
    change finish k u v = ∑ _ : Unit, finish k u v
    simp
  | succ h ih =>
    let Tail := NativeCoherentHistory m accept B C (k+1) h
    let result (q : cvqcPrivate9_Pad m k) (d : cvqcPrivate9_Word m k) (b : B) (c : C) (t : Tail) :=
      let out := nativeCoherentHistory_end m accept left right (k+1) h t (left k u q d b) (right k v q d c)
      finish (physicalReadPathEnd (k+1) h) out.1 out.2
    rw [nativeCoherentFramedSuffix]
    change _ = ∑ t : (cvqcPrivate9_Pad m k × {d : cvqcPrivate9_Word m k // d ∈ accept k} × B × C) × Tail,
      result t.1.1 t.1.2.1.val t.1.2.2.1 t.1.2.2.2 t.2
    conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro q _
    have hAttach := Finset.sum_attach (accept k) (fun d => ∑ b : B, ∑ c : C, ∑ t : Tail, result q d b c t)
    change (∑ d ∈ accept k, ∑ b : B, ∑ c : C,
      nativeCoherentFramedSuffix m accept left right finish (k+1) h (left k u q d b) (right k v q d c)) = _
    simp only [Fintype.sum_prod_type]
    change _ = ∑ d ∈ (accept k).attach, ∑ b : B, ∑ c : C, ∑ t : Tail, result q d.val b c t
    rw [hAttach]
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro b _
    exact Finset.sum_congr rfl (fun c _ => ih (k+1) (left k u q d b) (right k v q d c))

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourFramedHistories


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate10_Word (m : ℕ) := NativeMeasuredWord m
private abbrev cvqcPrivate10_Key (m : ℕ) := cvqcPrivate10_Word m × cvqcPrivate10_Word m

/-- Expose both complete original refinement tapes for the framed native
Four suffix without moving or dropping any of its physical clocks. -/
theorem nativeFourFramedSuffix_complete_histories {n m : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (accept : ℕ → Finset (cvqcPrivate10_Word m))
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → cvqcPrivate10_Key m → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → cvqcPrivate10_Key m → cvqcPrivate10_Word m → S (k+1)) (finish : ∀ k, S k → C k → ℂ)
    (N : ℕ) (G : Matrix (Qubits n) (C 0) ℂ) (F : S 0) :
    let next (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) (p : cvqcPrivate10_Key m × cvqcPrivate10_Word m) :=
      (outer k X.1 X.2 p.1,clear k X.2 p.1 p.2)
    nativeFourFramedSuffix (fun _ => m) accept outer clear finish 0 N G F =
      ∑ q : Fin N → cvqcPrivate10_Key m, ∑ y : Fin N → cvqcPrivate10_Word m,
        if ∀ j : Fin N, y j ∈ accept j.val then
          let X := fourChronologicalPath next (G,F) N (fun i => (q i,y i))
          amplitudeDensity (X.1 *ᵥ finish N X.2)
        else 0 := by
  intro next
  let allowed (k : ℕ) (p : cvqcPrivate10_Key m × cvqcPrivate10_Word m) := p.2 ∈ accept k
  let value (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) := amplitudeDensity (X.1 *ᵥ finish k X.2)
  have hSum (k h : ℕ) (A : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
      nativeFourFramedSuffix (fun _ => m) accept outer clear finish k h A ψ =
        fourChronologicalSum next allowed value k h (A,ψ) := by
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      rw [nativeFourFramedSuffix,fourChronologicalSum]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      simp only [next,allowed,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact Finset.sum_congr rfl (fun y _ => ih (k+1) (outer k A ψ q) (clear k ψ q y))
  rw [hSum,fourChronologicalSum_eq_histories]
  let E : ((Fin N → cvqcPrivate10_Key m) × (Fin N → cvqcPrivate10_Word m)) ≃ (Fin N → cvqcPrivate10_Key m × cvqcPrivate10_Word m) :=
    { toFun := fun q i => (q.1 i,q.2 i)
      invFun := fun t => (fun i => (t i).1,fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun t => funext (fun i => Prod.eta (t i)) }
  rw [← E.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∀ j : Fin N, y j ∈ accept j.val
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_pos h]
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_neg h]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourFramedVariableHistories


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate11_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate11_Key (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate11_Word m k × cvqcPrivate11_Word m k

private noncomputable def cvqcPrivate11_fourVariableChronologicalSum {A : ℕ → Type*} [∀ k, Fintype (A k)] {M : Type*}
    [AddCommMonoid M] {S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1))
    (accept : ∀ k, A k → Prop) (value : ∀ k, S k → M) : (k h : ℕ) → S k → M
  | k,0,F => value k F
  | k,h+1,F => ∑ a : A k, if accept k a then cvqcPrivate11_fourVariableChronologicalSum next accept value (k+1) h (next k F a) else 0

/-- Follow the exact original variable-width chronological record. -/
def fourVariableChronologicalPath {A S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1))
    (F : S 0) : (k : ℕ) → (∀ i : Fin k, A i.val) → S k
  | 0,_ => F
  | k+1,a => next k (fourVariableChronologicalPath next F k (fun i => a i.castSucc)) (a (Fin.last k))

private theorem cvqcPrivate11_fourVariableChronologicalSum_last {A : ℕ → Type*} [∀ k, Fintype (A k)] {M : Type*}
    [AddCommMonoid M] {S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1)) (accept : ∀ k, A k → Prop)
    (value : ∀ k, S k → M) (k h : ℕ) (F : S k) :
    cvqcPrivate11_fourVariableChronologicalSum next accept value k (h+1) F =
      cvqcPrivate11_fourVariableChronologicalSum next accept
        (fun j G => ∑ a : A j, if accept j a then value (j+1) (next j G a) else 0) k h F := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    conv_lhs => rw [cvqcPrivate11_fourVariableChronologicalSum]
    conv_rhs => rw [cvqcPrivate11_fourVariableChronologicalSum]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]

private theorem cvqcPrivate11_fourVariableChronologicalSum_eq_histories {A : ℕ → Type*} [∀ k, Fintype (A k)] {M : Type*}
    [AddCommMonoid M] {S : ℕ → Type*} (next : ∀ k, S k → A k → S (k+1)) (accept : ∀ k, A k → Prop)
    (value : ∀ k, S k → M) (h : ℕ) (F : S 0) :
    cvqcPrivate11_fourVariableChronologicalSum next accept value 0 h F =
      ∑ t : ∀ i : Fin h, A i.val, if ∀ j : Fin h, accept j.val (t j) then value h (fourVariableChronologicalPath next F h t) else 0 := by
  induction h generalizing value with
  | zero => simp [cvqcPrivate11_fourVariableChronologicalSum,fourVariableChronologicalPath]
  | succ h ih =>
    rw [cvqcPrivate11_fourVariableChronologicalSum_last,ih]
    let Tape := ∀ j : Fin h, A j.val
    let E := (Equiv.prodComm Tape (A h)).trans (Fin.snocEquiv (fun i : Fin (h+1) => A i.val))
    rw [← E.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro t _
    have hInit (a : A h) : (fun i : Fin h => E (t,a) i.castSucc) = t := by
      funext i
      change Fin.snoc (α := fun j : Fin (h+1) => A j.val) t a i.castSucc = t i
      exact Fin.snoc_castSucc _ _ _
    have hLast (a : A h) : E (t,a) (Fin.last h) = a := by
      change Fin.snoc (α := fun j : Fin (h+1) => A j.val) t a (Fin.last h) = a
      exact Fin.snoc_last _ _
    have hAccept (a : A h) : (∀ j : Fin (h+1), accept j.val (E (t,a) j)) ↔
        (∀ j : Fin h, accept j.val (t j)) ∧ accept h a := by
      constructor
      · intro ha
        exact ⟨fun i => congrFun (hInit a) i ▸ ha i.castSucc, hLast a ▸ ha (Fin.last h)⟩
      · rintro ⟨hT,hA⟩ j
        exact Fin.lastCases ((hLast a).symm ▸ hA) (fun i => (congrFun (hInit a) i).symm ▸ hT i) j
    have hPath (a : A h) : fourVariableChronologicalPath next F (h+1) (E (t,a)) =
        next h (fourVariableChronologicalPath next F h t) a := by
      rw [fourVariableChronologicalPath,hInit,hLast]
    simp only [hAccept,hPath]
    by_cases ht : ∀ j : Fin h, accept j.val (t j)
    · rw [if_pos ht]
      exact Finset.sum_congr rfl (fun a _ => if_congr (and_iff_right ht).symm rfl rfl)
    · have hNo (a : A h) : ¬ ((∀ j : Fin h, accept j.val (t j)) ∧ accept h a) := fun h => ht h.1
      simp only [if_neg ht,if_neg (hNo _),Finset.sum_const_zero]

/-- Expose the complete paired native Pauli and clear paths even when
the original Four roster changes the packet width between jobs. -/
theorem nativeFourFramedSuffix_complete_variableHistories {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate11_Word m k))
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → S k → cvqcPrivate11_Key m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → cvqcPrivate11_Key m k → cvqcPrivate11_Word m k → S (k+1)) (finish : ∀ k, S k → C k → ℂ)
    (N : ℕ) (G : Matrix (Qubits n) (C 0) ℂ) (F : S 0) :
    let next (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) (p : cvqcPrivate11_Key m k × cvqcPrivate11_Word m k) :=
      (outer k X.1 X.2 p.1,clear k X.2 p.1 p.2)
    nativeFourFramedSuffix m accept outer clear finish 0 N G F =
      ∑ q : ∀ i : Fin N, cvqcPrivate11_Key m i.val, ∑ y : ∀ i : Fin N, cvqcPrivate11_Word m i.val,
        if ∀ j : Fin N, y j ∈ accept j.val then
          let X := fourVariableChronologicalPath next (G,F) N (fun i => (q i,y i))
          amplitudeDensity (X.1 *ᵥ finish N X.2)
        else 0 := by
  intro next
  let allowed (k : ℕ) (p : cvqcPrivate11_Key m k × cvqcPrivate11_Word m k) := p.2 ∈ accept k
  let value (k : ℕ) (X : Matrix (Qubits n) (C k) ℂ × S k) := amplitudeDensity (X.1 *ᵥ finish k X.2)
  have hSum (k h : ℕ) (A : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
      nativeFourFramedSuffix m accept outer clear finish k h A ψ =
        cvqcPrivate11_fourVariableChronologicalSum next allowed value k h (A,ψ) := by
    induction h generalizing k with
    | zero => rfl
    | succ h ih =>
      rw [nativeFourFramedSuffix,cvqcPrivate11_fourVariableChronologicalSum]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro q _
      simp only [next,allowed,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      exact Finset.sum_congr rfl (fun y _ => ih (k+1) (outer k A ψ q) (clear k ψ q y))
  rw [hSum,cvqcPrivate11_fourVariableChronologicalSum_eq_histories]
  let E : ((∀ i : Fin N, cvqcPrivate11_Key m i.val) × (∀ i : Fin N, cvqcPrivate11_Word m i.val)) ≃ (∀ i : Fin N, cvqcPrivate11_Key m i.val × cvqcPrivate11_Word m i.val) :=
    { toFun := fun q i => (q.1 i,q.2 i)
      invFun := fun t => (fun i => (t i).1,fun i => (t i).2)
      left_inv := fun _ => rfl
      right_inv := fun t => funext (fun i => Prod.eta (t i)) }
  rw [← E.sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : ∀ j : Fin N, y j ∈ accept j.val
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_pos h]
  · simp only [E,Equiv.coe_fn_mk,allowed,value,if_neg h]

end QSampVerif.Distillation

end


