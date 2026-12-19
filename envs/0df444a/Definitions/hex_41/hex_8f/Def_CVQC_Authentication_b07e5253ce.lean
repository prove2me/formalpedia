-- Prove2me | Definitions.hex_41.hex_8f.Def_CVQC_Authentication_b07e5253ce
-- name    : CVQC_Authentication_b07e5253ce
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:56:59.973377+00:00
-- url     : https://prove2.me/theorems/418f1a56-8318-5e71-9fca-caa695d48bbd
-- title:
--   Packet Pauli Composition
-- statement:
--   - **Packet Pauli Composition.** Sum the chronological Pauli branches of a fixed original path before evaluating the original surviving ciphertext map and clear state.
--   - **Packet Pauli Refinement.** The actual ciphertext operator of one complete native Pauli path. Its inputs include every recorded original prover reply and no selected strict plaintext word.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativePacketPauliComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliComposition.lean), [Lem_QSampVerif_NativePacketPauliRefinement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliRefinement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliComposition.lean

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

import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPauliComposition


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate1_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate1_WordPad (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate1_Word m k × cvqcPrivate1_Word m k

/-- Sum the chronological Pauli branches of a fixed original path before
evaluating the original surviving ciphertext map and clear state. -/
noncomputable def NativePacketReadPath.foldPauliRows {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {D : Type*} [AddCommMonoid D]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate1_Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (cvqcPrivate1_Word m k × C (k+1)) ℂ)
    (finish : ∀ k, Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → D) :
    (k h : ℕ) → Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → D
  | k,0,G,ψ => finish k G ψ
  | k,h+1,G,ψ =>
    let actual := nativePacketRawRound (R.step k) (R.select k) (R.msg k) (physical k) (R.raw k) *
      ((G * W k).submatrix (physical k) id)
    ∑ q : cvqcPrivate1_WordPad m k, ∑ y ∈ R.accept k,
      R.foldPauliRows physical U W finish (k+1) h (measuredPauliCoeff actual q)
        (fun c => (U k *ᵥ ψ) (y+q.1,c))

/-- Concatenate consecutive original Pauli blocks while preserving their
full ciphertext continuation and under-pad state at the common boundary. -/
theorem NativePacketReadPath.foldPauliRows_append {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {D : Type*} [AddCommMonoid D]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate1_Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (cvqcPrivate1_Word m k × C (k+1)) ℂ)
    (finish : ∀ k, Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → D)
    (k left right : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    R.foldPauliRows physical U W finish k (left+right) G ψ =
      R.foldPauliRows physical U W (fun j => R.foldPauliRows physical U W finish j right) k left G ψ := by
  induction left generalizing k with
  | zero => simp only [Nat.zero_add,NativePacketReadPath.foldPauliRows]
  | succ left ih =>
    rw [Nat.succ_add]
    simp only [NativePacketReadPath.foldPauliRows]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) _ _

/-- The native Born dyad is the evaluation of the exact chronological
branch sum on the original terminal pad and carried state. -/
theorem NativePacketReadPath.twirledSuffix_foldPauliRows {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate1_Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (cvqcPrivate1_Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U W endPad k h G ψ =
      R.foldPauliRows physical U W (fun j K u => amplitudeDensity (K *ᵥ (endPad j *ᵥ u))) k h G ψ := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [nativePacketTwirledSuffix,NativePacketReadPath.foldPauliRows]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) _ _

/-- Separate any two consecutive read blocks of a fixed physical native
suffix by evaluating the second block on the exact carried Pauli rows
of the first. The physical operator retains every original reply. -/
theorem NativePacketReadPath.twirledSuffix_append {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate1_Word m k × A k ≃ Qubits n)
    (U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (W : ∀ k, Matrix (C k) (cvqcPrivate1_Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k left right : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U W endPad k (left+right) G ψ =
      R.foldPauliRows physical U W (fun j =>
        nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U W endPad j right) k left G ψ := by
  simp only [R.twirledSuffix_foldPauliRows,R.foldPauliRows_append]
  apply congrArg (fun finish => R.foldPauliRows physical U W finish k left G ψ)
  funext j K u
  exact (R.twirledSuffix_foldPauliRows physical U W endPad j right K u).symm

private theorem cvqcPrivate1_originalKey_at_cast {m : ℕ → ℕ} (key : ∀ i, cvqcPrivate1_WordPad m i)
    {a d : ℕ} (e : a = d) :
    Equiv.cast (congrArg (cvqcPrivate1_WordPad m) e) (key a) = key d := by
  cases e
  rfl

/-- Every original local pad-transport identity and the terminal key
identity can be read back from the chronological tape certificate. -/
theorem nativePacketTransportAlong_table_iff {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (W U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (P terminal : ∀ k, Matrix (C k) (C k) ℂ) (key : ∀ i, cvqcPrivate1_WordPad m i) (k h : ℕ) :
    loadedPadTransportAlong m C W U P terminal k h (futureUseMasksEquiv m k h (fun i => key (k+i))) ↔
      P (k+h) = terminal (k+h) ∧
      ∀ i, k ≤ i → i < k+h → ∃ phase : ZMod 2,
        W i * P i = PauliBinary.sign phase • ((wordPadMatrix (key i) ⊗ₖ P (i+1)) * U i) := by
  refine ⟨?_,fun hok => loadedPadTransportAlong_of_table m W U P terminal key k h hok.1 hok.2⟩
  induction h generalizing k with
  | zero =>
    intro hok
    exact ⟨by simpa only [Nat.add_zero,loadedPadTransportAlong] using hok, fun i h₁ h₂ => (by omega : False).elim⟩
  | succ h ih =>
    have hTail : (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).2 =
        futureUseMasksEquiv m (k+1) h (fun i => key (k+1+i)) := by
      dsimp only [futureUseMasksEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
        Fin.consEquiv_symm_apply,Fin.tail,Equiv.piCongrRight_apply,Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext i
      exact cvqcPrivate1_originalKey_at_cast key (by simp only [Fin.val_succ]; omega)
    intro hok
    change (∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase • ((wordPadMatrix (key k) ⊗ₖ P (k+1)) * U k)) ∧
      loadedPadTransportAlong m C W U P terminal (k+1) h
        (futureUseMasksEquiv m k (h+1) (fun i => key (k+i))).2 at hok
    rw [hTail] at hok
    have hEnd := ih (k+1) hok.2
    refine ⟨?_,?_⟩
    · rw [show k+(h+1) = k+1+h by omega]
      exact hEnd.1
    · intro i hlo hhi
      by_cases eq : i = k
      · exact eq ▸ hok.1
      · exact hEnd.2 i (by omega) (by omega)

/-- Join the physical pad transports of adjacent original read blocks.
The first block ends on the same live physical key matrix with which
the second block begins. -/
theorem nativePacketTransportAlong_append {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (W U : ∀ k, Matrix (cvqcPrivate1_Word m k × C (k+1)) (C k) ℂ)
    (P terminal : ∀ k, Matrix (C k) (C k) ℂ) (key : ∀ i, cvqcPrivate1_WordPad m i) (k left right : ℕ)
    (hLeft : loadedPadTransportAlong m C W U P P k left (futureUseMasksEquiv m k left (fun i => key (k+i))))
    (hRight : loadedPadTransportAlong m C W U P terminal (k+left) right
      (futureUseMasksEquiv m (k+left) right (fun i => key (k+left+i)))) :
    loadedPadTransportAlong m C W U P terminal k (left+right) (futureUseMasksEquiv m k (left+right) (fun i => key (k+i))) := by
  obtain ⟨_,hL⟩ := (nativePacketTransportAlong_table_iff m W U P P key k left).mp hLeft
  obtain ⟨hEnd,hR⟩ := (nativePacketTransportAlong_table_iff m W U P terminal key (k+left) right).mp hRight
  apply loadedPadTransportAlong_of_table m W U P terminal key k (left+right)
  · rwa [← Nat.add_assoc]
  · intro i h₁ h₂
    by_cases hj : i < k+left
    · exact hL i h₁ hj
    · exact hR i (Nat.le_of_not_lt hj) (by omega)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketPauliRefinement


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7800
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection Distillation
open scoped Matrix Kronecker Classical MatrixOrder ComplexOrder

private abbrev cvqcPrivate2_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate2_Label (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate2_Word m k × cvqcPrivate2_Word m k

/-- The actual ciphertext operator of one complete native Pauli path.
Its inputs include every recorded original prover reply and no selected
strict plaintext word. -/
noncomputable def NativePacketReadPath.fixedPauliOperator {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Word m k × A k ≃ Qubits n)
    (W : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (Qubits n) (C k) ℂ →
      Matrix (Qubits n) (C (physicalReadPathEnd k h)) ℂ
  | _,0,_,K => K
  | k,h+1,q,K =>
    let K' := nativePreparedPacketPauliBranch (R.step k) (R.select k) (R.msg k) (physical k) (W k) K (R.raw k) q.1
    R.fixedPauliOperator physical W (k+1) h q.2 K'

/-- Follow one complete raw and Pauli path on the original native prover
without introducing a measured-packet factor in its workspace. -/
noncomputable def NativePacketReadPath.fixedDirectPauliOperator {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (Qubits n) (C k) ℂ →
      Matrix (Qubits n) (C (physicalReadPathEnd k h)) ℂ
  | _,0,_,K => K
  | k,h+1,q,K =>
    let K' := nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) (K * (W k)ᴴ) (R.raw k) q.1
    R.fixedDirectPauliOperator W (k+1) h q.2 K'

theorem NativePacketReadPath.fixedPauliOperator_eq_direct {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Word m k × A k ≃ Qubits n)
    (W : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ)
    (k h : ℕ) (q : FutureUseMasks m k h) (K : Matrix (Qubits n) (C k) ℂ) :
    R.fixedPauliOperator physical W k h q K = R.fixedDirectPauliOperator W k h q K := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [NativePacketReadPath.fixedPauliOperator,NativePacketReadPath.fixedDirectPauliOperator,ih,
      nativePreparedPacketPauliBranch, nativePacketResponsePauli_eq_factored (R.step _) (R.select _) (R.msg _) (physical _)]

private theorem cvqcPrivate2_fixedPathLabel_cast {m : ℕ → ℕ} (q : ∀ k, cvqcPrivate2_Label m k) {a b : ℕ} (e : a = b) :
    (Equiv.cast (congrArg (cvqcPrivate2_Label m) e)) (q a) = q b := by
  cases e
  rfl

/-- Identify the exact outer operator from the fixed original transcript
with an independently accumulated prefix history, using its true full
raw and Pauli coefficients at every cut. -/
theorem NativePacketReadPath.fixedDirectPauliOperator_eq_prefix {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ)
    (q : ∀ k, cvqcPrivate2_Label m k) (K : ∀ k, Matrix (Qubits n) (C k) ℂ) (k h : ℕ)
    (hStep : ∀ j, k ≤ j → j < k+h → K (j+1) =
      nativePacketResponsePauli (R.step j) (R.select j) (R.msg j) ((K j) * (W j)ᴴ) (R.raw j) (q j)) :
    R.fixedDirectPauliOperator W k h (futureUseMasksEquiv m k h (fun i => q (k+i.val))) (K k) =
      K (physicalReadPathEnd k h) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let tape := futureUseMasksEquiv m k (h+1) (fun i => q (k+i.val))
    have hTail : tape.2 = futureUseMasksEquiv m (k+1) h (fun i => q (k+1+i.val)) := by
      dsimp only [tape,futureUseMasksEquiv,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
        Fin.consEquiv_symm_apply,Fin.tail,Equiv.piCongrRight_apply,Pi.map_apply]
      apply congrArg (futureUseMasksEquiv m (k+1) h)
      funext i
      exact cvqcPrivate2_fixedPathLabel_cast q (by simp only [Fin.val_succ]; omega)
    change R.fixedDirectPauliOperator W (k+1) h tape.2
      (nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) ((K k) * (W k)ᴴ) (R.raw k) (q k)) = _
    rw [hTail,← hStep k le_rfl (by omega)]
    exact ih (k+1) (fun j hlo hhi => hStep j (by omega) (by omega))

/-- Identify the exact outer operator from the fixed original transcript
with an independently accumulated prefix history, using its true full
raw and Pauli coefficients at every cut. -/
theorem NativePacketReadPath.fixedPauliOperator_eq_prefix {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Word m k × A k ≃ Qubits n)
    (W : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ)
    (q : ∀ k, cvqcPrivate2_Label m k) (K : ∀ k, Matrix (Qubits n) (C k) ℂ) (k h : ℕ)
    (hStep : ∀ j, k ≤ j → j < k+h → K (j+1) =
      nativePreparedPacketPauliBranch (R.step j) (R.select j) (R.msg j) (physical j) (W j) (K j) (R.raw j) (q j)) :
    R.fixedPauliOperator physical W k h (futureUseMasksEquiv m k h (fun i => q (k+i.val))) (K k) =
      K (physicalReadPathEnd k h) := by
  rw [R.fixedPauliOperator_eq_direct]
  apply R.fixedDirectPauliOperator_eq_prefix
  intro j hj ht
  rw [nativePacketResponsePauli_eq_factored (R.step j) (R.select j) (R.msg j) (physical j)]
  exact hStep j hj ht

/-- The exact fixed-original-path Born expansion has a separate
outer physical Pauli history and a finite fiber of its compatible
strict clear rows. -/
theorem NativePacketReadPath.directTwirledSuffix_complete_histories {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (W U : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (K : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    let raw (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate2_Word m j) := R.accept j
    nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U (fun k => (W k)ᴴ) endPad k h K ψ =
      ∑ q : FutureUseMasks m k h, ∑ y : FutureUseOutcomes m raw accept k h,
        amplitudeDensity (R.fixedDirectPauliOperator W k h q K *ᵥ
          (endPad (physicalReadPathEnd k h) *ᵥ loadedSuffixPlain m C U raw accept k h q y ψ)) := by
  intro raw accept
  induction h generalizing k with
  | zero =>
    change amplitudeDensity (K *ᵥ (endPad k *ᵥ ψ)) = ∑ _ : Unit, ∑ _ : Unit, amplitudeDensity (K *ᵥ (endPad k *ᵥ ψ))
    simp
  | succ h ih =>
    let Q := FutureUseMasks m (k+1) h
    let Y := FutureUseOutcomes m raw accept (k+1) h
    let D := Matrix (Qubits n) (Qubits n) ℂ
    let F (q : cvqcPrivate2_Label m k) (y : cvqcPrivate2_Word m k) (p : Q) (t : Y) : D :=
      let K' := nativePacketResponsePauli (R.step k) (R.select k) (R.msg k) (K * (W k)ᴴ) (R.raw k) q
      let ψ' := fun c => (U k *ᵥ ψ) (y+q.1,c)
      amplitudeDensity (R.fixedDirectPauliOperator W (k+1) h p K' *ᵥ
        (endPad (physicalReadPathEnd (k+1) h) *ᵥ loadedSuffixPlain m C U raw accept (k+1) h p t ψ'))
    have hLeft : nativePacketDirectTwirledSuffix m R.step R.msg R.raw R.select R.accept U
        (fun k => (W k)ᴴ) endPad k (h+1) K ψ =
        ∑ q : cvqcPrivate2_Label m k, ∑ y ∈ R.accept k, ∑ p : Q, ∑ t : Y, F q y p t := by
      rw [nativePacketDirectTwirledSuffix]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      exact ih (k+1) _ _
    rw [hLeft]
    trans (∑ p : cvqcPrivate2_Label m k × Q, ∑ t : ↥(R.accept k) × Y, F p.1 t.1 p.2 t.2)
    swap
    · apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro t _
      simp only [F,NativePacketReadPath.fixedDirectPauliOperator,loadedSuffixPlain]
      have hSlice : (measuredWordSlice ((t.1 : cvqcPrivate2_Word m k)+p.1.1) *ᵥ (U k *ᵥ ψ)) =
          fun c => (U k *ᵥ ψ) ((t.1 : cvqcPrivate2_Word m k)+p.1.1,c) :=
        funext (nativeMeasuredWordSlice_mulVec _ _)
      rw [hSlice]
      rfl
    rw [Fintype.sum_prod_type (fun p : cvqcPrivate2_Label m k × Q => ∑ t : ↥(R.accept k) × Y, F p.1 t.1 p.2 t.2)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_coe_sort (R.accept k) (fun y => ∑ p : Q, ∑ t : Y, F q y p t),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Fintype.sum_prod_type (fun t : ↥(R.accept k) × Y => F q t.1 p t.2)).symm

/-- The exact fixed-original-path Born expansion has a separate
outer physical Pauli history and a finite fiber of its compatible
strict clear rows. -/
theorem NativePacketReadPath.twirledSuffix_complete_histories {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    {m : ℕ → ℕ} (R : NativePacketReadPath n m)
    (physical : ∀ k, cvqcPrivate2_Word m k × A k ≃ Qubits n)
    (W U : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (K : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    let raw (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate2_Word m j) := R.accept j
    nativePacketTwirledSuffix m R.step R.msg R.raw R.select physical R.accept U (fun k => (W k)ᴴ) endPad k h K ψ =
      ∑ q : FutureUseMasks m k h, ∑ y : FutureUseOutcomes m raw accept k h,
        amplitudeDensity (R.fixedPauliOperator physical W k h q K *ᵥ
          (endPad (physicalReadPathEnd k h) *ᵥ loadedSuffixPlain m C U raw accept k h q y ψ)) := by
  simpa only [R.fixedPauliOperator_eq_direct,nativePacketTwirledSuffix_eq_direct] using
    R.directTwirledSuffix_complete_histories W U endPad k h K ψ

/-- The compatible strict inner rows of one fixed raw and Pauli path
have at most the incoming clear-state mass. This works with every
contractive physical preparation and any of its strict fibers. -/
theorem nativePacket_strictRows_mass_le {C : ℕ → Type*} [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (m : ℕ → ℕ) (U : ∀ k, Matrix (cvqcPrivate2_Word m k × C (k+1)) (C k) ℂ)
    (raw : ∀ k, cvqcPrivate2_Word m k) (accept : ∀ k, cvqcPrivate2_Word m k → Finset (cvqcPrivate2_Word m k))
    (k h : ℕ) (hU : ∀ j, k ≤ j → j < k+h → (U j)ᴴ * U j ≤ 1)
    (q : FutureUseMasks m k h) (ψ : C k → ℂ) :
    (∑ y : FutureUseOutcomes m raw accept k h, nativePlainMass (loadedSuffixPlain m C U raw accept k h q y ψ)) ≤
      nativePlainMass ψ := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, nativePlainMass ψ) ≤ nativePlainMass ψ
    simp
  | succ h ih =>
    let Y := FutureUseOutcomes m raw accept (k+1) h
    let row (w : cvqcPrivate2_Word m k) := measuredWordSlice (A := C (k+1)) (w+q.1.1) *ᵥ (U k *ᵥ ψ)
    change (∑ y : ↥(accept k (raw k)) × Y,
      nativePlainMass (loadedSuffixPlain m C U raw accept (k+1) h q.2 y.2 (row y.1))) ≤ nativePlainMass ψ
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ w : ↥(accept k (raw k)), nativePlainMass (row w) := by
        apply Finset.sum_le_sum
        intro w _
        exact ih (k+1) (fun j hj hlt => hU j (by omega) (by omega)) q.2 (row w)
      _ ≤ ∑ w : cvqcPrivate2_Word m k, nativePlainMass (row w) := by
        rw [Finset.sum_coe_sort (accept k (raw k)) (fun w => nativePlainMass (row w))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ =>
          Finset.sum_nonneg fun c _ => sq_nonneg ‖row w c‖)
      _ = nativePlainMass (U k *ᵥ ψ) := nativePlainMass_rows (U k) ψ q.1.1
      _ ≤ nativePlainMass ψ := nativePlainMass_contraction (U k) (hU k le_rfl (by omega)) ψ

end QSampVerif.NativeFixedTranscript

end


