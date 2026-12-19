-- Prove2me | Definitions.hex_8e.hex_4b.Def_CVQC_Authentication_b90d056b27
-- name    : CVQC_Authentication_b90d056b27
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:17:12.912599+00:00
-- url     : https://prove2.me/theorems/8e4b5dc8-fd06-5974-8ec0-9db96aeb754c
-- title:
--   Packet Pauli Suffix
-- statement:
--   - **Packet Pauli Suffix.** The fixed original raw path on the native prover, restricted by its strict private decoding fiber at each cut. Every quantum continuation acts on the entire original prover register.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativePacketPauliSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliSuffix.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketPauliSuffix.lean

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

import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec



set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8700
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation CCZInjection
open scoped Matrix Kronecker Classical

private abbrev Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev Key (m : ℕ → ℕ) (k : ℕ) := Word m k × Word m k
private abbrev Density (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- The fixed original raw path on the native prover, restricted by its
strict private decoding fiber at each cut. Every quantum continuation
acts on the entire original prover register. -/
noncomputable def nativePacketPhysicalSuffix {n : ℕ} (m : ℕ → ℕ)
    (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (accept : ∀ k, Finset (Word m k)) :
    (k h : ℕ) → FutureUseMasks m k h → Density n →ₗ[ℂ] Density n
  | _, 0, _ => LinearMap.id
  | k, h+1, p =>
    if select k (raw k) + p.1.1 ∈ accept k then
      (nativePacketPhysicalSuffix m step msg raw select accept (k+1) h p.2).comp
        (physicalConjugation (answerOperator (step k) (msg k) (raw k)))
    else 0

private noncomputable def nativePacketDyad {R : Type*} (u : R → ℂ) : Matrix R R ℂ :=
  Matrix.vecMulVec u (star u)

private theorem nativePacketDyad_mulVec {R B : Type*} [Fintype R] (K : Matrix B R ℂ) (u : R → ℂ) :
    nativePacketDyad (K *ᵥ u) = K * nativePacketDyad u * Kᴴ := by
  rw [nativePacketDyad,nativePacketDyad,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

private theorem nativePacketDyad_sign {R : Type*} (z : ZMod 2) (u : R → ℂ) :
    nativePacketDyad (PauliBinary.sign z • u) = nativePacketDyad u := by
  have h : PauliBinary.sign z * star (PauliBinary.sign z) = 1 := by
    by_cases hz : z = 0 <;> simp [PauliBinary.sign,hz]
  ext r s
  simp only [nativePacketDyad,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul]
  calc
    _ = (PauliBinary.sign z * star (PauliBinary.sign z)) * (u r * star (u s)) := by ring
    _ = _ := by rw [h,one_mul]

/-- Once a measured-word label is fixed, a spectator-only matrix acts on
the exact surviving row and leaves the measured-word label alone. -/
theorem nativePacket_row_tensor {width : ℕ} {R : Type*} [Fintype R]
    (G : Matrix R R ℂ) (u : NativeMeasuredWord width × R → ℂ) (w : NativeMeasuredWord width) :
    (fun r => (((1 : Matrix (NativeMeasuredWord width) (NativeMeasuredWord width) ℂ) ⊗ₖ G) *ᵥ u) (w,r)) =
      G *ᵥ (fun r => u (w,r)) := by
  funext r
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.one_apply,
    ite_mul,one_mul,zero_mul]
  have h (x : NativeMeasuredWord width) :
      (∑ t, if w = x then G r t * u (x,t) else 0) =
        if x = w then ∑ t, G r t * u (w,t) else 0 := by
    by_cases hx : x = w
    · subst x
      simp only [if_true]
    · simp only [if_neg hx,if_neg (Ne.symm hx),Finset.sum_const_zero]
  calc
    _ = ∑ x : NativeMeasuredWord width, if x = w then ∑ t : R, G r t * u (w,t) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact h x
    _ = _ := by rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]

/-- Chronological Pauli expansion of an original fixed raw suffix.
The ciphertext side uses the actual reported physical operators. The
plaintext side follows the hidden under-pad rows of the prescribed gates. -/
noncomputable def nativePacketTwirledSuffix {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (accept : ∀ k, Finset (Word m k))
    (forward : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (backward : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ) :
    (k h : ℕ) → Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → Density n
  | k, 0, G, ψ => nativePacketDyad (G *ᵥ (endPad k *ᵥ ψ))
  | k, h+1, G, ψ =>
    let actual := nativePacketRawRound (step k) (select k) (msg k) (physical k) (raw k) *
      ((G * backward k).submatrix (physical k) id)
    ∑ q : Key m k, ∑ y ∈ accept k,
      nativePacketTwirledSuffix m step msg raw select physical accept forward backward endPad (k+1) h
        (measuredPauliCoeff actual q) (fun c => (forward k *ᵥ ψ) (y+q.1,c))

/-- The chronological Pauli expansion with the prover's original
workspace as a whole at every cut. The measured word is a coordinate
of the independent loaded plaintext chart. -/
noncomputable def nativePacketDirectTwirledSuffix {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (accept : ∀ k, Finset (Word m k))
    (forward : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (backward : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ) :
    (k h : ℕ) → Matrix (Qubits n) (C k) ℂ → (C k → ℂ) → Density n
  | k, 0, G, ψ => nativePacketDyad (G *ᵥ (endPad k *ᵥ ψ))
  | k, h+1, G, ψ =>
    ∑ q : Key m k, ∑ y ∈ accept k,
      nativePacketDirectTwirledSuffix m step msg raw select accept forward backward endPad (k+1) h
        (nativePacketResponsePauli (step k) (select k) (msg k) (G * backward k) (raw k) q)
        (fun c => (forward k *ᵥ ψ) (y+q.1,c))

theorem nativePacketTwirledSuffix_eq_direct {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (accept : ∀ k, Finset (Word m k))
    (forward : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (backward : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (endPad : ∀ k, Matrix (C k) (C k) ℂ)
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    nativePacketTwirledSuffix m step msg raw select physical accept forward backward endPad k h G ψ =
      nativePacketDirectTwirledSuffix m step msg raw select accept forward backward endPad k h G ψ := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    simp only [nativePacketTwirledSuffix,nativePacketDirectTwirledSuffix,
      nativePacketResponsePauli_eq_factored (step _) (select _) (msg _) (physical _),ih]
    rfl

/-- Average the actual independent consumed masks on an arbitrary native
prover suffix. The variable-width diagonal law is a conclusion of the
native raw-round twirl, transported through the supplied original pad
equalities at every cut. -/
theorem nativePacketPhysicalSuffix_eq_directTwirled {n : ℕ} {C : ℕ → Type*}
    [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (accept : ∀ k, Finset (Word m k))
    (forward : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (backward : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (P : ∀ k h, FutureUseMasks m k h → Matrix (C k) (C k) ℂ)
    (phase : ∀ k h, Key m k → FutureUseMasks m (k+1) h → ZMod 2)
    (hTransport : ∀ k h (p : Key m k) (tail : FutureUseMasks m (k+1) h) (ψ : C k → ℂ),
      P k (h+1) (p,tail) *ᵥ ψ =
        PauliBinary.sign (phase k h p tail) •
          (backward k *ᵥ (nativePacketInputPad p *ᵥ
            (((1 : Matrix (Word m k) (Word m k) ℂ) ⊗ₖ P (k+1) h tail) *ᵥ (forward k *ᵥ ψ)))))
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (nativePacketDyad (G *ᵥ (P k h tape *ᵥ ψ)))) =
    nativePacketDirectTwirledSuffix m step msg raw select accept forward backward (fun j => P j 0 ()) k h G ψ := by
  induction h generalizing k with
  | zero =>
    change (Fintype.card Unit : ℂ)⁻¹ •
      (∑ tape : Unit, nativePacketDyad (G *ᵥ (P k 0 tape *ᵥ ψ))) = nativePacketDyad (G *ᵥ (P k 0 () *ᵥ ψ))
    simp
  | succ h ih =>
    let Tail := FutureUseMasks m (k+1) h
    let L (tail : Tail) := nativePacketPhysicalSuffix m step msg raw select accept (k+1) h tail
    let Prep (tail : Tail) := ((1 : Matrix (Word m k) (Word m k) ℂ) ⊗ₖ P (k+1) h tail) *ᵥ (forward k *ᵥ ψ)
    let N := answerOperator (step k) (msg k) (raw k) * G * backward k
    let R := nativePacketResponsePauli (step k) (select k) (msg k) (G * backward k) (raw k)
    let χ (q : Key m k) (y : Word m k) (c : C (k+1)) := (forward k *ᵥ ψ) (y+q.1,c)
    let E (p : Key m k) (tail : Tail) : Density n :=
      if select k (raw k)+p.1 ∈ accept k then nativePacketDyad (N *ᵥ (nativePacketInputPad p *ᵥ Prep tail)) else 0
    have hStep (p : Key m k) (tail : Tail) :
        nativePacketPhysicalSuffix m step msg raw select accept k (h+1) (p,tail)
          (nativePacketDyad (G *ᵥ (P k (h+1) (p,tail) *ᵥ ψ))) = L tail (E p tail) := by
      rw [nativePacketPhysicalSuffix]
      by_cases hp : select k (raw k)+p.1 ∈ accept k
      · rw [if_pos hp]
        change L tail (answerOperator (step k) (msg k) (raw k) *
          nativePacketDyad (G *ᵥ (P k (h+1) (p,tail) *ᵥ ψ)) *
            (answerOperator (step k) (msg k) (raw k))ᴴ) = L tail (E p tail)
        rw [← nativePacketDyad_mulVec,hTransport k h p tail]
        simp only [E,if_pos hp,Matrix.mulVec_smul,nativePacketDyad_sign,Prep,← Matrix.mulVec_mulVec,N]
      · simp only [if_neg hp,LinearMap.zero_apply,E,map_zero]
    have hRaw (tail : Tail) :
        (Fintype.card (Key m k) : ℂ)⁻¹ • (∑ p : Key m k, E p tail) =
          ∑ q : Key m k, ∑ y ∈ accept k, nativePacketDyad (R q *ᵥ (P (k+1) h tail *ᵥ χ q y)) := by
      have hh := nativePacketResponse_originalPad_twirl (step k) (select k) (msg k) (G * backward k) (raw k)
        (accept k) (nativePacketDyad (Prep tail))
      dsimp only at hh
      rw [← Matrix.mul_assoc] at hh
      have hSlice (q : Key m k) (y : Word m k) :
          (fun c => Prep tail (y+q.1,c)) = P (k+1) h tail *ᵥ χ q y :=
        nativePacket_row_tensor (P (k+1) h tail) (forward k *ᵥ ψ) (y+q.1)
      simp only [← nativePacketDyad_mulVec,← Matrix.mulVec_mulVec] at hh
      have hh' : (Fintype.card (Key m k) : ℂ)⁻¹ • (∑ p : Key m k, E p tail) =
          ∑ q : Key m k, ∑ y ∈ accept k, nativePacketDyad (retainedDecodedPauliBranch R y q *ᵥ Prep tail) := by
        simpa only [E,N,R,← Matrix.mulVec_mulVec] using hh
      rw [hh']
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      rw [nativePacketDecodedPauliBranch_apply,hSlice,nativePacketDyad_sign]
    have hExpand : (Fintype.card (FutureUseMasks m k (h+1)) : ℂ) =
        (Fintype.card (Key m k) : ℂ) * (Fintype.card Tail : ℂ) := by
      change (Fintype.card (Key m k × Tail) : ℂ) = _
      rw [Fintype.card_prod,Nat.cast_mul]
    rw [hExpand,mul_inv_rev]
    change ((_ * _) : ℂ) • (∑ tape : Key m k × Tail, _) = _
    rw [Fintype.sum_prod_type]
    simp only [hStep]
    rw [Finset.sum_comm,← smul_smul]
    let pScale := (Fintype.card (Key m k) : ℂ)⁻¹
    let tScale := (Fintype.card Tail : ℂ)⁻¹
    let Q (tail : Tail) (q : Key m k) (y : Word m k) := L tail (nativePacketDyad (R q *ᵥ (P (k+1) h tail *ᵥ χ q y)))
    have hOne (tail : Tail) :
        pScale • (∑ p : Key m k, L tail (E p tail)) = ∑ q : Key m k, ∑ y ∈ accept k, Q tail q y := by
      simp only [← map_sum,← map_smul,pScale,Q]
      rw [hRaw tail]
    have hAll : pScale • (∑ tail : Tail, ∑ p : Key m k, L tail (E p tail)) =
        ∑ q : Key m k, ∑ y ∈ accept k, ∑ tail : Tail, Q tail q y := by
      calc
        _ = ∑ tail : Tail, pScale • (∑ p : Key m k, L tail (E p tail)) := Finset.smul_sum ..
        _ = ∑ tail : Tail, ∑ q : Key m k, ∑ y ∈ accept k, Q tail q y := Finset.sum_congr rfl (fun t _ => hOne t)
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          exact Finset.sum_comm
    rw [hAll]
    change tScale • (∑ q : Key m k, ∑ y ∈ accept k, ∑ tail : Tail, Q tail q y) = _
    rw [Finset.smul_sum]
    unfold nativePacketDirectTwirledSuffix
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro y _
    exact ih (k+1) (R q) (χ q y)

/-- Average the actual independent consumed masks on an arbitrary native
prover suffix. The variable-width diagonal law is a conclusion of the
native raw-round twirl, transported through the supplied original pad
equalities at every cut. -/
theorem nativePacketPhysicalSuffix_eq_twirled {n : ℕ} {A C : ℕ → Type*}
    [∀ k, Fintype (A k)] [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (select : ∀ k, Qubits (step k).outW.length → Word m k)
    (physical : ∀ k, Word m k × A k ≃ Qubits n)
    (accept : ∀ k, Finset (Word m k))
    (forward : ∀ k, Matrix (Word m k × C (k+1)) (C k) ℂ)
    (backward : ∀ k, Matrix (C k) (Word m k × C (k+1)) ℂ)
    (P : ∀ k h, FutureUseMasks m k h → Matrix (C k) (C k) ℂ)
    (phase : ∀ k h, Key m k → FutureUseMasks m (k+1) h → ZMod 2)
    (hTransport : ∀ k h (p : Key m k) (tail : FutureUseMasks m (k+1) h) (ψ : C k → ℂ),
      P k (h+1) (p,tail) *ᵥ ψ =
        PauliBinary.sign (phase k h p tail) •
          (backward k *ᵥ (nativePacketInputPad p *ᵥ
            (((1 : Matrix (Word m k) (Word m k) ℂ) ⊗ₖ P (k+1) h tail) *ᵥ (forward k *ᵥ ψ)))))
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : C k → ℂ) :
    (Fintype.card (FutureUseMasks m k h) : ℂ)⁻¹ •
      (∑ tape : FutureUseMasks m k h, nativePacketPhysicalSuffix m step msg raw select accept k h tape
        (nativePacketDyad (G *ᵥ (P k h tape *ᵥ ψ)))) =
    nativePacketTwirledSuffix m step msg raw select physical accept forward backward (fun j => P j 0 ()) k h G ψ := by
  exact (nativePacketPhysicalSuffix_eq_directTwirled m step msg raw select accept forward backward P phase
    hTransport k h G ψ).trans
      (nativePacketTwirledSuffix_eq_direct m step msg raw select physical accept forward backward
        (fun j => P j 0 ()) k h G ψ).symm

end QSampVerif.NativeFixedTranscript


