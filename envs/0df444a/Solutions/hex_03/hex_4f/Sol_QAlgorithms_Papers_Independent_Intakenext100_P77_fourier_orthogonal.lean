-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P77.fourier_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:36:29.319723+00:00
-- url     : https://prove2.me/submissions/697708a1-d4c7-44d6-8652-2c144d8c1039

import Definitions.hex_fa.hex_d2.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P77
open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)
open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq


namespace H24

theorem add_self_q {n : ℕ} (a : Qubits n) : a + a = 0 := by
  funext x; show a x + a x = false; cases a x <;> rfl

theorem dot_add_left {n : ℕ} (a b c : Qubits n) :
    dotBits (a + b) c = dotBits a c + dotBits b c := by
  unfold dotBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show ((a k + b k) && c k) = (a k && c k) + (b k && c k)
  cases a k <;> cases b k <;> cases c k <;> rfl

theorem dot_comm {n : ℕ} (a b : Qubits n) : dotBits a b = dotBits b a := by
  unfold dotBits
  refine Finset.sum_congr rfl fun k _ => ?_
  cases a k <;> cases b k <;> rfl

theorem char_comm {n : ℕ} (a b : Qubits n) : character a b = character b a := by
  unfold character; rw [dot_comm]

theorem char_add_left {n : ℕ} (a b c : Qubits n) :
    character (a + b) c = character a c * character b c := by
  simp only [character, dot_add_left]
  have h1 : (false + false : Bool) = false := rfl
  have h2 : (false + true : Bool) = true := rfl
  have h3 : (true + false : Bool) = true := rfl
  have h4 : (true + true : Bool) = false := rfl
  cases dotBits a c <;> cases dotBits b c <;> simp [h1, h2, h3, h4]

theorem char_add_right {n : ℕ} (a b c : Qubits n) :
    character c (a + b) = character c a * character c b := by
  rw [char_comm, char_add_left, char_comm a, char_comm b]

theorem char_sq {n : ℕ} (a b : Qubits n) : character a b * character a b = 1 := by
  unfold character; split_ifs <;> simp

theorem char_conj {n : ℕ} (a b : Qubits n) : conj (character a b) = character a b := by
  unfold character; split_ifs <;> simp

theorem char_zero_left {n : ℕ} (b : Qubits n) : character 0 b = 1 := by
  have : dotBits 0 b = false := by
    unfold dotBits
    exact Finset.sum_eq_zero fun k _ => rfl
  simp [character, this]

theorem char_sum {n : ℕ} (a : Qubits n) :
    ∑ k : Qubits n, character a k = if a = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with h
  · subst h; simp [char_zero_left]
  · have : ∃ x, a x = true := by
      by_contra hc
      push_neg at hc
      exact h (funext fun x => by show a x = false; simpa using hc x)
    obtain ⟨x, hx⟩ := this
    set δ : Qubits n := fun y => decide (y = x) with hδ
    have hd : character a δ = -1 := by
      have : dotBits a δ = true := by
        unfold dotBits
        rw [Finset.sum_eq_single x]
        · simp [hδ, hx]
        · intro b _ hb; show (a b && decide (b = x)) = false; simp [hb]
        · simp
      simp [character, this]
    have e : ∑ k : Qubits n, character a k = ∑ k : Qubits n, character a (k + δ) :=
      (Fintype.sum_equiv (Equiv.addRight δ) (fun k => character a (k + δ))
        (fun k => character a k) fun k => rfl).symm
    simp only [char_add_right, hd, mul_neg, mul_one, Finset.sum_neg_distrib] at e
    have : (2 : ℂ) * ∑ k : Qubits n, character a k = 0 := by linear_combination e
    simpa using this

theorem append_add {n m : ℕ} (a c : Qubits n) (b d : Qubits m) :
    (Fin.append a b + Fin.append c d : Qubits (n + m)) = Fin.append (a + c) (b + d) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;> simp


theorem orth_of_inv {n : ℕ} {Q : Type} [Fintype Q] (E : Probes n Q)
    (hG : ∀ t i i', inner ℂ (errorPurification E (i + t)) (errorPurification E (i' + t))
      = inner ℂ (errorPurification E i) (errorPurification E i'))
    (k l : Qubits n) (hkl : k ≠ l) :
    inner ℂ (probeFourierComponent E k) (probeFourierComponent E l) = 0 := by
  unfold probeFourierComponent
  rw [inner_smul_left, inner_smul_right, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, char_conj]
  have hz : ∑ i : Qubits n, ∑ i' : Qubits n, character k i * (character l i' *
      inner ℂ (errorPurification E i) (errorPurification E i')) = 0 := by
    have r1 : ∀ i : Qubits n, ∑ i' : Qubits n, character k i * (character l i' *
        inner ℂ (errorPurification E i) (errorPurification E i'))
        = ∑ d : Qubits n, character (k + l) i * (character l d *
          inner ℂ (errorPurification E 0) (errorPurification E d)) := by
      intro i
      rw [← Fintype.sum_equiv (Equiv.addRight i)
        (fun d => character k i * (character l (d + i) *
          inner ℂ (errorPurification E i) (errorPurification E (d + i))))
        (fun i' => character k i * (character l i' *
          inner ℂ (errorPurification E i) (errorPurification E i'))) fun d => rfl]
      refine Finset.sum_congr rfl fun d _ => ?_
      have := hG i 0 d
      rw [zero_add] at this
      rw [this, char_add_right, char_add_left]
      ring
    simp only [r1]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, char_sum]
    have : k + l ≠ 0 := by
      intro h0
      apply hkl
      have : k + (k + l) = k + 0 := by rw [h0]
      rw [← add_assoc, add_self_q, zero_add, add_zero] at this
      exact this.symm
    simp [this]
  have hz' : ∑ x : Qubits n, ∑ x_1 : Qubits n, character l x_1 * (character k x *
      inner ℂ (errorPurification E x) (errorPurification E x_1)) = 0 := by
    rw [← hz]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [hz']; simp

theorem shift_purif {n d : ℕ}
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n) (i t e : Qubits n) (z : Qubits (n + n)) (q : Fin d) :
    errorPurification (conditionedSymmetric U e0 iT jT) (i + t) ((z + Fin.append (0 : Qubits n) t, q), e) =
      character (Fin.append (iT + jT) e) (Fin.append (0 : Qubits n) t) *
        errorPurification (conditionedSymmetric U e0 iT jT) i ((z, q), e) := by
  have h1 : Fin.append iT (i + t) + Fin.append jT (i + t + e) = Fin.append (iT + jT) e := by
    rw [append_add, ← add_assoc, add_self_q, zero_add]
  have h1' : Fin.append iT i + Fin.append jT (i + e) = Fin.append (iT + jT) e := by
    rw [append_add, ← add_assoc, add_self_q, zero_add]
  have h2 : Fin.append iT (i + t) + (z + Fin.append (0 : Qubits n) t) = Fin.append iT i + z := by
    rw [add_comm z, ← add_assoc, append_add, add_zero, add_assoc, add_self_q, add_zero]
  have h3 : Fin.append jT (i + t + e) + (z + Fin.append (0 : Qubits n) t) = Fin.append jT (i + e) + z := by
    have e3 : i + t + e + t = i + e := by
      rw [add_assoc i t e, add_comm t e, ← add_assoc, add_assoc, add_self_q, add_zero]
    rw [add_comm z, ← add_assoc, append_add, add_zero, e3]
  simp only [errorPurification, conditionedSymmetric, conditionOnTest, coherentBitSymmetrize,
    PiLp.smul_apply, smul_eq_mul, h1, h1', h2, h3, char_add_right]
  ring

end H24

theorem solution {n d : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n)
    (hpos : 0 < testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT (fun _ => false))
    (k l : Qubits n) (hkl : k ≠ l) :
    inner ℂ (probeFourierComponent (conditionedSymmetric U e0 iT jT) k)
      (probeFourierComponent (conditionedSymmetric U e0 iT jT) l) = 0 := by
  refine H24.orth_of_inv _ (fun t i i' => ?_) k l hkl
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply]
  rw [← Fintype.sum_equiv (Equiv.addRight (Fin.append (0 : Qubits n) t))
    (fun z => ∑ q, ∑ e,
      errorPurification (conditionedSymmetric U e0 iT jT) (i' + t) ((z + Fin.append (0 : Qubits n) t, q), e) *
      conj (errorPurification (conditionedSymmetric U e0 iT jT) (i + t) ((z + Fin.append (0 : Qubits n) t, q), e)))
    _ fun z => rfl]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [H24.shift_purif, H24.shift_purif, map_mul, H24.char_conj]
  linear_combination (errorPurification (conditionedSymmetric U e0 iT jT) i' ((z, q), e) *
    conj (errorPurification (conditionedSymmetric U e0 iT jT) i ((z, q), e))) *
    H24.char_sq (Fin.append (iT + jT) e) (Fin.append (0 : Qubits n) t)
