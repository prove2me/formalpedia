-- Prove2me | solution 1 for PvsNP.DelayedReadoutRank.first_pulse_forces_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T14:00:10.712523+00:00
-- url     : https://prove2.me/submissions/114f1107-4a54-4853-9bbe-733420e0f047

import Mathlib

set_option autoImplicit false

namespace PvsNP.DelayedReadoutRank

/-- A first nonzero readout after T zero ticks requires at least T+1
dimensions, even when the model is only required to fit one trajectory. -/
theorem dimension_of_first_nonzero {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (op : Module.End K V)
    (read : V →ₗ[K] K) (seed : V) (delay : ℕ)
    (quiet : ∀ t < delay, read ((op^t) seed) = 0)
    (pulse : read ((op^delay) seed) ≠ 0) :
    delay+1 ≤ Module.finrank K V := by
  classical
  let basis := Module.finBasis K V
  let left : Matrix (Fin (delay+1)) (Fin (Module.finrank K V)) K :=
    fun i s => read ((op^(delay-i.val)) (basis s))
  let right : Matrix (Fin (Module.finrank K V)) (Fin (delay+1)) K :=
    fun s j => basis.repr ((op^j.val) seed) s
  let hankel : Matrix (Fin (delay+1)) (Fin (delay+1)) K :=
    fun i j => read ((op^(delay-i.val+j.val)) seed)
  have factor : left * right = hankel := by
    ext i j
    rw [Matrix.mul_apply]
    let functional := read.comp (op^(delay-i.val))
    change (∑ s, functional (basis s) * basis.repr ((op^j.val) seed) s) =
      read ((op^(delay-i.val+j.val)) seed)
    calc
      _ = functional (∑ s, basis.repr ((op^j.val) seed) s • basis s) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, mul_comm]
      _ = read ((op^(delay-i.val+j.val)) seed) := by
        rw [basis.sum_repr, pow_add]
        rfl
  have triangular : hankel.IsUpperTriangular := by
    intro i j below
    apply quiet
    have hi := i.isLt
    have less : j.val < i.val := below
    omega
  have nonzero : ∀ i, hankel.diag i ≠ 0 := by
    intro i
    change read ((op^(delay-i.val+i.val)) seed) ≠ 0
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)]
    exact pulse
  have full : hankel.rank = delay+1 := by
    have same := Matrix.rank_mul_eq_right_of_isUpperTriangular
      hankel (1 : Matrix (Fin (delay+1)) (Fin (delay+1)) K) triangular nonzero
    simpa using same
  rw [← full, ← factor]
  exact (Matrix.rank_mul_le_left left right).trans (by simpa using Matrix.rank_le_card_width left)

/-- Each disjoint zero-to-pulse window forces a separate change of
phase if every phase fits a homogeneous model of dimension d. -/
theorem phase_cuts_of_pulse_windows {K I : Type} [Field K] [Fintype I]
    (values : ℕ → K) (cuts : Finset ℕ) (start : I → ℕ) (dimension : ℕ)
    (disjoint : ∀ i j, i ≠ j →
      start i + dimension ≤ start j ∨ start j + dimension ≤ start i)
    (quiet : ∀ i t, t < dimension → values (start i+t) = 0)
    (pulses : ∀ i, values (start i+dimension) ≠ 0)
    (phase : ∀ begin,
      (∀ boundary ∈ cuts, ¬(begin < boundary ∧ boundary ≤ begin+dimension)) →
      ∃ (op : Module.End K (Fin dimension → K))
        (read : (Fin dimension → K) →ₗ[K] K) (seed : Fin dimension → K),
        ∀ t ≤ dimension, values (begin+t) = read ((op^t) seed)) :
    Fintype.card I ≤ cuts.card := by
  classical
  have boundary_exists (i : I) : ∃ boundary ∈ cuts, start i < boundary ∧
      boundary ≤ start i + dimension := by
    by_contra absent
    have noBoundary (boundary : ℕ) (member : boundary ∈ cuts) :
        ¬(start i < boundary ∧ boundary ≤ start i+dimension) :=
      fun middle => absent ⟨boundary, member, middle⟩
    obtain ⟨op, read, seed, represents⟩ := phase (start i) noBoundary
    have lower := dimension_of_first_nonzero op read seed dimension
      (fun t before => (represents t (Nat.le_of_lt before)).symm.trans (quiet i t before))
      (fun zero => pulses i ((represents dimension le_rfl).trans zero))
    simp at lower
  choose boundary member bounds using boundary_exists
  let assigned : I → {b // b ∈ cuts} := fun i => ⟨boundary i, member i⟩
  have unique : Function.Injective assigned := by
    intro i j same
    by_contra distinct
    have sameValue : boundary i = boundary j := congrArg Subtype.val same
    have firstBounds := bounds i
    have secondBounds := bounds j
    rcases disjoint i j distinct with left | right <;> omega
  simpa using Fintype.card_le_of_injective assigned unique

#print axioms dimension_of_first_nonzero
#print axioms phase_cuts_of_pulse_windows

end PvsNP.DelayedReadoutRank

theorem solution {K V : Type} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (op : Module.End K V)
    (read : V →ₗ[K] K) (seed : V) (delay : ℕ)
    (quiet : ∀ t < delay, read ((op^t) seed) = 0)
    (pulse : read ((op^delay) seed) ≠ 0) :
    delay+1 ≤ Module.finrank K V := by
  exact PvsNP.DelayedReadoutRank.dimension_of_first_nonzero op read seed delay quiet pulse

#print axioms solution
