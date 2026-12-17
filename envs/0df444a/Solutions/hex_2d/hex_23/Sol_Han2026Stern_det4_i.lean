-- Prove2me | solution 1 for Han2026Stern.det4_i
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T08:12:45.634428+00:00
-- url     : https://prove2.me/submissions/81088299-99aa-4080-b0dd-19d98cf4655a

import Mathlib
import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
set_option autoImplicit false

set_option autoImplicit false

open Han2026Stern Polynomial

namespace Han2026Stern

lemma prod_add_mul_expand {ι : Type*} [DecidableEq ι] (t : ℤ) (a b : ι → ℤ) (s : Finset ι) :
    ∃ r : ℤ, ∏ i ∈ s, (a i + t * b i) =
      ∏ i ∈ s, a i + t * ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i + t ^ 2 * r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s hx ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨a x * r + b x * (∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i) + t * b x * r, ?_⟩
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx, hr,
      Finset.erase_insert hx]
    have hs : ∑ j ∈ s, b j * ∏ i ∈ (insert x s).erase j, a i =
        a x * ∑ j ∈ s, b j * ∏ i ∈ s.erase j, a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjx : j ≠ x := fun h => hx (h ▸ hj)
      rw [Finset.erase_insert_of_ne (Ne.symm hjx), Finset.prod_insert (fun h => hx (Finset.mem_of_mem_erase h))]
      ring
    rw [hs]
    ring

lemma det_updateCol_expand {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) (c : Fin m → ℤ) :
    (A.updateCol j c).det =
      ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) *
        (c (σ j) * ∏ i ∈ Finset.univ.erase j, A (σ i) i) := by
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  congr 2
  · simp
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [Finset.ne_of_mem_erase hi]

lemma det_updateCol_col {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) (j : Fin m) :
    (A.updateCol j (fun k => B k j)).det = (A.adjugate * B) j j := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]

theorem det4_i_arch {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (A + 2 • B).det ≡ A.det + 2 * (A.adjugate * B).trace [ZMOD 4] := by
  have key : ∀ σ : Equiv.Perm (Fin m), ∃ r : ℤ,
      ∏ i, (A + 2 • B) (σ i) i = ∏ i, A (σ i) i +
        2 * ∑ j, B (σ j) j * ∏ i ∈ Finset.univ.erase j, A (σ i) i + 2 ^ 2 * r := by
    intro σ
    obtain ⟨r, hr⟩ := prod_add_mul_expand 2 (fun i => A (σ i) i) (fun i => B (σ i) i) Finset.univ
    refine ⟨r, ?_⟩
    rw [← hr]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [two_smul, two_mul]
  choose r hr using key
  have hsum : (A + 2 • B).det = A.det + 2 * (A.adjugate * B).trace +
      4 * ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * r σ := by
    have htr : (A.adjugate * B).trace = ∑ j, (A.updateCol j (fun k => B k j)).det := by
      rw [Matrix.trace]
      exact Finset.sum_congr rfl fun j _ => (det_updateCol_col A B j).symm
    rw [htr]
    simp_rw [det_updateCol_expand]
    rw [Finset.sum_comm, Matrix.det_apply, Matrix.det_apply]
    simp_rw [Units.smul_def, zsmul_eq_mul, hr, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp_rw [mul_add, Finset.mul_sum, Int.cast_id]
    ring_nf
  rw [hsum]
  exact (Int.modEq_iff_dvd.mpr ⟨-(∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) * r σ), by ring⟩)


end Han2026Stern

open Polynomial

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Han2026Stern in
theorem solution {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    (A + 2 • B).det ≡ A.det + 2 * (A.adjugate * B).trace [ZMOD 4] := by
  apply Han2026Stern.det4_i_arch <;> assumption
