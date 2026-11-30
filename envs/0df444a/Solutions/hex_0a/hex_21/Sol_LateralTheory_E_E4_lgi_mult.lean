-- Prove2me | solution 1 for LateralTheory.E.E4.lgi_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:15:30.004309+00:00
-- url     : https://prove2.me/submissions/eb153362-3fa3-4539-8d01-b53077d10753

import Mathlib
import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Theorems.hex_ea.hex_8d.Thm_LateralTheory_E_E4_lgi_adjoin_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution {k L : Type} [Field k] [Field L] [Algebra k L] (s c : L) (hc : c ∈ Algebra.adjoin k {s})
    (hc0 : c ≠ 0) (x : L) (hx : IsIntegral (Algebra.adjoin k {s, c⁻¹}) x) :
    ∃ M : ℕ, IsIntegral (Algebra.adjoin k {s}) (c ^ M * x) := by
  set R := Algebra.adjoin k {s}
  set A := Algebra.adjoin k {s, c⁻¹}
  obtain ⟨p, hpm, hp⟩ := hx
  have hD : ∀ i, ∃ m : ℕ, c ^ m * (p.coeff i : L) ∈ R := fun i => lgi_adjoin_le s c hc hc0 (p.coeff i).2
  choose m hm using hD
  set M := ∑ i ∈ Finset.range (p.natDegree + 1), m i
  have hM : ∀ i, c ^ M * (p.coeff i : L) ∈ R := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · have hle : m i ≤ M := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      rw [show M = (M - m i) + m i by omega, pow_add, mul_assoc]
      exact R.mul_mem (R.pow_mem hc _) (hm i)
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  set q : L[X] := C (c ^ M) * p.map (algebraMap A L)
  have hl : q ∈ lifts (algebraMap R L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    refine ⟨⟨c ^ M * (p.coeff n : L), hM n⟩, ?_⟩
    show _ = (C (c ^ M) * p.map (algebraMap A L)).coeff n
    rw [coeff_C_mul, coeff_map]; rfl
  obtain ⟨Q, hQ0⟩ := hl
  have hQ : Q.map (algebraMap R L) = q := hQ0
  have hinj : Function.Injective (algebraMap R L) := Subtype.val_injective
  have hlc : (algebraMap R L) Q.leadingCoeff = c ^ M := by
    rw [← leadingCoeff_map_of_injective hinj, hQ]
    simp only [q, leadingCoeff_mul, leadingCoeff_C, (hpm.map (algebraMap A L)).leadingCoeff, mul_one]
  have hQx : aeval x Q = 0 := by
    rw [aeval_def, ← eval_map, hQ]
    simp only [q, eval_mul, eval_C, eval_map]
    rw [hp, mul_zero]
  refine ⟨M, ?_⟩
  have := isIntegral_leadingCoeff_smul Q x hQx
  rw [Algebra.smul_def, hlc] at this
  exact this
end LateralTheory.E.E4
