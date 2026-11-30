-- Prove2me | solution 1 for WeylAlgebra.eq_C_of_pderiv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:28.919747+00:00
-- url     : https://prove2.me/submissions/d3281cc0-d7cd-483b-8fc6-802758564782

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
public import Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
public import Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
public import Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
attribute [local simp] WeylAlgebra.rep_of
attribute [local simp] WeylAlgebra.rep_x_apply
attribute [local simp] WeylAlgebra.rep_y_apply


attribute [local simp] WeylAlgebra.nf_monomial

set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]
namespace WeylAlgebra
theorem _root_.solution (P : MvPolynomial σ (MvPolynomial σ R))
    (h : ∀ i, pderiv i P = 0) : P = C (P.coeff 0) := by
  classical
  have : CharZero (MvPolynomial σ R) := CharP.charP_to_charZero (MvPolynomial σ R)
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    exact hm (Finsupp.ext fun i => (hcon i).symm)
  have hsplit : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext k
    by_cases hk : k = i
    · subst hk; simp; omega
    · simp [Ne.symm hk]
  have h0 := congrArg (fun Q => Q.coeff (m - Finsupp.single i 1)) (h i)
  simp only [coeff_pderiv, hsplit] at h0
  rcases mul_eq_zero.mp (h0.trans (by simp)) with h0 | h0
  · exact h0
  · exact absurd h0 (Nat.cast_add_one_ne_zero _)
end WeylAlgebra
