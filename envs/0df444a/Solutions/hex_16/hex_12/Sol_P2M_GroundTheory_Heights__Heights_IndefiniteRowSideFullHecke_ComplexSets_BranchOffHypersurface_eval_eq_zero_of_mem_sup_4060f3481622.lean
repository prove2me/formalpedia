-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_BranchOffHypersurface_eval_eq_zero_of_mem_sup_4060f3481622
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:07:52.948177+00:00
-- url     : https://prove2.me/submissions/a2aa1099-318a-463b-a5c9-e3afdb462835

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Ideal.Maps

set_option autoImplicit false

theorem solution {n : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {b : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ}
    (hx : ∀ p ∈ J, MvPolynomial.eval x p = 0)
    (hb : MvPolynomial.eval x b = 0) :
    ∀ q ∈ J ⊔ Ideal.span {b}, MvPolynomial.eval x q = 0 := by
  have hJ : J ≤ RingHom.ker (MvPolynomial.eval x) := hx
  have hb' : Ideal.span {b} ≤ RingHom.ker (MvPolynomial.eval x) := by
    apply Ideal.span_le.mpr
    intro p hp
    have hp' : p = b := Set.mem_singleton_iff.mp hp
    subst p
    exact hb
  exact sup_le hJ hb'

#print axioms solution
