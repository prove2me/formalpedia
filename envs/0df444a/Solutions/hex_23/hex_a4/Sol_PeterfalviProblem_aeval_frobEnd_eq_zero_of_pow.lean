-- Prove2me | solution 1 for PeterfalviProblem.aeval_frobEnd_eq_zero_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:31.991336+00:00
-- url     : https://prove2.me/submissions/48e9d881-db91-48bc-b93c-095ee64bca84

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Theorems.hex_e5.hex_4f.Thm_PeterfalviProblem_aeval_frobEnd_self_eq_zero

set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (hq0 : q ≠ 0) (hpq : ¬ p ∣ q)
    {S : GaloisField p q} {c : (ZMod p)[X]} {n : ℕ} (hn : n ≠ 0)
    (h : aeval (frobEnd p q) (c ^ n) S = 0) : aeval (frobEnd p q) c S = 0 := by
  classical
  set m : (ZMod p)[X] := X ^ q - 1 with hm
  have hsq : Squarefree m := by
    have hsep : Polynomial.Separable m := by
      rw [hm]
      refine (X_pow_sub_one_separable_iff).mpr ?_
      simpa [Ne, ZMod.natCast_eq_zero_iff] using hpq
    exact hsep.squarefree
  have haux : ∀ y : GaloisField p q, ∀ a b : (ZMod p)[X],
      aeval (frobEnd p q) (a * b) y
        = aeval (frobEnd p q) a (aeval (frobEnd p q) b y) := by
    intro y a b
    rw [map_mul, Module.End.mul_apply]
  set g : (ZMod p)[X] := EuclideanDomain.gcd (c ^ n) m with hg
  -- Bézout: `g` kills `S`
  have hgS : aeval (frobEnd p q) g S = 0 := by
    have h1 : aeval (frobEnd p q) (c ^ n * EuclideanDomain.gcdA (c ^ n) m) S = 0 := by
      rw [mul_comm (c ^ n) _, haux S _ (c ^ n), h, map_zero]
    have h2 : aeval (frobEnd p q) (m * EuclideanDomain.gcdB (c ^ n) m) S = 0 := by
      rw [mul_comm m _, haux S _ m, hm, aeval_frobEnd_self_eq_zero p q hq0, map_zero]
    rw [hg, EuclideanDomain.gcd_eq_gcd_ab (c ^ n) m, map_add, LinearMap.add_apply, h1, h2,
      add_zero]
  -- `g` is squarefree (divides `m`) and divides `c ^ n`, hence divides `c`
  have hgc : g ∣ c := by
    have hgsq : Squarefree g :=
      Squarefree.squarefree_of_dvd (EuclideanDomain.gcd_dvd_right (c ^ n) m) hsq
    exact (hgsq.dvd_pow_iff_dvd hn).mp (EuclideanDomain.gcd_dvd_left _ _)
  obtain ⟨d, hd⟩ := hgc
  rw [hd, mul_comm, haux, hgS, map_zero]
end PeterfalviProblem
