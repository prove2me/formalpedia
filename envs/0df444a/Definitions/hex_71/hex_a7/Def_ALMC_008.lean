-- Prove2me | Definitions.hex_71.hex_a7.Def_ALMC_008
-- name    : ALMC_008
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:45:17.433172+00:00
-- url     : https://prove2.me/theorems/71a77525-e958-59a2-b850-abf83c837cd3
-- title:
--   Almost-linear modular composition library, part 008
-- statement:
--   Part `ALMC_008` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Polynomial.QuotientExtraction` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_001`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.RingTheory.AdjoinRoot
import Definitions.hex_8a.hex_88.Def_ALMC_001

section
namespace DivisionFree.PolynomialArithmetic
theorem eq_of_mk_eq_of_degree_lt {R : Type*} [CommRing R]
    (f : Polynomial R) (hf : f.Monic) {p q : Polynomial R}
    (hp : p.degree < f.degree) (hq : q.degree < f.degree)
    (h : AdjoinRoot.mk f p = AdjoinRoot.mk f q) : p = q := by
  classical
  by_cases hR : Nontrivial R
  · letI := hR
    have hpmod : p %ₘ f = p :=
      (Polynomial.modByMonic_eq_self_iff hf).2 hp
    have hqmod : q %ₘ f = q :=
      (Polynomial.modByMonic_eq_self_iff hf).2 hq
    have hdecode := congrArg (AdjoinRoot.modByMonicHom hf) h
    rw [AdjoinRoot.modByMonicHom_mk, hpmod,
      AdjoinRoot.modByMonicHom_mk, hqmod] at hdecode
    exact hdecode
  · letI : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    exact Subsingleton.elim _ _
theorem vectorPolynomial_quotient_injective {R : Type*} [CommRing R]
    (f : Polynomial R) (hf : f.Monic) (D : ℕ)
    (hdegree : f.degree = (D : WithBot ℕ)) :
    Function.Injective (fun x : Fin D → R =>
      AdjoinRoot.mk f (vectorPolynomial D x)) := by
  classical
  intro x y hxy
  apply vectorPolynomial_injective
  apply eq_of_mk_eq_of_degree_lt f hf
  · rw [hdegree]
    exact_mod_cast Polynomial.ofFn_degree_lt x
  · rw [hdegree]
    exact_mod_cast Polynomial.ofFn_degree_lt y
  · exact hxy
theorem vector_eq_of_mk_eq {R : Type*} [CommRing R]
    (f : Polynomial R) (hf : f.Monic) (D : ℕ)
    (hdegree : f.degree = (D : WithBot ℕ))
    (x y : Fin D → R)
    (hxy : AdjoinRoot.mk f (vectorPolynomial D x) =
      AdjoinRoot.mk f (vectorPolynomial D y)) : x = y :=
  vectorPolynomial_quotient_injective f hf D hdegree hxy
end DivisionFree.PolynomialArithmetic
end


