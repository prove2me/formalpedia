-- Prove2me | solution 2 for PositivityTheory.Xgn.MonogenicSeparating.sep_poly
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:25:45.109135+00:00
-- url     : https://prove2.me/submissions/6112628b-8927-4697-b67a-d57e9b17382f

import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating
import Mathlib
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
theorem _root_.solution (E : Type) [Field E] [NumberField E] (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (a : 𝓞 E) : ∃ h : ℤ[X], aeval a h ∈ P ∧ aeval a (derivative h) ∉ P  := by
  classical
  by_cases h0 : P = ⊥
  · have hint : IsIntegral ℤ a := Algebra.IsIntegral.isIntegral a
    refine ⟨minpoly ℤ a, by rw [minpoly.aeval]; exact P.zero_mem, ?_⟩
    rw [h0, Ideal.mem_bot]
    intro h
    have hirr := minpoly.irreducible hint
    have hdvd := minpoly.isIntegrallyClosed_dvd hint h
    have hd0 : derivative (minpoly ℤ a) ≠ 0 := by
      intro hz
      have := Polynomial.natDegree_eq_zero_of_derivative_eq_zero hz
      have := minpoly.natDegree_pos hint
      omega
    have := Polynomial.natDegree_le_of_dvd hdvd hd0
    have := Polynomial.natDegree_derivative_lt (p := minpoly ℤ a) (by
      have := minpoly.natDegree_pos hint; omega)
    omega
  · haveI : P.IsMaximal := hP.isMaximal h0
    letI : Field (𝓞 E ⧸ P) := Ideal.Quotient.field P
    haveI : Finite (𝓞 E ⧸ P) := Ideal.finiteQuotientOfFreeOfNeBot P h0
    set k := 𝓞 E ⧸ P
    obtain ⟨p, hpc⟩ := CharP.exists k
    haveI := Fintype.ofFinite k
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right (CharP.char_ne_zero_of_finite k p)
    haveI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) k := ZMod.algebra k p
    set b : k := Ideal.Quotient.mk P a with hb
    have hint : IsIntegral (ZMod p) b := IsIntegral.of_finite _ _
    have hsep : (minpoly (ZMod p) b).Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hint)
    obtain ⟨h, hh⟩ := Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective (minpoly (ZMod p) b)
    have key : ∀ q : ℤ[X], Ideal.Quotient.mk P (aeval a q) = aeval b (q.map (Int.castRingHom (ZMod p))) := by
      intro q
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    refine ⟨h, ?_, ?_⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, key, hh, minpoly.aeval]
    · rw [← Ideal.Quotient.eq_zero_iff_mem, key, ← Polynomial.derivative_map, hh]
      exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
