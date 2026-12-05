-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:04.995811+00:00
-- url     : https://prove2.me/submissions/fc4c639a-1c18-4593-85c0-9ef9a57de394

import Mathlib
import Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem
import Theorems.hex_ba.hex_12.Thm_WeilConjectures_Etale_HenselPair_exists_completeOrthogonalIdempotents_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.exists_isIdempotentElem_mk_eq_of_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

/-- Idempotents lift along quotients of a finite algebra over a henselian local ring -/
theorem _root_.solution {A : Type u} [CommRing A]
    [HenselianLocalRing A] {C : Type v} [CommRing C] [Algebra A C] [Module.Finite A C]
    (J : Ideal C) {ē : C ⧸ J} (hē : IsIdempotentElem ē) :
    ∃ e : C, IsIdempotentElem e ∧ Ideal.Quotient.mk J e = ē := by
  classical
  obtain ⟨n, ε, hε, hmax⟩ := exists_completeOrthogonalIdempotents_finite (A := A) C
  let q := Ideal.Quotient.mk J

  have key : ∀ i, ē * q (ε i) = 0 ∨ ē * q (ε i) = q (ε i) := by
    intro i
    by_contra hcon
    push Not at hcon
    obtain ⟨h0, h1⟩ := hcon
    have hqi : IsIdempotentElem (q (ε i)) := (hε.idem i).map q
    have hx : IsIdempotentElem (ē * q (ε i)) := hē.mul hqi
    have hy : IsIdempotentElem (q (ε i) - ē * q (ε i)) := by
      have : q (ε i) - ē * q (ε i) = (1 - ē) * q (ε i) := by ring
      rw [this]; exact hē.one_sub.mul hqi
    obtain ⟨M, hM, hxM⟩ := exists_isMaximal_notMem_of_isIdempotentElem hx h0
    obtain ⟨M', hM', hyM'⟩ := exists_isMaximal_notMem_of_isIdempotentElem hy (sub_ne_zero.mpr h1.symm)
    have hc : ∀ {N : Ideal (C ⧸ J)}, N.IsMaximal → ∀ {w}, w * q (ε i) ∉ N →
        ε i ∉ N.comap q := fun _ _ hw hmem ↦ hw (Ideal.mul_mem_left _ _ hmem)
    have hy' : (1 - ē) * q (ε i) ∉ M' := by
      have : q (ε i) - ē * q (ε i) = (1 - ē) * q (ε i) := by ring
      rwa [← this]
    have hMM := hmax i _ _ (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective)
      (Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective) (hc hM hxM)
      (hc hM' hy')
    have hMM' : M = M' := Ideal.comap_injective_of_surjective q Ideal.Quotient.mk_surjective hMM
    subst hMM'
    have hprod : (ē * q (ε i)) * (q (ε i) - ē * q (ε i)) = 0 := by
      have h2 : q (ε i) * q (ε i) = q (ε i) := hqi.eq
      have h3 : ē * ē = ē := hē.eq
      linear_combination (-(q (ε i) * q (ε i))) * h3
    have hmem : (ē * q (ε i)) * (q (ε i) - ē * q (ε i)) ∈ M := hprod ▸ M.zero_mem
    rcases hM.isPrime.mem_or_mem hmem with h | h
    · exact hxM h
    · exact hyM' h
  let S := Finset.univ.filter fun i ↦ ē * q (ε i) = q (ε i)
  refine ⟨∑ i ∈ S, ε i, hε.1.isIdempotentElem_sum, ?_⟩
  have hsum : ē = ∑ i, ē * q (ε i) := by
    rw [← Finset.mul_sum, ← map_sum, hε.complete, map_one, mul_one]
  rw [map_sum, hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i ↦ ē * q (ε i) = q (ε i))]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i ↦ ¬ ē * q (ε i) = q (ε i)), add_zero]
  · exact Finset.sum_congr rfl fun i hi ↦ ((Finset.mem_filter.mp hi).2).symm
  · intro i hi
    exact (key i).resolve_right (Finset.mem_filter.mp hi).2

end WeilConjectures.Etale.HenselPair
end

end
