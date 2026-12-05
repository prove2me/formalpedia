-- Prove2me | Definitions.hex_38.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcision
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineExcision
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:59.274152+00:00
-- url     : https://prove2.me/theorems/389ecb15-1293-5a3d-a259-e815f2aefa39
-- title:
--   The affine line is the complement of infinity
-- statement:
--   The image of $\mathbb A^1_A$ in $\mathbb P^1_A$ is the complement of the section at infinity.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_24.hex_0d.Def_WeilConjectures_P1Proper_HigherDirectImageExactnessComplement
import Definitions.hex_08.hex_3e.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidLeray
import Definitions.hex_34.hex_e8.Def_WeilConjectures_TraceFormula_FinitenessStratClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The affine line is the complement of infinity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι not_mem_of_ιV_mem_range_ιU mem_range_ιU_of_not_mem)


namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

set_option backward.isDefEq.respectTransparency.types false in

theorem affineLine_range : Set.range (P1.ιU A) = (Set.range (infι A))ᶜ := by
  ext x
  constructor
  · intro hx
    rintro ⟨y, rfl⟩
    rw [infι, Scheme.Hom.comp_apply] at hx
    apply not_mem_of_ιV_mem_range_ιU A _ hx
    change (Polynomial.X : Polynomial A) ∈
      Ideal.comap (Polynomial.evalRingHom (0 : A)) y.asIdeal
    rw [Ideal.mem_comap, Polynomial.coe_evalRingHom, Polynomial.eval_X]
    exact y.asIdeal.zero_mem
  · intro hx
    rcases P1.mem_range A x with h | ⟨p, rfl⟩
    · exact h
    apply mem_range_ιU_of_not_mem A p
    intro hp
    apply hx
    have hr := range_comap_of_surjective _ _
      (show Function.Surjective (Polynomial.evalRingHom (0 : A)) from
        fun a ↦ ⟨Polynomial.C a, by simp⟩)
    let p₀ : PrimeSpectrum (Polynomial A) := p
    have hp' : p₀ ∈
        Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : A))) := by
      rw [hr, Polynomial.ker_evalRingHom, map_zero, sub_zero, PrimeSpectrum.mem_zeroLocus,
        SetLike.coe_subset_coe, Ideal.span_le, Set.singleton_subset_iff]
      exact hp
    obtain ⟨y, hy⟩ := hp'
    exact ⟨y, by rw [infι, Scheme.Hom.comp_apply]; exact congrArg _ hy⟩

variable {D P S : Scheme.{0}} (i : D ⟶ P) (p : P ⟶ S) [IsClosedImmersion i]

end WeilConjectures.PoincareDuality.TraceFK


