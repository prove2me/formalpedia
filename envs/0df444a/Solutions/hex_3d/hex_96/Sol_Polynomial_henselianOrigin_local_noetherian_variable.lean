-- Prove2me | solution 1 for Polynomial.henselianOrigin_local_noetherian_variable
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:52:56.31773+00:00
-- url     : https://prove2.me/submissions/a1f9cecb-fde0-429b-9761-3a4396a80126

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Theorems.hex_95.hex_0c.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_pairHenselization
import Theorems.hex_5e.hex_2d.Thm_WeilConjectures_Etale_localHenselization_map_mem_maximalIdeal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianOrigin_local_noetherian_variable`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u

open IsLocalRing

namespace Polynomial

/-- $R\langle t\rangle$ is local noetherian with $t$ in its maximal ideal -/
theorem _root_.solution
    (R : Type u) [hRing : CommRing R] [hLocal : IsLocalRing R]
    [hNoetherian : IsNoetherianRing R] :
    IsLocalRing (henselianOrigin R) ∧
    IsNoetherianRing (henselianOrigin R) ∧
    algebraMap R[X] (henselianOrigin R) (X : R[X]) ∈
      maximalIdeal (henselianOrigin R) := by
  have : IsNoetherianRing (originPolynomialLocalization R) :=
    IsLocalization.isNoetherianRing (originPolynomialIdeal R).primeCompl _ inferInstance
  refine ⟨inferInstance, WeilConjectures.Etale.HenselNoeth.isNoetherianRing_pairHenselization
    (maximalIdeal (originPolynomialLocalization R)), ?_⟩
  have hX : (X : R[X]) ∈ originPolynomialIdeal R := by
    change (X : R[X]).coeff 0 ∈ maximalIdeal R
    rw [coeff_X_zero]
    exact (maximalIdeal R).zero_mem
  have hLocalX : algebraMap R[X] (originPolynomialLocalization R) (X : R[X]) ∈
      maximalIdeal (originPolynomialLocalization R) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem (algebraMap R[X] (originPolynomialLocalization R)) hX
  have hHenselX := WeilConjectures.Etale.localHenselization_map_mem_maximalIdeal
    (originPolynomialLocalization R)
    (algebraMap R[X] (originPolynomialLocalization R) (X : R[X])) hLocalX
  rw [IsScalarTower.algebraMap_apply R[X] (originPolynomialLocalization R)
    (henselianOrigin R)]
  exact hHenselX

end Polynomial
end

end
