-- Prove2me | Definitions.hex_b9.hex_3c.Def_WeilConjectures_TraceFormula_FinitenessRadGenPerfHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenPerfHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:03:01.45219+00:00
-- url     : https://prove2.me/theorems/b93cc24d-8d38-5d64-bde7-4ff8f967525a
-- title:
--   Smoothness of integral closures over a perfect field
-- statement:
--   The integral closure of $k[X]$ in $D$ is finite (`finite_integralClosure_of_domain`) and, for $k$ perfect and $D$ integrally closed, smooth over $k$ (`smooth_integralClosure_of_domain`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_9c.hex_48.Thm_Algebra_Smooth_of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField
import Theorems.hex_79.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_injective
import Definitions.hex_93.hex_bd.Def_WeilConjectures_TraceFormula_FinitenessRadGenPerf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Smoothness of integral closures over a perfect field -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

variable (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra k[X] F]
  [IsScalarTower k k[X] F] [Algebra (RatFunc k) F] [IsScalarTower k[X] (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra.IsSeparable (RatFunc k) F]

section Domain

variable (D : Type) [CommRing D] [IsDomain D] [Algebra k D] [Algebra k[X] D]
  [IsScalarTower k k[X] D] [Algebra.FiniteType k[X] D]

omit [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra.IsSeparable (RatFunc k) F] [IsScalarTower k k[X] D] [Algebra k D] in

lemma finite_integralClosure_of_domain : Module.Finite k[X] (integralClosure k[X] D) :=
  finite_integralClosure_of_injective k k[X] D (fun _ : Unit ↦ D) (fun _ ↦ AlgHom.id _ _)
    fun _ _ h ↦ h ()

omit [Field F] [Algebra k F] [Algebra k[X] F] [IsScalarTower k k[X] F] [Algebra (RatFunc k) F]
  [IsScalarTower k[X] (RatFunc k) F] [FiniteDimensional (RatFunc k) F]
  [Algebra.IsSeparable (RatFunc k) F] in

theorem smooth_integralClosure_of_domain [PerfectField k] [IsIntegrallyClosed D] (g : k[X])
    (hg0 : algebraMap k[X] D g ≠ 0)
    (hg : ∀ d : D, ∃ n : ℕ, IsIntegral k[X] (algebraMap k[X] D g ^ n * d)) :
    Algebra.Smooth k (integralClosure k[X] D) := by
  have := finite_integralClosure_of_domain k D
  have : IsIntegrallyClosed (integralClosure k[X] D) :=
    isIntegrallyClosed_integralClosure_of_away k[X] D g hg0 hg
  have : Algebra.FiniteType k (integralClosure k[X] D) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType k k[X]) inferInstance
  have : Ring.KrullDimLE 1 (integralClosure k[X] D) :=
    Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr fun I hI hp ↦
      Ring.DimensionLEOne.maximalOfPrime hI hp
  exact Algebra.Smooth.of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField k _

end Domain

end WeilConjectures.TraceFormula.Finiteness


