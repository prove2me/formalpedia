-- Prove2me | solution 1 for GlobalTheory.semilinear_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:37.788141+00:00
-- url     : https://prove2.me/submissions/22b04e42-a8ff-498b-83cc-8409a42d1707

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_b1.hex_05.Thm_GlobalTheory_SemilinTransport_semi_grp
import Theorems.hex_6e.hex_c6.Thm_GlobalTheory_SemilinTransport_semi_left_inv
import Theorems.hex_34.hex_49.Thm_GlobalTheory_SemilinTransport_semi_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD Formalism.RankGapBounds.FormsTensorLocalization
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.SemilinTransport
theorem solution : ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (mu : ι → ℕ → ℕ)
    (g : R ≃+* R), ∃ Φ : NablaT R N mu →+ NablaT R N mu, Function.Injective Φ ∧ (∀ (c : R) x, Φ (c • x) = g c • Φ x) ∧
    ∀ (h : ι → GL (Fin N) R), (∀ τ a b, g ((h τ : Matrix (Fin N) (Fin N) R) a b) = (h τ : Matrix (Fin N) (Fin N) R) a b) →
      ∀ x, Φ (grp R N mu h x) = grp R N mu h (Φ x) := by
  intro R _ ι _ _ N mu g
  refine ⟨semi N mu (g : R →+* R), fun y y' e => ?_, fun c x => semi_smul N mu _ c x,
    fun h hh x => semi_grp N mu g h hh x⟩
  rw [← semi_left_inv N mu g y, ← semi_left_inv N mu g y', e]
