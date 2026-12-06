-- Prove2me | solution 2 for GlobalTheory.semilinear_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:14.69753+00:00
-- url     : https://prove2.me/submissions/e3695695-1aad-4fd9-a431-37ae0dacaef8

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemilinearActionDualWeylTensor
import Theorems.hex_34.hex_49.Thm_GlobalTheory_SemilinTransport_semi_smul
import Theorems.hex_6e.hex_c6.Thm_GlobalTheory_SemilinTransport_semi_left_inv
import Theorems.hex_b1.hex_05.Thm_GlobalTheory_SemilinTransport_semi_grp
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (mu : ι → ℕ → ℕ)
    (g : R ≃+* R), ∃ Φ : NablaT R N mu →+ NablaT R N mu, Function.Injective Φ ∧ (∀ (c : R) x, Φ (c • x) = g c • Φ x) ∧
    ∀ (h : ι → GL (Fin N) R), (∀ τ a b, g ((h τ : Matrix (Fin N) (Fin N) R) a b) = (h τ : Matrix (Fin N) (Fin N) R) a b) →
      ∀ x, Φ (grp R N mu h x) = grp R N mu h (Φ x) := by
  intro R _ ι _ _ N mu g
  refine ⟨semi N mu (g : R →+* R), fun y y' e => ?_, fun c x => semi_smul N mu _ c x,
    fun h hh x => semi_grp N mu g h hh x⟩
  rw [← semi_left_inv N mu g y, ← semi_left_inv N mu g y', e]
end GlobalTheory
