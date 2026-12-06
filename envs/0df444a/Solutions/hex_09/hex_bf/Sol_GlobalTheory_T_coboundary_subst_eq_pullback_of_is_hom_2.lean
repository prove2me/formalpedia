-- Prove2me | solution 2 for GlobalTheory.T.coboundary_subst_eq_pullback_of_is_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T20:44:19.47248+00:00
-- url     : https://prove2.me/submissions/3df5f0f8-2024-4b7c-b780-65930125e345

import Mathlib
import Definitions.hex_b8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1SubstEqPull2OfIsHom
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_18.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Cob1SubstEqPull2OfIsHomStatement
import Theorems.hex_f8.hex_5b.Thm_GlobalTheory_Katz_CobPull_cob1_subst_eq_pull2_of_isHom_formal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), ∀ (ν : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R) (φ : Fin d → MvPowerSeries (Fin d) R), (∀ i, constantCoeff (μ i) = 0) → (∀ i, constantCoeff (ν i) = 0) → IsHom μ ν φ → ∀ f : MvPowerSeries (Fin d) R, cob1 μ (subst φ f) = pull2 φ (cob1 ν f) := by
  first | exact @GlobalTheory.Katz.CobPull.cob1_subst_eq_pull2_of_isHom_formal | exact GlobalTheory.Katz.CobPull.cob1_subst_eq_pull2_of_isHom_formal | (intros; apply GlobalTheory.Katz.CobPull.cob1_subst_eq_pull2_of_isHom_formal <;> assumption)
end _root_.GlobalTheory.T
