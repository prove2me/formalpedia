-- Prove2me | solution 1 for GlobalTheory.T.liftedRatios_eval_ideal_mul_eq_zero_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:50:38.762485+00:00
-- url     : https://prove2.me/submissions/ceee733c-121e-4ff7-a3dd-e6bd1e37047e

import Mathlib
import Definitions.hex_71.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftedRatiosEvalIdealMulEqZeroSucc
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_a6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftedRatiosEvalIdealMulEqZeroSuccStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_9b.hex_c7.Thm_GlobalTheory_FormalAlg_JStep_ev_succ_C_mul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R), ∀ (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))) (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left), (∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e)) → ∀ (n : ℕ) (C : Charts I Y β n), ∀ (e : ℕ) (a : R) (F : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)), a ∈ I → C.ev e i F = 0 → C.ev (e + 1) i (MvPolynomial.C a * F) = 0 := by
  first | exact @GlobalTheory.FormalAlg.JStep.ev_succ_C_mul_eq_zero | exact GlobalTheory.FormalAlg.JStep.ev_succ_C_mul_eq_zero | (intros; apply GlobalTheory.FormalAlg.JStep.ev_succ_C_mul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
