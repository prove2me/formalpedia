-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.monodromy_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:36:33.636183+00:00
-- url     : https://prove2.me/submissions/f3c023ad-c37d-473c-8b5c-230f69321f38

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat



set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u v
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
open tateModule
open Reformulated.AutPerF.Bst
open Polynomial
namespace Reformulated.AutPerF.Bst
theorem _root_.solution (ϖ : PFlat p R) (f : (Bcris p R)[X]) :
    monodromy p R (aeval (logFlat ϖ) f) = -aeval (logFlat ϖ) (derivative f) := by
  rw [Derivation.map_aeval, monodromy_logFlat, smul_neg, smul_eq_mul, mul_one]
end Reformulated.AutPerF.Bst
