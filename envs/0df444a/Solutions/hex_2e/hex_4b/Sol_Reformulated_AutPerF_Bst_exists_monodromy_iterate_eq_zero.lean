-- Prove2me | solution 1 for Reformulated.AutPerF.Bst.exists_monodromy_iterate_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:52.038995+00:00
-- url     : https://prove2.me/submissions/fd0674d5-e53b-4f80-811e-c61aae9cec26

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Theorems.hex_30.hex_1f.Thm_Reformulated_AutPerF_Bst_monodromy_iterate_polynomialEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
variable [IsDomain R] [CharZero R] [ValuationRing R]
variable [IsAlgClosed (FractionRing R)]
namespace Reformulated.AutPerF.Bst
theorem _root_.solution (x : Bst p R) : ∃ n, (monodromy p R)^[n] x = 0 := by
  obtain ⟨f, rfl⟩ := (polynomialEquiv (pflat p R)).surjective x
  exact ⟨f.natDegree + 1, by
    rw [monodromy_iterate_polynomialEquiv, iterate_derivative_eq_zero (Nat.lt_succ_self _),
      map_zero, mul_zero]⟩
end Reformulated.AutPerF.Bst
