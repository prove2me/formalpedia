-- Prove2me | solution 1 for GlobalTheory.FrobCongr.frob_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:52:04.778845+00:00
-- url     : https://prove2.me/submissions/37a5a858-36c3-43c4-8d16-0bad1213b2e5

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_bb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstSubIn
import Definitions.hex_e5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithm
import Definitions.hex_15.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoboundaryFrobeniusCommuteModPQuasiLog
import Theorems.hex_b9.hex_ef.Thm_GlobalTheory_FrobCongr_frob_eq_expand
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobCongr
variable {Q : Type} [CommRing Q]
namespace GlobalTheory.FrobCongr
theorem _root_.solution {σ τ : Type} [Finite σ] (p : ℕ) (hp : p ≠ 0) (s : Q →+* Q) {a : σ → MvPowerSeries τ Q}
    (ha : HasSubst a) (g : MvPowerSeries σ Q) :
    frob p s (subst a g) = subst (fun i => expand p hp (map s (a i))) (map s g) := by
  have ha' : HasSubst fun i => map s (a i) :=
    hasSubst_of_constantCoeff_nilpotent fun i => by
      rw [constantCoeff_map]; exact (ha.const_coeff i).map s
  rw [frob_eq_expand p hp, map_subst ha, expand_subst p hp ha']
end GlobalTheory.FrobCongr
