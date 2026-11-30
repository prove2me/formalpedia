-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.proj_mul_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:16.644258+00:00
-- url     : https://prove2.me/submissions/cbdc12a4-757c-48fe-ad41-acbafaaec519

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_ee.hex_26.Thm_GlobalTheory_CompanionTheory_RootsLC_pow_inv_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
variable {O S : Type*} [CommRing O] [IsDomain O] [CommRing S]
variable (φ : O →+* S) {ζ ω : O} {q : ℕ} {z : S}
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution (hq : ζ ^ q = 1) (hω : ζ * ω = 1) (hz : z ^ q = 1) (k : ℕ) :
    proj φ ω q z k * (z - φ ζ ^ k) = 0 := by
  have hw : (z * φ ω ^ k) ^ q = 1 := by
    rw [mul_pow, hz, one_mul, ← pow_mul, mul_comm k q, pow_mul, ← map_pow, pow_inv_eq_one hq hω,
      map_one, one_pow]
  have h1 : proj φ ω q z k * (z * φ ω ^ k - 1) = 0 := by
    rw [proj, geom_sum_mul, hw, sub_self]
  have h3 : φ ζ ^ k * φ ω ^ k = 1 := by
    rw [← mul_pow, ← map_mul, hω, map_one, one_pow]
  have h2 : z - φ ζ ^ k = φ ζ ^ k * (z * φ ω ^ k - 1) := by
    linear_combination (-z) * h3
  rw [h2, mul_left_comm, h1, mul_zero]
end GlobalTheory.CompanionTheory.RootsLC
