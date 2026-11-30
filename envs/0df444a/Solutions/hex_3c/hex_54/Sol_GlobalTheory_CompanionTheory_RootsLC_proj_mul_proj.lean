-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RootsLC.proj_mul_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:10:45.363289+00:00
-- url     : https://prove2.me/submissions/265178d1-3fcd-451f-99d1-ebf18c81621a

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2c.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLocalizationAwayInRing
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Definitions.hex_a4.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIdempotentLiftTiltStatement
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_CompanionTheory_RootsLC_proj_mul_sub
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RootsLC
variable {O S : Type*} [CommRing O] [IsDomain O] [CommRing S]
variable (φ : O →+* S) {ζ ω : O} {q : ℕ} {z : S}
namespace GlobalTheory.CompanionTheory.RootsLC
theorem _root_.solution (hq : ζ ^ q = 1) (hω : ζ * ω = 1) (hz : z ^ q = 1) (j k : ℕ) :
    proj φ ω q z j * proj φ ω q z k =
      φ (∑ i ∈ Finset.range q, (ζ ^ k * ω ^ j) ^ i) * proj φ ω q z k := by
  have hzk : z * proj φ ω q z k = φ ζ ^ k * proj φ ω q z k := by
    have := proj_mul_sub φ hq hω hz k
    linear_combination this
  have step : ∀ i : ℕ, (z * φ ω ^ j) ^ i * proj φ ω q z k =
      φ ((ζ ^ k * ω ^ j) ^ i) * proj φ ω q z k := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : φ ((ζ ^ k * ω ^ j) ^ (i + 1)) =
          φ ((ζ ^ k * ω ^ j) ^ i) * (φ ζ ^ k * φ ω ^ j) := by
        simp [pow_succ]
      rw [pow_succ, e]
      linear_combination (z * φ ω ^ j) * ih + φ ((ζ ^ k * ω ^ j) ^ i) * φ ω ^ j * hzk
  rw [map_sum, Finset.sum_mul]
  conv_lhs => rw [proj, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => step i
end GlobalTheory.CompanionTheory.RootsLC
