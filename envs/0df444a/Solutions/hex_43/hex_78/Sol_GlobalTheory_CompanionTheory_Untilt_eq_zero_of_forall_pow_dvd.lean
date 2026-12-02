-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Untilt.eq_zero_of_forall_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:09:12.513625+00:00
-- url     : https://prove2.me/submissions/38dda4f4-9a78-4b7b-96e9-0b8e73a8b322

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ec.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpSurjectiveKerSpan
import Definitions.hex_5a.hex_44.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UntiltAdicCompleteStatement
import Definitions.hex_9e.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemPow
import Definitions.hex_8e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleRootsLiftToTilt
import Theorems.hex_55.hex_64.Thm_GlobalTheory_CompanionTheory_Untilt_smodEq_span_pow_iff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt
variable {R : Type*} [CommRing R]
namespace GlobalTheory.CompanionTheory.Untilt
theorem _root_.solution {π x : R} (h : IsHausdorff (Ideal.span {π}) R)
    (hx : ∀ n : ℕ, π ^ n ∣ x) : x = 0 :=
  h.haus x fun n => (smodEq_span_pow_iff π x 0 n).2 (by simpa using hx n)
end GlobalTheory.CompanionTheory.Untilt
