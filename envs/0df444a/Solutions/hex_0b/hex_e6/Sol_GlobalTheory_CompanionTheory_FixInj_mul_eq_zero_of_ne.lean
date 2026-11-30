-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixInj.mul_eq_zero_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:58:09.347471+00:00
-- url     : https://prove2.me/submissions/4d684c0d-990f-4435-8df6-e1a4cb702e05

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_2a.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentSumInjective
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_CompanionTheory_FixInj_coeff_zero_eq_zero_of_mem
import Theorems.hex_fb.hex_20.Thm_GlobalTheory_CompanionTheory_FixInj_idemSum_mul_teichmuller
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixInj
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.FixInj
theorem _root_.solution (A : PAlg l) (n : ℕ) [NeZero (l ^ n)] (e e' : ZMod (l ^ n) → A.A)
    (he : CompleteOrthogonalIdempotents e) (he' : CompleteOrthogonalIdempotents e')
    (hs : A.idemSum n e = A.idemSum n e') {a b : ZMod (l ^ n)} (hab : a ≠ b) :
    e a * e' b = 0 := by
  have h1 := idemSum_mul_teichmuller A n e he a (e' b)
  have h2 := idemSum_mul_teichmuller A n e' he' b (e a)
  rw [mul_comm (e' b) (e a)] at h2
  rw [hs, h2] at h1
  have hmem : (((a.val : ℤ) - (b.val : ℤ) : ℤ) : A.W) *
      WittVector.teichmuller l (e a * e' b) ∈ Ideal.span {(l : A.W) ^ n} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_intCast]
    push_cast
    exact (sub_mul _ _ _).trans (sub_eq_zero.2 h1.symm)
  have hnd : ¬ ((l : ℤ) ^ n ∣ ((a.val : ℤ) - (b.val : ℤ))) := by
    intro h
    apply hab
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((a.val : ℤ) - (b.val : ℤ)) (l ^ n)).2
      (by exact_mod_cast h)
    push_cast at h3
    simpa [sub_eq_zero] using h3
  have := coeff_zero_eq_zero_of_mem A n _ _ hnd hmem
  rwa [WittVector.teichmuller_coeff_zero] at this
end GlobalTheory.CompanionTheory.FixInj
