-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UntiltRegular.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:00.955844+00:00
-- url     : https://prove2.me/submissions/e19e00aa-2fe0-4176-8274-4745d77d3e8d

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ac.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectoidXiNonZeroDivisor
import Theorems.hex_57.hex_a5.Thm_GlobalTheory_CompanionTheory_UntiltRegular_mem_span_of_mul_mem_of_hom
import Theorems.hex_e0.hex_5b.Thm_CrystallineSemistableComparison_PAlg_xi_coeff_zero
import Theorems.hex_1c.hex_47.Thm_GroundTheory_PAdicHodge_AInf_xi_coeff_zero
import Theorems.hex_2d.hex_3c.Thm_GroundTheory_PAdicHodge_IsAdicSum_neg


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UntiltRegular
variable {W R : Type*} [CommRing W] [CommRing R]
namespace GlobalTheory.CompanionTheory.UntiltRegular
theorem _root_.solution {l : ℕ} [Fact l.Prime] (A : PAlg l) (y : A.W)
    (h : A.xi * y ∈ Ideal.span {(l : A.W)}) : y ∈ Ideal.span {(l : A.W)} := by
  refine mem_span_of_mul_mem_of_hom (WittVector.constantCoeff : A.W →+* A.A) (fun x => ?_) ?_ y h
  · rw [A.mem_span_l_iff x]
    exact Iff.rfl
  · have hc : (WittVector.constantCoeff : A.W →+* A.A) A.xi = -A.pi := A.xi_coeff_zero
    have hpi : A.pi ∈ nonZeroDivisors A.A := A.tf
    rw [hc, ← neg_one_mul]
    exact mul_mem isUnit_one.neg.mem_nonZeroDivisors hpi
end GlobalTheory.CompanionTheory.UntiltRegular
