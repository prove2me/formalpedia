-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.plog_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:28:52.299744+00:00
-- url     : https://prove2.me/submissions/78c2f66d-bfc4-4427-a2b6-6d619136058d

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Theorems.hex_b8.hex_24.Thm_GlobalTheory_CompanionTheory_ConeZcls_plogK_zero
import Theorems.hex_6c.hex_ec.Thm_GlobalTheory_CompanionTheory_ConeZcls_plog_mul
import Theorems.hex_c6.hex_58.Thm_GlobalTheory_CompanionTheory_ConeZcls_inv_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution (T : Thick (smFun X q)) (s : ℕ) (hs : T.pdPow s = ⊥) (a : T.Bˣ) (ha : (a : T.B) - 1 ∈ T.J) :
    plogK T.δ s (((a⁻¹ : T.Bˣ) : T.B) - 1) = -plogK T.δ s ((a : T.B) - 1) := by
  have h := plog_mul T s hs a a⁻¹ ha (inv_sub T a ha)
  rw [mul_inv_cancel, Units.val_one, sub_self, plogK_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm
end GlobalTheory.CompanionTheory.ConeZcls
