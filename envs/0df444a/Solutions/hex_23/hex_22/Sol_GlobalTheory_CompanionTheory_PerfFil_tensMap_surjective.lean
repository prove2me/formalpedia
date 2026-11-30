-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.tensMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:43:26.43513+00:00
-- url     : https://prove2.me/submissions/1b6616c4-c804-4075-89a5-d19f00c3031b

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
import Definitions.hex_de.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimePowAnnihilatorReductionStatement
import Definitions.hex_34.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrimeStatement
import Definitions.hex_f4.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftSurjectiveKernelLevel
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_PerfFil_surjective_of_span
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_PerfFil_tensMap_tmul
import Theorems.hex_2a.hex_28.Thm_GlobalTheory_CompanionTheory_PerfFil_dxi_eq_cris
import Theorems.hex_f2.hex_5d.Thm_GlobalTheory_CompanionTheory_PerfFil_mem_spanFrom_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution (n : ℕ) : Function.Surjective (tensMap A n) := by
  refine surjective_of_span (Wr := A.W) (A.mkAcr n) Ideal.Quotient.mk_surjective (tensMap A n) (A.toAcr n)
    (fun c x => ?_) (fun c => ⟨(1 : Acris l) ⊗ₜ c, ?_⟩) {z | ∃ k, 0 ≤ k ∧ z = A.dxi0 k} ?_ (mem_spanFrom_zero A)
  · rw [Algebra.smul_def, map_mul]
    rfl
  · rw [tensMap_tmul, map_one, one_mul]
  · rintro _ ⟨k, -, rfl⟩
    refine ⟨(AdicCompletion.of _ _ ⟨ACris.dpow k (xi0 l), ACris.dpow_mem xi0_mem k⟩ : Acris l) ⊗ₜ 1, ?_⟩
    rw [tensMap_tmul, map_one, mul_one, ← dxi_eq_cris]
    rfl
end GlobalTheory.CompanionTheory.PerfFil
