-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FixW.coi_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:52:29.29326+00:00
-- url     : https://prove2.me/submissions/62adfb78-4b5b-4cba-91cb-8e1c46e0a499

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Definitions.hex_88.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemFixedIffIdempotentSum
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
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FixW
variable {R I J : Type} [CommRing R] [Fintype I] [Fintype J]
namespace GlobalTheory.CompanionTheory.FixW
theorem _root_.solution {f : I → R} {g : J → R} (hf : CompleteOrthogonalIdempotents f)
    (hg : CompleteOrthogonalIdempotents g) :
    CompleteOrthogonalIdempotents fun p : I × J => f p.1 * g p.2 := by
  refine ⟨⟨fun p => (hf.idem p.1).mul (hg.idem p.2), ?_⟩, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun hj => h (by rw [hj])
      change f i * g j * (f i * g j') = 0
      rw [mul_mul_mul_comm, hg.ortho hj, mul_zero]
    · change f i * g j * (f i' * g j') = 0
      rw [mul_mul_mul_comm, hf.ortho hi, zero_mul]
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hg.complete, mul_one]
    exact hf.complete
end GlobalTheory.CompanionTheory.FixW
