-- Prove2me | solution 1 for GlobalTheory.GaloisTwist.map_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:16:05.498478+00:00
-- url     : https://prove2.me/submissions/053c3f67-1a8a-49d0-bb92-41886edcba8d

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7c.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_KcDiffSmulMem
import Definitions.hex_1a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSelfDualPairGaloisConjugateHomLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.GaloisTwist
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.GaloisTwist
theorem _root_.solution (σ : E ≃ₐ[ℚ] E) {x : E} (hx : x ∈ (algebraMap (𝓞 E) E).range) :
    σ x ∈ (algebraMap (𝓞 E) E).range := by
  obtain ⟨r, rfl⟩ := hx
  exact ⟨σ • r, rfl⟩
end GlobalTheory.GaloisTwist
