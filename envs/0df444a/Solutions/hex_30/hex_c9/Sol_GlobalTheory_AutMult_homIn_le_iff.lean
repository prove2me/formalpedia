-- Prove2me | solution 1 for GlobalTheory.AutMult.homIn_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:11:09.753541+00:00
-- url     : https://prove2.me/submissions/03664c84-7dba-4508-b542-96fde15186a5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_InnerEqZeroOfNotUEquiv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.AutMult
variable {G G' H H' K K' : Type} [Group G] [Group G'] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
variable {π : G →* (H →L[ℂ] H)} {π' : G →* (H' →L[ℂ] H')} {ρ : G →* (K →L[ℂ] K)} {ρ' : G →* (K' →L[ℂ] K')}
  {U U' W : Submodule ℂ K} {T T' : H →L[ℂ] K}
variable [TopologicalSpace G]
variable [CompleteSpace K]
namespace GlobalTheory.AutMult
theorem _root_.solution (hπ : IsIrrUnitary π) (hρ : IsUnitaryRep ρ) :
    homIn π ρ U ≤ homIn π ρ U' ↔ ∀ W ≤ U, IsCopy π ρ W → W ≤ U' := by
  have := hπ.complete
  refine ⟨fun h W hW hc => ?_, fun h T hT => ?_⟩
  · obtain ⟨e, he, rfl⟩ := isCopy_iff.1 hc
    rintro _ ⟨x, rfl⟩
    exact (h (x := e.toContinuousLinearMap) ⟨fun x => hW ⟨x, rfl⟩, he⟩).1 x
  · by_cases h0 : T = 0
    · exact h0 ▸ zero_mem _
    · exact ⟨fun x => h _ (by rintro _ ⟨x, rfl⟩; exact hT.1 x) (isCopy_range hπ hρ hT h0) ⟨x, rfl⟩, hT.2⟩
end GlobalTheory.AutMult
