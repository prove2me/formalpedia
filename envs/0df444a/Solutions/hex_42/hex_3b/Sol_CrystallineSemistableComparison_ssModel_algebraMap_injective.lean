-- Prove2me | solution 1 for CrystallineSemistableComparison.ssModel_algebraMap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:19:11.010717+00:00
-- url     : https://prove2.me/submissions/512743ee-0cab-4a47-a7a1-879224d19452

import Mathlib
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsStrictlySemistable
import Definitions.hex_05.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntegrallyClosedOfReducedQuotientLocalizationStatement
import Definitions.hex_ff.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableModelRingIsDomainStatement
import Definitions.hex_bb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibrePropertyStatement
import Definitions.hex_53.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableGenericFibreLocalizationStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_SsModelAlgebraMapInjective
import Theorems.hex_be.hex_c3.Thm_CrystallineSemistableComparison_ssModel_isDomain
import Theorems.hex_bf.hex_60.Thm_CrystallineSemistableComparison_ssModel_algebraMap_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
  (m r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ m)
include hϖ h1 h2
namespace CrystallineSemistableComparison
theorem _root_.solution : Function.Injective (algebraMap O (GlobalTheory.Et.ssModel O ϖ m r)) := by
  haveI := ssModel_isDomain O ϖ hϖ m r h1 h2
  rw [injective_iff_map_eq_zero]
  intro c hc
  by_contra hc0
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  rw [map_mul, map_pow] at hc
  rcases mul_eq_zero.1 hc with h | h
  · exact (u.isUnit.map (algebraMap O _)).ne_zero h
  · exact ssModel_algebraMap_ne_zero O ϖ hϖ m r h1 h2 (pow_eq_zero_iff'.1 h).1
end CrystallineSemistableComparison
