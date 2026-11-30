-- Prove2me | solution 1 for GlobalTheory.SS.Ord.mem_range_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T20:53:39.841977+00:00
-- url     : https://prove2.me/submissions/9448df55-5db3-422e-8184-1dde86b56c62

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_eb.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueModelHasJacobianOrder
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_SS_Ord_isPullback_j
import Theorems.hex_80.hex_a5.Thm_GlobalTheory_SS_Ord_isOpenImmersion_j
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_DvrModel_notMem_basicOpen_iff
import Theorems.hex_60.hex_e5.Thm_GlobalTheory_DvrModel_opensRange_generic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.Ord
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type} [Field K] [Algebra R K]
  [IsFractionRing R K] {A : Over (Sp K)} {π : R}
namespace GlobalTheory.SS.Ord
theorem _root_.solution (M : Model R A) (x : M.Y.left) : x ∈ Set.range M.j ↔ x ∉ M.sp := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have := isOpenImmersion_j M
  refine (SetLike.ext_iff.1 (DvrModel.opensRange_generic hπ (isPullback_j M)) x).trans ?_
  exact not_iff_not.1 (by rw [not_not]; exact DvrModel.notMem_basicOpen_iff M.Y.hom hπ x)
end GlobalTheory.SS.Ord
