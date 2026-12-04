-- Prove2me | solution 1 for GlobalTheory.UnifNormal.thetaNZ_of_closedPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:11.888353+00:00
-- url     : https://prove2.me/submissions/674cf13e-c61d-48db-9f0b-8e6f78544b12

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrimeStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisationStatement
import Definitions.hex_bf.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationCompleteDvrOfLaws
import Definitions.hex_5a.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCubicalBundleOfSymmetricSemiAbelian
import Definitions.hex_98.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EgaBundleFromLaws
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalNormalDomain
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine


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
open GlobalTheory.ZH GlobalTheory.UU GlobalTheory.LN ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UnifNormal
namespace GlobalTheory.UnifNormal
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [Smooth G.hom] (L : LB G.left)
    (h : ∃ θ : LB.Sec L, ∃ x ∈ nonzeroLocus θ, G.hom x = IsLocalRing.closedPoint R) : ThetaNZ G L := by
  obtain ⟨θ, x, hx, hc⟩ := h
  refine ⟨θ, fun y => ?_⟩
  have ho : IsOpen (G.hom '' (nonzeroLocus θ : Set G.left)) := G.hom.isOpenMap _ (nonzeroLocus θ).isOpen
  have hy : y ∈ G.hom '' (nonzeroLocus θ : Set G.left) :=
    (IsLocalRing.specializes_closedPoint (R := R) y).mem_open ho ⟨x, hx, hc⟩
  obtain ⟨g, hg, e⟩ := hy
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hg
  exact ⟨g, i, e, hi⟩
end GlobalTheory.UnifNormal
