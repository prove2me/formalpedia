-- Prove2me | solution 1 for GlobalTheory.isIso_of_isFinite_of_common_dense_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:24:12.052413+00:00
-- url     : https://prove2.me/submissions/005aebc5-8cd8-4841-b061-96256390cee8

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_22.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescends
import Theorems.hex_58.hex_42.Thm_GlobalTheory_existsUnique_lift_of_isOpenImmersion_of_isDominant
import Theorems.hex_46.hex_fe.Thm_GlobalTheory_lift_unique_of_isDominant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {U Y T : Scheme.{0}} [IsLocallyNoetherian T]
    [IsReduced Y] [GlobalTheory.IsNormalScheme T] (j : U ⟶ Y) [IsDominant j] (e : Y ⟶ T) [IsFinite e]
    [IsOpenImmersion (j ≫ e)] [IsDominant (j ≫ e)] : IsIso e := by
  obtain ⟨c, ⟨hc₁, hc₂⟩, -⟩ := GlobalTheory.existsUnique_lift_of_isOpenImmersion_of_isDominant (j ≫ e) e j (𝟙 T)
    (by rw [Category.comp_id])
  have hce : e ≫ c = 𝟙 Y := GlobalTheory.lift_unique_of_isDominant j e (c := e ≫ c) (c' := 𝟙 Y)
    (by rw [← Category.assoc, hc₁, Category.comp_id]) (by rw [Category.assoc, hc₂, Category.comp_id, Category.id_comp])
  exact ⟨⟨c, hce, hc₂⟩⟩
end GlobalTheory
