-- Prove2me | solution 1 for GlobalTheory.EvenTriv.exists_even_cubTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:33:36.361221+00:00
-- url     : https://prove2.me/submissions/ea17f933-ec42-4b95-91ec-d9ac8684e1f9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Theorems.hex_d0.hex_2b.Thm_GlobalTheory_EvenTriv_exists_even_of_surjective
import Theorems.hex_db.hex_66.Thm_GlobalTheory_EvenTriv_surjective_cube_of_generic
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTriv
open GlobalTheory.PairingLevels
namespace GlobalTheory.EvenTriv
theorem _root_.solution : Laws → Laws2 → ∀ (R : Type) [CommRing R] [IsDomain R] (G₁ : Over (Spec (CommRingCat.of R))) [GrpObj G₁] [IsCommMonObj G₁], IsSemiAbelian G₁ → IsProper (pullback.snd G₁.hom (jK R)) → ∀ (P₁ : CP G₁) (w : G₁ ⟶ G₁), IsMonHom w → LBIso P₁.L.L (cubeLB G₁ ![𝟙 G₁, w] P₁.L.L) → ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] [IsCommMonObj G] (X : Type) [AddCommGroup X] (Q : TQ G X) (P : CP G) (f : S ⟶ Spec (CommRingCat.of R)) (F : G.left ⟶ G₁.left) (h : IsPullback F G.hom G₁.hom f) (v : LB.Iso P.L.L (P₁.L.L.pull F)), IsCPMap P P₁ f F h.w v → Nonempty (BiTriv P.c Q.i) → ∃ σ : CubTriv P.c Q.i, σ.Even := by
  intro _ _ R _ _ G₁ _ _ hG hp P₁ w _ hw S G _ _ X _ Q P f F h v hv ⟨s⟩
  have := Q.i_hom
  exact exists_even_of_surjective (surjective_cube_of_generic G₁ hG hp) P₁ w hw P h hv Q.i s
end GlobalTheory.EvenTriv
