-- Prove2me | solution 1 for GlobalTheory.LevelPullIso.comp_pow_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:17:36.301487+00:00
-- url     : https://prove2.me/submissions/0cc5ad88-2d4e-4b74-8617-51dfddd3d9b5

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_2a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIso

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LevelPullIso
open ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.LevelPullIso
theorem _root_.solution {S : Scheme.{0}} {A B T : Over S} [GrpObj A] [GrpObj B] (φ : A ≅ B) [IsMonHom φ.hom]
    (x : T ⟶ A) (M : ℕ) : (x ≫ φ.hom) ^ M = 1 ↔ x ^ M = 1 := by
  let F : (T ⟶ A) →* (T ⟶ B) := IsMonHom.monoidHom φ.hom T
  have hF : Function.Injective F := fun a b h => (cancel_mono φ.hom).1 h
  have e : F (x ^ M) = (x ≫ φ.hom) ^ M := map_pow F x M
  rw [← e]
  exact map_eq_one_iff F hF
end GlobalTheory.LevelPullIso
