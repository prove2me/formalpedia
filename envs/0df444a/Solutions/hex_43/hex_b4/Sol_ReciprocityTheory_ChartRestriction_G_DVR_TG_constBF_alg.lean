-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.constBF_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:54:41.168113+00:00
-- url     : https://prove2.me/submissions/7843222c-9b96-4953-8fc5-5c74d4c300bd

import Definitions.hex_1f.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenRank
import Definitions.hex_e3.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenVal
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK
import Definitions.hex_6b.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenTerms
import Theorems.hex_0e.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_of_K
import Theorems.hex_7e.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_hBF
import Theorems.hex_b8.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_toW_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.overlappingInstances false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution (a : R) (W : (DegPre.BF D.toPre (FractionRing R)).left.Opens) :
    DegPre.constBF D.toPre (FractionRing R) (algebraMap R (FractionRing R) a) W =
      toW (DegPre.BF D.toPre (FractionRing R)).hom W a := by
  rw [toW_congr hBF, toW_of_K]
  rw [← Scheme.Hom.appLE_comp_appLE (f := pullback.fst _ _) (g := jFK (R := R) (FractionRing R)) ⊤ ⊤ W le_top le_top]
  rw [CommRingCat.comp_apply]
  have := congrArg (fun φ => φ.hom (algebraMap R (FractionRing R) a))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap (FractionRing R) (FractionRing R))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom, Algebra.algebraMap_self,
    RingHom.id_apply] at this
  erw [Scheme.Hom.appLE_eq_app, ← this]
  rfl
end ReciprocityTheory.ChartRestriction.G.DVR.TG
