-- Prove2me | solution 1 for ModelDimension.Near.gc_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:51.161684+00:00
-- url     : https://prove2.me/submissions/98986101-7856-4193-8190-f0f0b0eca790

import Mathlib
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsEigenvectorIffLieBasisCoordinates
import Definitions.hex_ec.hex_46.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CombComb
import Theorems.hex_c2.hex_cc.Thm_GlobalTheory_LieCombBaseChange_epsScale_over
import Theorems.hex_2b.hex_9b.Thm_GlobalTheory_LieCombBaseChange_prod_left_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {G : Over X} [GrpObj G] {G' : Over X'} [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
namespace ModelDimension.Near
theorem _root_.solution (h : IsGrpPullback G' G f φ) {x : Sp R ⟶ X'} {m : ℕ} {v : Fin m → (Sp (DualNumber R) ⟶ G'.left)}
    {cf : Fin m → R} {w : Sp (DualNumber R) ⟶ G'.left}
    (hv : ∀ i, v i ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ x)
    (h1 : w ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ x)
    (hw : GC G (x ≫ f) (fun i => v i ≫ φ) cf (w ≫ φ)) : GC G' x v cf w := by
  obtain ⟨u, hu, hw⟩ := hw
  let u' : Fin m → (Over.mk (spMap (algebraMap R (DualNumber R)) ≫ x) ⟶ G') := fun i =>
    Over.homMk (spMap (epsScaleR (cf i)) ≫ v i) (by
      show (spMap (epsScaleR (cf i)) ≫ v i) ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ x
      rw [Category.assoc, hv, ← Category.assoc]
      exact congrArg (· ≫ x) (GlobalTheory.LieCombBaseChange.epsScale_over (cf i)))
  refine ⟨u', fun i => rfl, h.1.hom_ext ?_ ?_⟩
  · have e := GlobalTheory.LieCombBaseChange.prod_left_comp h (𝟙 (Sp (DualNumber R)))
      ((Category.id_comp _).trans (Category.assoc _ _ _).symm) u u' (fun i =>
        (Category.assoc _ _ _).trans ((hu i).symm.trans (Category.id_comp _).symm))
    exact e.trans ((Category.id_comp _).trans hw)
  · rw [h1]
    exact Over.w _
end ModelDimension.Near
