-- Prove2me | solution 1 for PositivityTheory.Xgf.cm_lie_model_action.imageIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:29:20.679125+00:00
-- url     : https://prove2.me/submissions/9d1d6051-a1ce-4a8f-a8f8-afed7164117f

import Definitions.hex_e9.hex_f1.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CmPackLieProperties
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_99.hex_e2.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_CmLieModelAction
import Theorems.hex_0d.hex_d8.Thm_PositivityTheory_Xgf_cm_lie_model_action_cancel_frac
import Theorems.hex_14.hex_91.Thm_PositivityTheory_Xgf_cm_lie_model_action_wB_left
import Theorems.hex_f7.hex_6b.Thm_PositivityTheory_Xgf_cm_lie_model_action_hM1
import Theorems.hex_58.hex_f4.Thm_PositivityTheory_Xgf_cm_lie_model_action_hM2
import Theorems.hex_bb.hex_3c.Thm_PositivityTheory_Xgf_cm_lie_model_action_lam_spec
import Theorems.hex_a5.hex_62.Thm_PositivityTheory_Xgf_isogeny_decomposition_product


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
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.cm_lie_model_action
open PositivityTheory.Xgf.isogeny_decomposition_product
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty} {i : Fin FU.n}
  {Z : ∀ b : Bool, Curve0 H (sgnRt H b)} {P : (FU.Di i).La →+ (Fin g → ℂ)} {hP : IsPeriod (FU.Di i) ty P}
  (X : CMPack Z c FU i hP)
namespace PositivityTheory.Xgf.cm_lie_model_action
theorem _root_.solution : ImageIff X := by
  intro b a u
  constructor
  · rintro ⟨r, hr1, hr2⟩
    have hW : r ≫ X.m'.φ = ((curveLieModel X).pt (lam X b a)).left ≫ X.m'.φ := by
      rw [hr2, hM2, lam_spec, wB_left]
    have r0eq : r = ((curveLieModel X).pt (lam X b a)).left := by
      apply X.m'.cart.1.hom_ext hW
      apply cancel_frac
      rw [Category.assoc, Category.assoc, ← X.m'.cart.1.w, ← Category.assoc, ← Category.assoc, hW]
    apply Over.OverMorphism.ext
    rw [← hr1, r0eq, hM1]
  · rintro rfl
    exact ⟨((curveLieModel X).pt (lam X b a)).left, hM1 X _, by rw [hM2, lam_spec, wB_left]⟩
end PositivityTheory.Xgf.cm_lie_model_action
