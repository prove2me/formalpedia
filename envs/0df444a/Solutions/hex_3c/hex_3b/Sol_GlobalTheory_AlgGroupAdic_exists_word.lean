-- Prove2me | solution 1 for GlobalTheory.AlgGroupAdic.exists_word
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:22:17.165157+00:00
-- url     : https://prove2.me/submissions/b00c06e3-c182-44a1-8884-970ca52a56b9

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Definitions.hex_da.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupAlgebraisation
import Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_AlgGroup_exists_point
import Theorems.hex_61.hex_d0.Thm_GlobalTheory_AlgGroup_word_compat
import Theorems.hex_de.hex_f6.Thm_GlobalTheory_AlgGroup_word_points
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AlgGroupAdic
open GlobalTheory.AlgGroup (exists_point word_compat word_points)
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))} {B : Over (Spec (CommRingCat.of R))}
  {b : ∀ e, (Y e).left ⟶ B.left}
namespace GlobalTheory.AlgGroupAdic
theorem _root_.solution [IsNoetherianRing R] (hM : GlobalTheory.Published.FormalAlgebraisation.Morphisms) (hc₀ : IsAdicComplete I R) [∀ e, GrpObj (Y e)]
    {β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left}
    (hβ : ∀ e, IsGrpPullback (Y e) (Y (e + 1)) (thickTrans R I e) (β e)) (hB : IsProper B.hom)
    (hb : ∀ e, IsPullback (b e) (Y e).hom B.hom (thick R I e)) (hβb : ∀ e, β e ≫ b (e + 1) = b e)
    {κ : Type} (w : FreeGroup κ) (Z : Over (Spec (CommRingCat.of R))) (hZ : IsProper Z.hom)
    (p : κ → (Z ⟶ B)) :
    ∃ g : Z ⟶ B, ∀ e (T : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
      (k : Over.mk (T.hom ≫ thick R I e) ⟶ Z) (x : κ → (T ⟶ Y e)),
      (∀ i, (k ≫ p i).left = (x i).left ≫ b e) → (k ≫ g).left = (FreeGroup.lift x w).left ≫ b e := by
  have ex : ∀ e i, ∃ x : thickObj R I e Z ⟶ Y e,
      pullback.fst Z.hom (thick R I e) ≫ (p i).left = x.left ≫ b e := fun e i =>
    ⟨Over.homMk ((hb e).lift (pullback.fst Z.hom (thick R I e) ≫ (p i).left) (pullback.snd _ _)
      (by rw [Category.assoc, Over.w, pullback.condition])) ((hb e).lift_snd _ _ _),
      ((hb e).lift_fst _ _ _).symm⟩
  choose X hX using ex
  obtain ⟨g, hg⟩ := exists_hom hM hc₀ hB hb hβb Z hZ (fun e => FreeGroup.lift (X e) w) fun e =>
    word_compat (hβ e) (hb (e + 1)) (hβb e) ((pullback.lift_fst _ _ _).trans (Category.comp_id _))
      (pullback.lift_snd _ _ _) p (X e) (X (e + 1)) (hX e) (hX (e + 1)) w
  exact ⟨g, fun e T k x hx =>
    word_points (hb e) (IsPullback.of_hasPullback _ _) p (X e) (hX e) w g (hg e) T k x hx⟩
end GlobalTheory.AlgGroupAdic
