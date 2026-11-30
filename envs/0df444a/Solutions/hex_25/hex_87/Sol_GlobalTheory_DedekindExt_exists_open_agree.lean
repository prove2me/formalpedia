-- Prove2me | solution 1 for GlobalTheory.DedekindExt.exists_open_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:05.733484+00:00
-- url     : https://prove2.me/submissions/2f9adf22-af96-411a-b7eb-14090f27e1c0

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Theorems.hex_73.hex_a5.Thm_GlobalTheory_DedekindExt_Agree_of_dominant
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_ExtUnique_isSchemeTheoreticallyDominant_spec_of_injective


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
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory GlobalTheory.DedekindExt
variable {X X' Y S : Scheme.{0}}
namespace GlobalTheory.DedekindExt
theorem _root_.solution [IsLocallyNoetherian X] {φ : X' ⟶ X} [Flat φ] {f : X' ⟶ Y} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsSeparated sY] [LocallyOfFiniteType sY] (hf : f ≫ sY = φ ≫ sX) (x : X)
    (g : Spec (X.presheaf.stalk x) ⟶ Y) (hg : g ≫ sY = X.fromSpecStalk x ≫ sX)
    (h : Agree φ f (X.fromSpecStalk x) g) :
    ∃ (W : Scheme.{0}) (i : W ⟶ X) (_ : IsOpenImmersion i) (g' : W ⟶ Y),
      x ∈ Set.range i ∧ g' ≫ sY = i ≫ sX ∧ Agree φ f i g' := by
  obtain ⟨U, hxU, g₁, h₁, h₂⟩ := spread_out_of_isGermInjective' sX sY g hg
  obtain ⟨V, hxV, hV, hVU, hinj⟩ := X.exists_le_and_germ_injective x U hxU
  have hr : Set.range hV.fromSpec ⊆ Set.range U.ι := by
    rw [hV.range_fromSpec, Scheme.Opens.range_ι]; exact hVU
  let l := IsOpenImmersion.lift U.ι hV.fromSpec hr
  have hl : l ≫ U.ι = hV.fromSpec := IsOpenImmersion.lift_fac _ _ _
  have hc : Spec.map (X.presheaf.germ V x hxV) ≫ hV.fromSpec = X.fromSpecStalk x :=
    hV.fromSpecStalk_eq_fromSpecStalk hxV
  have := ExtUnique.isSchemeTheoreticallyDominant_spec_of_injective _ hinj
  have hg' : (l ≫ g₁) ≫ sY = hV.fromSpec ≫ sX := by rw [Category.assoc, h₂, ← Category.assoc, hl]
  refine ⟨_, hV.fromSpec, inferInstance, l ≫ g₁, by rw [hV.range_fromSpec]; exact hxV, hg',
    Agree.of_dominant sX sY hf hg' (Spec.map (X.presheaf.germ V x hxV)) ?_⟩
  have e : Spec.map (X.presheaf.germ V x hxV) ≫ l = U.fromSpecStalkOfMem x hxU := by
    rw [← cancel_mono U.ι, Category.assoc, hl, hc, Scheme.Opens.fromSpecStalkOfMem_ι]
  rw [hc, ← Category.assoc, e, ← h₁]
  exact h
end GlobalTheory.DedekindExt
