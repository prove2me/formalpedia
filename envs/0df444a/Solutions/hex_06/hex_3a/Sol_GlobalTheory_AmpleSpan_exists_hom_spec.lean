-- Prove2me | solution 1 for GlobalTheory.AmpleSpan.exists_hom_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:36:10.250125+00:00
-- url     : https://prove2.me/submissions/1c5bae4b-e8d4-4d72-9ca1-00a38eddc848

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleSpan
open ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.DVR
variable {X X' Y Y' Z : Scheme.{0}}
namespace GlobalTheory.AmpleSpan
theorem _root_.solution (f : X ⟶ Y) [IsAffine Y] (D : X.Opens) (P : CommRingCat.{0})
    (C : Γ(Y, ⊤) ⟶ P) (ψ : P ⟶ Γ(X, D)) (h : C ≫ ψ = f.appLE ⊤ D le_top) :
    ∃ q : D.toScheme ⟶ Spec P, D.ι ≫ f = q ≫ Spec.map C ≫ Y.isoSpec.inv ∧
      ∀ z a, gs q z ⊤ ((Scheme.ΓSpecIso P).inv.hom a) = gs D.ι z D (ψ.hom a) := by
  refine ⟨D.toSpecΓ ≫ Spec.map ψ, ?_, fun z a => ?_⟩
  · rw [Category.assoc, ← Spec.map_comp_assoc, h, ← Category.assoc, Iso.eq_comp_inv]
    rw [Category.assoc]
    change D.ι ≫ f ≫ Y.toSpecΓ = D.toSpecΓ ≫ Spec.map (f.appTop ≫ X.presheaf.map (homOfLE le_top).op)
    rw [Spec.map_comp, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc, Scheme.toSpecΓ_naturality]
  · have e : (D.toSpecΓ ≫ Spec.map ψ).appTop.hom ((Scheme.ΓSpecIso P).inv.hom a) =
        D.topIso.inv.hom (ψ.hom a) := by
      change ((Scheme.ΓSpecIso P).inv ≫ (D.toSpecΓ ≫ Spec.map ψ).appTop).hom a = (ψ ≫ D.topIso.inv).hom a
      rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop,
        Iso.inv_hom_id_assoc]
    have hz : D.ι z ∈ D := z.2
    have e' : D.topIso.inv = D.ι.appLE D ⊤ (fun x _ => x.2) := by
      exact (Scheme.Opens.ι_appLE D D ⊤ _).symm
    have e₁ := gs_appLE D.ι D ⊤ (fun x _ => x.2) (𝟙 _) z trivial (ψ.hom a)
    have e₂ := gs_pull (𝟙 _) (D.toSpecΓ ≫ Spec.map ψ) z ⊤ trivial ((Scheme.ΓSpecIso P).inv.hom a)
    rw [Category.id_comp] at e₁ e₂
    rw [← e₁, ← e₂, ← e', ← e]
    rfl
end GlobalTheory.AmpleSpan
