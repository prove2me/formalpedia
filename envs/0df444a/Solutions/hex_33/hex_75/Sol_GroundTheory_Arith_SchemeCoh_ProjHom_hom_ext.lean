-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjHom.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:46.847937+00:00
-- url     : https://prove2.me/submissions/3534b0d2-eb88-4983-b4c9-92ac81f2cc70

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
variable (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)
namespace GroundTheory.Arith.SchemeCoh.ProjHom
theorem _root_.solution {ι : Type*} (r : ι → A) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (hr : ∀ i, r i ∈ 𝒜 (d i)) (hcov : ⨆ i, Proj.basicOpen 𝒜 (r i) = ⊤) {g g' : X ⟶ Proj 𝒜}
    (V : ι → X.Opens) (hV : ∀ i, g ⁻¹ᵁ Proj.basicOpen 𝒜 (r i) = V i)
    (hV' : ∀ i, g' ⁻¹ᵁ Proj.basicOpen 𝒜 (r i) = V i)
    (hc : ∀ i, corr 𝒜 g (r i) (V i) (hV i).ge = corr 𝒜 g' (r i) (V i) (hV' i).ge) : g = g' := by
  have hVcov : ⨆ i, V i = ⊤ := by
    simp_rw [← hV]
    rw [← Scheme.Hom.preimage_iSup, hcov]
    rfl
  refine (X.openCoverOfIsOpenCover V hVcov).hom_ext _ _ fun i => ?_
  have h1 : g.resLE _ (V i) (hV i).ge ≫ Proj.basicOpenToSpec 𝒜 (r i) =
      g'.resLE _ (V i) (hV' i).ge ≫ Proj.basicOpenToSpec 𝒜 (r i) := ext_to_Spec (hc i)
  have : IsIso (Proj.basicOpenToSpec 𝒜 (r i)) := by
    rw [← Proj.basicOpenIsoSpec_hom 𝒜 (r i) (hr i) (hd i)]
    infer_instance
  have h2 := (cancel_mono _).1 h1
  change (V i).ι ≫ g = (V i).ι ≫ g'
  rw [← Scheme.Hom.resLE_comp_ι g (hV i).ge, ← Scheme.Hom.resLE_comp_ι g' (hV' i).ge, h2]
end GroundTheory.Arith.SchemeCoh.ProjHom
