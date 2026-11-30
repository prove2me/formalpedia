-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjTwist.basicOpen_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:26:13.241786+00:00
-- url     : https://prove2.me/submissions/54a7feca-832c-4bc6-8abc-7cbe3e9d0a1a

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_06.hex_ec.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjTwistLeray
import Definitions.hex_7f.hex_ce.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafCore
import Theorems.hex_81.hex_d2.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ratio_apply_val
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {𝒜}
namespace GroundTheory.Arith.SchemeCoh.ProjTwist
theorem _root_.solution {u v : A} (hu : u ∈ 𝒜 1) (hv : v ∈ 𝒜 1) :
    (Proj 𝒜).basicOpen (ratio 𝒜 hu hv) = Proj.basicOpen 𝒜 u ⊓ Proj.basicOpen 𝒜 v := by
  ext x
  change x ∈ (Proj 𝒜).basicOpen (ratio 𝒜 hu hv) ↔ x ∈ Proj.basicOpen 𝒜 u ∧ x ∈ Proj.basicOpen 𝒜 v
  rw [Scheme.mem_basicOpen'']
  constructor
  · rintro ⟨hx, hunit⟩
    refine ⟨hx, ?_⟩
    have h1 := hunit.map (Proj.stalkIso' 𝒜 x)
    change IsUnit (Proj.stalkIso' 𝒜 x ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).presheaf.germ _ x hx
      (ratio 𝒜 hu hv))) at h1
    erw [Proj.stalkIso'_germ] at h1
    rw [← HomogeneousLocalization.isUnit_iff_isUnit_val] at h1
    erw [ratio_apply_val] at h1
    rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff] at h1
    exact h1
  · rintro ⟨hx, hv'⟩
    refine ⟨hx, ?_⟩
    have h1 : IsUnit (Proj.stalkIso' 𝒜 x ((ProjectiveSpectrum.Proj.structureSheaf 𝒜).presheaf.germ _ x hx
        (ratio 𝒜 hu hv))) := by
      erw [Proj.stalkIso'_germ]
      rw [← HomogeneousLocalization.isUnit_iff_isUnit_val]
      erw [ratio_apply_val]
      rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
      exact hv'
    have h2 := h1.map (Proj.stalkIso' 𝒜 x).symm
    rw [RingEquiv.symm_apply_apply] at h2
    exact h2
end GroundTheory.Arith.SchemeCoh.ProjTwist
