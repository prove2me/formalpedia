-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isCoherent_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:34:41.742342+00:00
-- url     : https://prove2.me/submissions/6f5ba9f1-ea94-440a-ab1f-b61cdb590f6b

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_7e.hex_2b.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pullback_of_isAffine
import Theorems.hex_2b.hex_ac.Thm_GroundTheory_Arith_SchemeCoh_finite_pullback_of_isAffine
import Theorems.hex_7f.hex_ec.Thm_GroundTheory_Arith_SchemeCoh_finite_restrict_top
import Theorems.hex_32.hex_63.Thm_GroundTheory_Arith_SchemeCoh_finite_of_finite_restrict_top
import Theorems.hex_af.hex_4d.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_of_restrict_affine
import Theorems.hex_41.hex_1a.Thm_GroundTheory_Arith_SchemeCoh_finite_of_iso_app
import Theorems.hex_ce.hex_7d.Thm_GroundTheory_Arith_Etale_openInclLE_left
import Theorems.hex_e1.hex_5d.Thm_GroundTheory_Arith_Etale_openIncl_left
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_8d.hex_f6.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_of_affineCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Etale.openInclLE_left
attribute [local simp] GroundTheory.Arith.Etale.openIncl_left
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (ψ : Y ⟶ X) {F : X.Modules} (hF : IsCoherent F) :
    IsCoherent ((Scheme.Modules.pullback ψ).obj F) := by
  have := hF.1
  let ι := {p : X.affineOpens × Y.affineOpens // p.2.1 ≤ ψ ⁻¹ᵁ p.1.1}
  let Vo : ι → Y.Opens := fun i => i.1.2.1
  have hcov : iSup Vo = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ψ.base y)) isOpen_univ
    obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hyV, hVU⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ ψ ⁻¹ᵁ U₀ from hyU)
        (ψ ⁻¹ᵁ U₀).isOpen
    exact Opens.mem_iSup.2 ⟨⟨(⟨U₀, hU₀⟩, ⟨V₀, hV₀⟩), hVU⟩, hyV⟩
  let F' := (Scheme.Modules.pullback ψ).obj F
  have hloc : ∀ i : ι, (F'.restrict (Vo i).ι).IsQuasicoherent ∧
      Module.Finite Γ(Vo i, ⊤) Γ(F'.restrict (Vo i).ι, ⊤) := by
    intro i
    have hU := i.1.1.2
    have hV := i.1.2.2
    have : IsAffine i.1.1.1 := hU
    have : IsAffine i.1.2.1 := hV
    have hfin : Module.Finite Γ(X, i.1.1.1.ι ''ᵁ ⊤) Γ(F, i.1.1.1.ι ''ᵁ ⊤) :=
      hF.2 _ ((isAffineOpen_top _).image_of_isOpenImmersion _)
    have : Module.Finite Γ(i.1.1.1, ⊤) Γ(F.restrict i.1.1.1.ι, ⊤) := finite_restrict_top F _
    let e := restrictPullbackIso ψ F i.1.1.1 i.1.2.1 i.2
    have := isQuasicoherent_pullback_of_isAffine (ψ.resLE _ _ i.2) (F.restrict i.1.1.1.ι)
    have := finite_pullback_of_isAffine (ψ.resLE _ _ i.2) (F.restrict i.1.1.1.ι)
    exact ⟨(SheafOfModules.isQuasicoherent (Vo i).toScheme.ringCatSheaf).prop_of_iso e.symm
      inferInstance, finite_of_iso_app e.symm ⊤⟩
  have : F'.IsQuasicoherent :=
    isQuasicoherent_of_restrict_affine F' Vo (fun i => i.1.2.2) hcov fun i => (hloc i).1
  refine isCoherent_of_affineCover F' (fun i => (Vo i).ι ''ᵁ ⊤)
    (fun i => (isAffineOpen_top _).image_of_isOpenImmersion _) ?_ fun i => ?_
  · simp only [Scheme.Opens.ι_image_top]
    exact hcov
  · have : IsAffine (Vo i) := i.1.2.2
    have := (hloc i).2
    exact finite_of_finite_restrict_top F' (Vo i)
end GroundTheory.Arith.SchemeCoh
