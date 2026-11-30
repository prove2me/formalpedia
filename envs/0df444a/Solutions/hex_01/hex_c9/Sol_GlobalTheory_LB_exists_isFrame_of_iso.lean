-- Prove2me | solution 1 for GlobalTheory.LB.exists_isFrame_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:54:28.990658+00:00
-- url     : https://prove2.me/submissions/9182f9e9-ac05-491c-a9e9-fb63585c3b9c

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_95.hex_b0.Thm_GlobalTheory_QCoh_res_res
import Theorems.hex_d3.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_res
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {F G : X.Modules} {U U' V W : X.Opens}
namespace GlobalTheory.LB
theorem _root_.solution (φ : unitMod U.toScheme ≅ F.restrict U.ι) :
    ∃ e : Γ(F, U), IsFrame e := by
  let e₀ : Γ(F, U.ι ''ᵁ ⊤) := φ.hom.app ⊤ (1 : Γ(U.toScheme, ⊤))
  have hU : U ≤ U.ι ''ᵁ ⊤ := by simp
  let e : Γ(F, U) := F.presheaf.map (homOfLE hU).op e₀
  have hφ : φ.hom = Descent.sectionHom e := by
    apply (SheafOfModules.unitHomEquiv (F.restrict U.ι)).injective
    rw [Descent.sectionHom, Equiv.apply_symm_apply]
    ext ⟨W⟩
    have h₁ := app_map φ.hom (le_top : W ≤ ⊤) (1 : Γ(U.toScheme, ⊤))
    have h₂ : (unitMod U.toScheme).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
        (1 : Γ(U.toScheme, ⊤)) = (1 : Γ(U.toScheme, W)) := map_one (resG U.toScheme le_top)
    rw [h₂] at h₁
    refine (SheafOfModules.unitHomEquiv_apply_coe (F.restrict U.ι) φ.hom (op W)).trans
      (h₁.trans ?_)
    exact (QCoh.res_res F hU (U.ι_image_le W) e₀).symm
  have : IsIso (Descent.sectionHom e) := hφ ▸ φ.isIso_hom
  exact ⟨e, fun V h => Descent.bijective_smul_of_stalk (Descent.isIso_sectionHom_iff.1 this) h⟩
end GlobalTheory.LB
