-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WedgeOf.Shuffle.exists_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:42:12.949728+00:00
-- url     : https://prove2.me/submissions/d77e2b82-f615-44e5-bab3-d09987ed662d

import Mathlib
import Definitions.hex_12.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IotaQInjective
import Definitions.hex_bd.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossProductKernelQuotientVanishing
import Theorems.hex_66.hex_dd.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_shuffle_coboundary_one
import Theorems.hex_92.hex_8b.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_exists_one_one_cochain_tensor_equiv
import Theorems.hex_98.hex_80.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_exists_one_zero_cochain_tensor_equiv
import Theorems.hex_55.hex_6e.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_exists_zero_one_cochain_tensor_equiv
import Theorems.hex_e2.hex_b3.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_phi_right
import Theorems.hex_f0.hex_24.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_phi_left
import Theorems.hex_98.hex_e0.Thm_GlobalTheory_CompanionTheory_WedgeOf_Shuffle_shuffle_crossZ
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.WedgeOf
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WedgeOf GlobalTheory.CompanionTheory.WedgeOf.Shuffle
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {F}
variable (F)
namespace GlobalTheory.CompanionTheory.WedgeOf.Shuffle
theorem _root_.solution [Finite C] [Quiver.IsThin C] (s : Z1 F ⊗[R] Z1 F) (w : C1 (box F))
    (hw : d1 (box F) w = (crossZ F s).1) :
    ∃ (u : C1 F ⊗[R] C0 F) (v : C0 F ⊗[R] C1 F), TensorProduct.map (Z1 F).subtype (Z1 F).subtype s =
      TensorProduct.map (d0 F) LinearMap.id v - TensorProduct.map LinearMap.id (d0 F) u := by
  obtain ⟨Φ, hΦ⟩ := exists_one_one_cochain_tensor_equiv F
  obtain ⟨Φ₁, hΦ₁⟩ := exists_one_zero_cochain_tensor_equiv F
  obtain ⟨Φ₂, hΦ₂⟩ := exists_zero_one_cochain_tensor_equiv F
  refine ⟨Φ₁.symm fun x ↦ w (x.1.1, x.2) (x.1.2.1, x.2) (x.1.2.2, 𝟙 _),
    Φ₂.symm fun x ↦ w (x.1, x.2.1) (x.1, x.2.2.1) (𝟙 _, x.2.2.2), Φ.injective ?_⟩
  rw [← shuffle_crossZ F Φ hΦ, ← hw]
  funext ⟨⟨a, a', φ⟩, ⟨b, b', ψ⟩⟩
  rw [shuffle_coboundary_one, map_sub, Pi.sub_apply, phi_right Φ hΦ Φ₁ hΦ₁, phi_left Φ hΦ Φ₂ hΦ₂]
  simp only [LinearEquiv.apply_symm_apply]
  abel
end GlobalTheory.CompanionTheory.WedgeOf.Shuffle
