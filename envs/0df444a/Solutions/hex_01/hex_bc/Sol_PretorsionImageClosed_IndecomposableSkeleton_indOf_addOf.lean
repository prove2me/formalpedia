-- Prove2me | solution 1 for PretorsionImageClosed.IndecomposableSkeleton.indOf_addOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T06:14:29.363135+00:00
-- url     : https://prove2.me/submissions/a9eb3249-a9ab-41c0-acb6-4406280e4d2b

module
public import Definitions.hex_8b.hex_4f.Def_PretorsionImageClosed_IndecomposableClosures_SplitInjective
public import Definitions.hex_f6.hex_94.Def_PretorsionImageClosed_Subcategories_Biproducts
public import Definitions.hex_7a.hex_fd.Def_PretorsionImageClosed_Statement
public import Definitions.hex_66.hex_a2.Def_PretorsionImageClosed_IndecomposableClosures_Subcategories
public import Theorems.hex_60.hex_0b.Thm_PretorsionImageClosed_IndecomposableSkeleton_inAdd_obj

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open PretorsionImageClosed PretorsionImageClosed.IndecomposableSkeleton
universe u v w
variable {R : Type u} [Ring R] [IsNoetherianRing R] {ι : Type v}
  (σ : IndecomposableSkeleton.{u, v, w} R ι)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
namespace PretorsionImageClosed.IndecomposableSkeleton
theorem _root_.solution (S : Set ι) : σ.indOf (σ.addOf S) = S := by
  ext i
  exact ⟨fun h => index_mem_of_retract_inAdd σ (Retract.refl _) h, fun h => inAdd_obj σ h⟩
end PretorsionImageClosed.IndecomposableSkeleton
