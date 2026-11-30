-- Prove2me | solution 1 for ob_ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:19:27.613149+00:00
-- url     : https://prove2.me/submissions/0a9f7835-30e5-49ca-bd0f-bf2e29c3da28

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
omit [FiniteDimensional ℂ F]
theorem _root_.solution {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ F)
    {x y : F} (h : ∀ j, ⟪b j, x⟫_ℂ = ⟪b j, y⟫_ℂ) : x = y :=
  b.repr.injective (by ext j; simp [b.repr_apply_apply, h])
