-- Prove2me | solution 2 for DiscreteTiling.TileSet.weaklyPeriodic_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:13:39.159829+00:00
-- url     : https://prove2.me/submissions/8ad339bb-2780-49d4-9aac-69f48775f3dd

module
public import Definitions.hex_71.hex_c7.Def_AM_Mathlib_Combinatorics_Tiling_Function_Tiling
public import Definitions.hex_45.hex_57.Def_AM_Mathlib_Combinatorics_Tiling_Isohedral
public import Mathlib.Algebra.Order.Group.Basic
public import Mathlib.LinearAlgebra.FreeModule.Int
public import Mathlib.GroupTheory.OrderOfElement
public import Definitions.hex_76.hex_eb.Def_AM_Mathlib_Combinatorics_Tiling_Periodic
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Nat Pointwise
variable {G X ιₚ ιₜ : Type*} [Group G] [MulAction G X] {ps : Protoset G X ιₚ}
open DiscreteTiling.TileSet
theorem solution {n : ℕ} {t : TileSet ps ιₜ} :
    t.WeaklyPeriodic n ↔ ∃ f : (Fin n → Multiplicative ℤ) →* t.symmetryGroup, Injective f := by 
  first | exact Iff.rfl | rfl | simp
