-- Prove2me | solution 1 for FractionalColouring.mycielskiColouring_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T21:49:50.820807+00:00
-- url     : https://prove2.me/submissions/05bd25b3-b497-4d55-88f7-c0f170d3e858

module
public import Definitions.hex_c0.hex_40.Def_FractionalLib_Basic
public import Definitions.hex_54.hex_ec.Def_Mycielski_Basic
public import Definitions.hex_8d.hex_41.Def_FractionalLib_LarsenProppUllman
public import Theorems.hex_14.hex_44.Thm_FractionalColouring_original_mem_lift
public import Theorems.hex_96.hex_7e.Thm_FractionalColouring_shadow_mem_lift
public import Theorems.hex_d0.hex_5b.Thm_FractionalColouring_none_not_mem_lift
public import Theorems.hex_84.hex_a8.Thm_FractionalColouring_original_mem_liftApex
public import Theorems.hex_38.hex_20.Thm_FractionalColouring_shadow_not_mem_liftApex
public import Theorems.hex_a9.hex_e8.Thm_FractionalColouring_none_mem_liftApex
public import Theorems.hex_f3.hex_4d.Thm_FractionalColouring_original_not_mem_shadows
public import Theorems.hex_2b.hex_80.Thm_FractionalColouring_shadow_mem_shadows
public import Theorems.hex_97.hex_0d.Thm_FractionalColouring_none_not_mem_shadows
public import Theorems.hex_40.hex_3b.Thm_FiniteLP_toE_apply
public import Theorems.hex_55.hex_7b.Thm_Mycielski_apex_adj_shadow
public import Theorems.hex_bc.hex_d0.Thm_Mycielski_not_shadow_adj_shadow
public import Theorems.hex_54.hex_eb.Thm_Mycielski_original_adj_original
public import Theorems.hex_55.hex_88.Thm_Mycielski_original_adj_shadow
public import Theorems.hex_88.hex_40.Thm_Mycielski_shadow_adj_apex
public import Theorems.hex_42.hex_b1.Thm_Mycielski_shadow_adj_original
attribute [local simp] FiniteLP.toE_apply
attribute [local simp] Mycielski.apex_adj_shadow
attribute [local simp] Mycielski.not_shadow_adj_shadow
attribute [local simp] Mycielski.original_adj_original
attribute [local simp] Mycielski.original_adj_shadow
attribute [local simp] Mycielski.shadow_adj_apex
attribute [local simp] Mycielski.shadow_adj_original


attribute [local simp] FractionalColouring.original_mem_lift
attribute [local simp] FractionalColouring.shadow_mem_lift
attribute [local simp] FractionalColouring.none_not_mem_lift
attribute [local simp] FractionalColouring.original_mem_liftApex
attribute [local simp] FractionalColouring.shadow_not_mem_liftApex
attribute [local simp] FractionalColouring.none_mem_liftApex
attribute [local simp] FractionalColouring.original_not_mem_shadows
attribute [local simp] FractionalColouring.shadow_mem_shadows
attribute [local simp] FractionalColouring.none_not_mem_shadows

set_option autoImplicit true
@[expose] public section
public section
open Finset hiding shadow
open Mycielski
open FractionalColouring
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {G}
namespace FractionalColouring
theorem _root_.solution (x : Finset V → ℝ) (t : ℝ) :
    ∑ S, mycielskiColouring x t S = ∑ s, x s * ((t - 1) / t) + ∑ s, x s / t + 1 / t := by
  unfold mycielskiColouring
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
end FractionalColouring
