-- Prove2me | Definitions.hex_38.hex_2c.Def_OneMfld_GlueBlocks
-- name    : OneMfld_GlueBlocks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:37:28.647004+00:00
-- url     : https://prove2.me/theorems/382c7d9b-91b9-5d35-af75-7f819bdb3469
-- title:
--   Glue Blocks
-- statement:
--   Definitions and structural lemmas for Glue Blocks, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/GlueBlocks.lean

import Mathlib
import Definitions.hex_6a.hex_48.Def_OneMfld_UnitInterval
set_option autoImplicit true
open Set Topology
noncomputable section
def halfOPH :
    { e : OpenPartialHomeomorph NNReal UnitInterval //
      e.source = Iio 1 ∧ e.target = {y : UnitInterval | (y : ℝ) < 1/2} ∧
      ∀ x : NNReal, x ∈ Iio (1 : NNReal) → ((e x : ℝ) = x / 2) } := by
  have hmem : ∀ x : NNReal, min ((x : ℝ) / 2) 1 ∈ UnitInterval := fun x =>
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  refine ⟨{ toFun := fun x => ⟨min ((x : ℝ) / 2) 1, hmem x⟩
            invFun := fun y => Real.toNNReal (2 * (y : ℝ))
            source := Iio 1
            target := {y : UnitInterval | (y : ℝ) < 1/2}
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := isOpen_Iio
            open_target := ?_
            continuousOn_toFun :=
              (((NNReal.continuous_coe.div_const 2).min continuous_const).subtype_mk
                hmem).continuousOn
            continuousOn_invFun :=
              (continuous_real_toNNReal.comp
                (continuous_const.mul continuous_subtype_val)).continuousOn },
    rfl, rfl, fun x hx => ?_⟩
  · -- map_source'
    intro x hx
    have hx1 : x < (1 : NNReal) := hx
    have hx' : (x : ℝ) < 1 := by exact_mod_cast hx1
    show min ((x : ℝ) / 2) 1 < 1/2
    rw [min_eq_left (by linarith : (x : ℝ) / 2 ≤ 1)]
    linarith
  · -- map_target'
    intro y hy
    have hy' : (y : ℝ) < 1/2 := hy
    have h2 : (0:ℝ) ≤ 2 * (y : ℝ) := mul_nonneg (by norm_num) y.2.1
    show Real.toNNReal (2 * (y : ℝ)) < 1
    rw [Real.toNNReal_lt_iff_lt_coe h2, NNReal.coe_one]
    linarith
  · -- left_inv'
    intro x hx
    have hx1 : x < (1 : NNReal) := hx
    have hx' : (x : ℝ) < 1 := by exact_mod_cast hx1
    show Real.toNNReal (2 * min ((x : ℝ) / 2) 1) = x
    rw [min_eq_left (by linarith : (x : ℝ) / 2 ≤ 1),
      show 2 * ((x : ℝ) / 2) = (x : ℝ) from by ring]
    exact Real.toNNReal_coe
  · -- right_inv'
    intro y hy
    have hy' : (y : ℝ) < 1/2 := hy
    have h2 : (0:ℝ) ≤ 2 * (y : ℝ) := mul_nonneg (by norm_num) y.2.1
    apply Subtype.ext
    show min ((Real.toNNReal (2 * (y : ℝ)) : ℝ) / 2) 1 = (y : ℝ)
    rw [Real.coe_toNNReal _ h2,
      show 2 * (y : ℝ) / 2 = (y : ℝ) from by ring]
    exact min_eq_left y.2.2
  · -- open_target
    exact isOpen_Iio.preimage continuous_subtype_val
  · -- e x = x / 2 on the source
    have hx1 : x < (1 : NNReal) := hx
    have hx' : (x : ℝ) < 1 := by exact_mod_cast hx1
    exact min_eq_left (by linarith : (x : ℝ) / 2 ≤ 1)
def mobiusOPH (k : NNReal) (hk : 0 < k) :
    { e : OpenPartialHomeomorph NNReal UnitInterval //
      e.source = univ ∧ e.target = {y : UnitInterval | 0 < (y : ℝ)} ∧
      (∀ x : NNReal, (e x : ℝ) = k / (x + k)) ∧
      (∀ x₁ x₂ : NNReal, x₁ < x₂ → (e x₂ : ℝ) < (e x₁ : ℝ)) } := by
  have hk' : (0:ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden : ∀ x : NNReal, (0:ℝ) < (x : ℝ) + (k : ℝ) := fun x =>
    add_pos_of_nonneg_of_pos x.coe_nonneg hk'
  have hmem : ∀ x : NNReal, (k : ℝ) / ((x : ℝ) + (k : ℝ)) ∈ UnitInterval := fun x =>
    ⟨le_of_lt (div_pos hk' (hden x)),
     (div_le_one (hden x)).mpr (le_add_of_nonneg_left x.coe_nonneg)⟩
  have key : ∀ a : ℝ, (k : ℝ) / ((k : ℝ) / a) = a := fun a => by
    rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, div_self hk'.ne', mul_one]
  refine ⟨{ toFun := fun x => ⟨(k : ℝ) / ((x : ℝ) + (k : ℝ)), hmem x⟩
            invFun := fun y => Real.toNNReal ((k : ℝ) / (y : ℝ) - (k : ℝ))
            source := univ
            target := {y : UnitInterval | 0 < (y : ℝ)}
            map_source' := fun x _ => div_pos hk' (hden x)
            map_target' := fun y _ => mem_univ _
            left_inv' := ?_
            right_inv' := ?_
            open_source := isOpen_univ
            open_target := isOpen_Ioi.preimage continuous_subtype_val
            continuousOn_toFun := ((Continuous.div continuous_const
              (NNReal.continuous_coe.add continuous_const)
              (fun x => (hden x).ne')).subtype_mk hmem).continuousOn
            continuousOn_invFun := continuous_real_toNNReal.comp_continuousOn
              ((continuousOn_const.div continuous_subtype_val.continuousOn
                (fun y hy => ne_of_gt (hy : (0:ℝ) < (y : ℝ)))).sub continuousOn_const) },
    rfl, rfl, fun x => rfl, ?_⟩
  · -- left_inv'
    intro x _
    show Real.toNNReal ((k : ℝ) / ((k : ℝ) / ((x : ℝ) + (k : ℝ))) - (k : ℝ)) = x
    rw [key, show (x : ℝ) + (k : ℝ) - (k : ℝ) = (x : ℝ) from by ring]
    exact Real.toNNReal_coe
  · -- right_inv'
    intro y hy
    have hy' : (0:ℝ) < (y : ℝ) := hy
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    have hknn : (k : ℝ) ≤ (k : ℝ) / (y : ℝ) := by
      rw [le_div_iff₀ hy']
      exact mul_le_of_le_one_right hk'.le hy1
    apply Subtype.ext
    show (k : ℝ) / ((Real.toNNReal ((k : ℝ) / (y : ℝ) - (k : ℝ)) : ℝ) + (k : ℝ)) = (y : ℝ)
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hknn),
      show (k : ℝ) / (y : ℝ) - (k : ℝ) + (k : ℝ) = (k : ℝ) / (y : ℝ) from by ring,
      key]
  · -- strictly decreasing
    intro x₁ x₂ h
    have h' : (x₁ : ℝ) < (x₂ : ℝ) := by exact_mod_cast h
    exact div_lt_div_of_pos_left hk' (hden x₁)
      (by linarith : (x₁ : ℝ) + (k : ℝ) < (x₂ : ℝ) + (k : ℝ))


