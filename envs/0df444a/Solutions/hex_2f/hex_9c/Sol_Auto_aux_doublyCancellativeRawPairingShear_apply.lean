-- Prove2me | solution 1 for Auto.aux_doublyCancellativeRawPairingShear_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:25:32.801369+00:00
-- url     : https://prove2.me/submissions/9adbd8d8-8aa9-4c64-b2e3-ec74a6f2cb8e

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_9e.hex_b2.Thm_Auto_aux_doublyCancellativeRawPairingTailScalarEquiv_apply

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ)
    (y : RealVector (k + 1) × RealVector (k + 1))
    (t q : ℝ) (x : RealVector (k + 1 + 1 - (k + 1))) :
    aux_doublyCancellativeRawPairingShear k ((y, (t, x)), q) =
      ((y, (t, fun _ => x ⟨0, by omega⟩ - q)), x ⟨0, by omega⟩) := by
  dsimp [aux_doublyCancellativeRawPairingShear]
  simp only [MeasurableEquiv.trans, MeasurableEquiv.prodAssoc,
    MeasurableEquiv.prodCongr, MeasurableEquiv.refl_toEquiv,
    aux_doublyCancellativeRawPairingTailShear,
    aux_doublyCancellativeRawPairingScalarShear, MeasurableEquiv.symm_mk,
    MeasurableEquiv.coe_mk, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.coe_trans,
    MeasurableEquiv.coe_toEquiv, Equiv.coe_fn_mk, Prod.map_apply, id_eq,
    Function.comp_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq, true_and]
  constructor
  · apply (aux_doublyCancellativeRawPairingTailScalarEquiv k).injective
    rw [MeasurableEquiv.apply_symm_apply]
    rw [aux_doublyCancellativeRawPairingTailScalarEquiv_apply]
    rfl
  · exact aux_doublyCancellativeRawPairingTailScalarEquiv_apply k x
end Auto
