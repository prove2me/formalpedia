-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeCSPairingScalarSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:10:57.489931+00:00
-- url     : https://prove2.me/submissions/bf009857-0727-491b-90db-113741077b59

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_0a.hex_30.Thm_Auto_aux_measurePreserving_prismTailSplit

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSPairingScalarSwap k) volume volume := by
  let Y := RealVector (k + 1) × RealVector (k + 1)
  let e0 := aux_prismTailSplitEquiv 1 (0 : Fin 2)
  let e1 := aux_prismTailSplitEquiv 1 (1 : Fin 2)
  have he0 : MeasurePreserving e0 volume volume := by
    simpa [e0] using aux_measurePreserving_prismTailSplit 1 (0 : Fin 2)
  have he1 : MeasurePreserving e1 volume volume := by
    simpa [e1] using aux_measurePreserving_prismTailSplit 1 (1 : Fin 2)
  have hscalar : MeasurePreserving (e1 ∘ e0.symm) volume volume :=
    he1.comp (he0.symm e0)
  have hwhole : MeasurePreserving (Prod.map (id : Y → Y) (e1 ∘ e0.symm)) volume volume := by
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure Y)).prod hscalar
  have hfun : aux_doublyCancellativeCSPairingScalarSwap k =
      Prod.map (id : Y → Y) (e1 ∘ e0.symm) := by
    funext p
    rfl
  rw [hfun]
  exact hwhole
end Auto
