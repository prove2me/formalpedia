-- Prove2me | solution 1 for Auto.aux_finiteHolder_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:33.044126+00:00
-- url     : https://prove2.me/submissions/3bfe3137-3aa9-445c-abd5-2bc0c2fbf49f

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {m : ℕ} (f : Fin m → α → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) μ)
    (p : Fin m → ℝ) (hp : ∑ i, p i = 1) (hp_nonneg : ∀ i, 0 ≤ p i) :
    ∫⁻ x, ∏ i, (f i x) ^ p i ∂μ ≤ ∏ i, (∫⁻ x, f i x ∂μ) ^ p i := by
  simpa using ENNReal.lintegral_prod_norm_pow_le Finset.univ
    (fun i _ => hf i) hp (fun i _ => hp_nonneg i)
end Auto
