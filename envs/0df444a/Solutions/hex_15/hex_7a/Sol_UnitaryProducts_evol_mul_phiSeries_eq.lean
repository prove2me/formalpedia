-- Prove2me | solution 1 for UnitaryProducts.evol_mul_phiSeries_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:53.221896+00:00
-- url     : https://prove2.me/submissions/554ee710-c0a9-4296-99b3-59c30eec4f18

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_a6.hex_95.Thm_UnitaryProducts_mulL_apply
public import Theorems.hex_14.hex_06.Thm_UnitaryProducts_phiSeries_adL_apply


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] (B E : 𝕄) :
    evol B 1 * phiSeries (I • adL B) E = ∫ u in (0:ℝ)..1, evol B (1 - u) * E * evol B u := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ evol B (-u) * E * evol B u) volume 0 1 :=
    ((((continuous_evol B).comp continuous_neg).mul continuous_const).mul
      (continuous_evol B)).intervalIntegrable 0 1
  rw [phiSeries_adL_apply]
  have hcomm := (mulL (evol B 1)).intervalIntegral_comp_comm hint
  simp only [mulL_apply] at hcomm
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  show evol B 1 * (evol B (-u) * E * evol B u) = evol B (1 - u) * E * evol B u
  rw [← mul_assoc, ← mul_assoc, ← evol_add]
  ring_nf
end UnitaryProducts
