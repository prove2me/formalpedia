-- Prove2me | solution 1 for UnitaryProducts.eVariationOn_le_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:36.398371+00:00
-- url     : https://prove2.me/submissions/03f9b225-c602-4273-9cbb-fa2a6d04eb75

module
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Definitions.hex_3b.hex_08.Def_UnitaryProducts_Approximation_LevelPartitions
public import Definitions.hex_da.hex_9a.Def_UnitaryProducts_Approximation_VariationGauge

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set
open scoped Matrix.Norms.L2Operator NNReal ENNReal
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ} {L : ℝ≥0}
    (hH : LipschitzOnWith L H (Icc a b)) :
    eVariationOn H (Icc a b) ≤ ENNReal.ofReal ((L : ℝ) * (b - a)) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty_of_lt hba, eVariationOn.subsingleton H subsingleton_empty]; exact zero_le
  have hid : eVariationOn id (Icc a b) ≤ ENNReal.ofReal (b - a) := by
    simpa only [inter_self, id_eq] using
      monotoneOn_id.eVariationOn_le (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  calc eVariationOn (H ∘ id) (Icc a b) ≤ L * eVariationOn id (Icc a b) :=
        hH.comp_eVariationOn_le (mapsTo_id _)
    _ ≤ L * ENNReal.ofReal (b - a) := by gcongr
    _ = ENNReal.ofReal ((L : ℝ) * (b - a)) := by
        rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal]
end UnitaryProducts
