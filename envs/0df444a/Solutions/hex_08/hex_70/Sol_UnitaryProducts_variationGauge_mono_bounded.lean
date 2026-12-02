-- Prove2me | solution 1 for UnitaryProducts.variationGauge_mono_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:14:34.796675+00:00
-- url     : https://prove2.me/submissions/023a1604-8d97-4135-aa67-8abe0dcce387

module
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_3f.hex_1f.Def_UnitaryProducts_Approximation_VariationRegulated
public import Theorems.hex_b0.hex_b0.Thm_UnitaryProducts_gauge_of_boundedVariation


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Filter
open scoped Topology Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : ℝ → 𝕄} {a b : ℝ}
    (hH : BoundedVariationOn H (Icc a b)) :
    MonotoneOn (variationGauge H a) (Icc a b) ∧
      ∀ s ∈ Icc a b, variationGauge H a a ≤ variationGauge H a s ∧
        variationGauge H a s ≤ variationGauge H a b :=
  have hm := (gauge_of_boundedVariation hH).1
  ⟨hm, fun _ hs ↦ ⟨hm ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1, hm hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2⟩⟩
end UnitaryProducts
