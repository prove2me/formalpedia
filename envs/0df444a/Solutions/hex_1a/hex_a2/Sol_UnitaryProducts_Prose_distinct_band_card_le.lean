-- Prove2me | solution 1 for UnitaryProducts.Prose.distinct_band_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:05:32.760151+00:00
-- url     : https://prove2.me/submissions/f2ea3fa4-3351-4be7-a1fb-844b56874a0b

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {A : 𝕄} (hA : A.IsHermitian) (S : Finset (Fin d)) :
    (S.image hA.eigenvalues).card ≤ S.card := by
  classical exact Finset.card_image_le
end UnitaryProducts.Prose
