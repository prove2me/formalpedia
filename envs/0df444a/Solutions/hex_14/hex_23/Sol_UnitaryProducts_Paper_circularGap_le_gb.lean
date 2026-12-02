-- Prove2me | solution 1 for UnitaryProducts.Paper.circularGap_le_gb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:32:27.696121+00:00
-- url     : https://prove2.me/submissions/648f1550-7f4c-46a8-8037-0cd9ab01e9cd

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {U : 𝕄} {α β x y : ℝ} (hx : x ∈ Ioo α β) (hy : y ∈ Ioo β (α + 2 * π))
    (hxs : Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U)
    (hys : Complex.exp (-I * (y : ℂ)) ∈ spectrum ℂ U) :
    circularGap U α β ≤ min (y-x) (2*π-(y-x)) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro g ⟨x', y', hx', hy', -, -, rfl⟩
    exact le_min (by linarith [hx'.2, hy'.1]) (by linarith [hx'.1, hy'.2])
  · exact ⟨x, y, hx, hy, hxs, hys, rfl⟩
end UnitaryProducts.Paper
