-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_band_gap_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:15.27581+00:00
-- url     : https://prove2.me/submissions/e7934752-4e1d-49aa-9fb3-e34fa85c1a9c

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Theorems.hex_80.hex_0a.Thm_UnitaryProducts_PaperProof_spectralWindowGap_eq_circularGap

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (W : ℝ → 𝕄) (α β : ℝ → ℝ)
    (hband : circularBand W α β) (hu : (walk W 1).1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    spectralWindowGap true (W s) (α s) (β s) = circularGap (W s) (α s) (β s) := by
  have hb := hband.2.2 s hs
  exact spectralWindowGap_eq_circularGap (hu s hs) hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
end UnitaryProducts.PaperProof
