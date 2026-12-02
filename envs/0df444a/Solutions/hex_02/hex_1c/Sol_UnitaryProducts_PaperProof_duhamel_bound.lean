-- Prove2me | solution 1 for UnitaryProducts.PaperProof.duhamel_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:16.15579+00:00
-- url     : https://prove2.me/submissions/25d3ec0f-de72-4456-a6db-5c6e1abbba60

module
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_39.hex_4c.Def_UnitaryProducts_Prose_Preliminaries
public import Definitions.hex_05.hex_7e.Def_UnitaryProducts_PaperProof_Steps2
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Theorems.hex_82.hex_8f.Thm_UnitaryProducts_PaperProof_duhamel_integral_identity
public import Theorems.hex_ed.hex_75.Thm_UnitaryProducts_PaperProof_duhamel_display_chain


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (hab : a ≤ b) {K G U V : ℝ → 𝕄}
    (hKr : IsRegulated K a b) (hGr : IsRegulated G a b)
    (hU : IsEvolution K U a b) (hV : IsEvolution G V a b) :
    ‖V b - U b‖ ≤ ∫ t in a..b, ‖K t - G t‖ := by
  have hidentity := duhamel_integral_identity hab hKr hGr hU hV
  obtain ⟨hunitary, hintegral, hnorm⟩ := duhamel_display_chain hab hU hV hidentity
  -- Equation (2.3): unitary invariance, the Duhamel identity, then the integral norm bound.
  have hcompare := (hunitary.trans hintegral).le
  exact hcompare.trans hnorm
end UnitaryProducts.PaperProof
