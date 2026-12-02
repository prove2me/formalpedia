-- Prove2me | Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
-- name    : UnitaryProducts_Spectral_TrackedBandGap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T20:27:30.315315+00:00
-- url     : https://prove2.me/theorems/762131bd-08ae-51f3-9f1d-35a5c3911dbe
-- title:
--   Tracked Band Gap
-- statement:
--   Definitions and structural lemmas for Tracked Band Gap, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def exactGap (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (B : ℝ → Set ℝ) (s : ℝ) : ℝ := by
  classical
  exact if hs : s ∈ Icc (0 : ℝ) 1 then
    if h : (Finset.univ.filter (fun i ↦ (hF s hs).eigenvalues i ∈ B s)).Nonempty ∧
        (Finset.univ.filter (fun i ↦ (hF s hs).eigenvalues i ∉ B s)).Nonempty then
      UnitaryProducts.finiteSpectralDistance (hF s hs).eigenvalues (hF s hs).eigenvalues
        _ _ h.1 h.2
    else 0
  else 0
end UnitaryProducts.Paper


