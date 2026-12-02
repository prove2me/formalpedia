-- Prove2me | Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
-- name    : UnitaryProducts_PaperProof_CorProducts
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T22:36:31.247611+00:00
-- url     : https://prove2.me/theorems/a98c447c-037f-5878-bcff-4ac770f0fd4d
-- title:
--   Cor Products
-- statement:
--   Definitions and structural lemmas for Cor Products, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CorProducts.lean

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def paperWalkSquare (w : ℝ) : ℝ :=
  let c₁ := cellConstant w / 4 + 1 / 64
  let κ := if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
  (1 / 24 + frameMult w) / Real.cos (w / 4) ^ 2 +
    c₁ * κ ^ 2 + 2 * deriv frameMult w * κ +
    (frameMult w - frameMult 0) * κ ^ 2
end UnitaryProducts.PaperProof
namespace UnitaryProducts.Paper
def walkEnergy {d : ℕ} (w : ℝ) (W : ℝ → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  let Wd := derivWithin W (Icc (0 : ℝ) 1)
  let Wdd := derivWithin Wd (Icc (0 : ℝ) 1)
  let κ := if w = 0 then 1 else (w / 2) / Real.sin (w / 2)
  PaperProof.cellConstant w * κ * (‖Wd 0‖ + ‖Wd 1‖) +
    (1 / 24 + frameMult w) * κ * unitSupNorm Wdd +
    PaperProof.paperWalkSquare w * unitSupNorm Wd ^ 2
end UnitaryProducts.Paper
namespace UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
end UnitaryProducts.PaperProof


