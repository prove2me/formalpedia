-- Prove2me | solution 1 for UnitaryProducts.level_bdd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:08:31.21147+00:00
-- url     : https://prove2.me/submissions/7f5d1a61-1420-4d90-aac1-5b9e368e3492

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (φ : ℝ → ℝ) (T : ℝ) (n j : ℕ) :
    BddBelow {x ∈ Icc 0 T | (j : ℝ) * (φ T - φ 0) / n ≤ φ x - φ 0} :=
  ⟨0, fun _ hx ↦ hx.1.1⟩
end UnitaryProducts
