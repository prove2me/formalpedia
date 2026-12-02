-- Prove2me | Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
-- name    : UnitaryProducts_Spectral_SampledWidth
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:05:52.614275+00:00
-- url     : https://prove2.me/theorems/156540f8-0b2b-57c8-9111-e1d9b7801e62
-- title:
--   Sampled Width
-- statement:
--   Definitions and structural lemmas for Sampled Width, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/SampledWidth.lean

module
public import Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator Pointwise
open Real Set
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
def finiteEigenphaseGap (θ : Fin d → ℝ) (S : Finset (Fin d))
    (hS : S.Nonempty) (hR : Sᶜ.Nonempty) : ℝ :=
  S.inf' hS (fun i ↦ Sᶜ.inf' hR
    (fun j ↦ ‖((θ i - θ j : ℝ) : AddCircle (2 * π))‖))
end UnitaryProducts.Paper


