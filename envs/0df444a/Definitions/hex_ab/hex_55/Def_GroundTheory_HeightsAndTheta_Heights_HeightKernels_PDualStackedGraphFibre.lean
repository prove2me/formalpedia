-- Prove2me | Definitions.hex_ab.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphFibre
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:49:24.775495+00:00
-- url     : https://prove2.me/theorems/ab55c029-610a-5574-9b03-c40df576a721
-- title:
--   PDual Stacked Graph Fibre
-- statement:
--   Definitions and structural lemmas for PDual Stacked Graph Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PDualStackedGraphFibre.lean

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
namespace StackedGraphFibre
variable {K' : Type} [Fintype K'] {ι : K' → Type} [∀ k, Fintype (ι k)]
open Classical in

def vertWeight {n : ℕ} (L : Fin n → HermLine ι) (W : Ideal (MRing ι)) : ℝ :=
  if IsHorizontal W then 0 else (geoNum n W (fun j => (L j).a) : ℝ) * Real.log (charOf W)
end StackedGraphFibre
end
end GroundTheory.Heights₂.Heights


