-- Prove2me | Definitions.hex_77.hex_37.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_NormOrd
-- name    : ReciprocityTheory_L2DbarEstimates_NormFibrations_NormOrd
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:37:31.321413+00:00
-- url     : https://prove2.me/theorems/773734f2-1109-4667-a3d6-817f258ab246
-- title:
--   Norm Ord
-- statement:
--   Definitions and structural lemmas for Norm Ord, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/NormFibrations/NormOrd.lean

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_99.hex_15.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_HoloSectionStatement
import Definitions.hex_50.hex_2c.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_IteratedFDerivEqZeroOfIsBigO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
namespace ReciprocityTheory.L2DbarEstimates
open Filter Topology
def NormOrdStatement : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] (z : M → V n) (f : M → ℂ) (x : M) (m : ℕ),
    IsLocalHomeomorph z → Holo n z f → VanishesBeyond n z f x m →
    Norm.VanishOrder n z f x (m + 1)
end ReciprocityTheory.L2DbarEstimates


