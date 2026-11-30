-- Prove2me | Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
-- name    : GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:06:19.991056+00:00
-- url     : https://prove2.me/theorems/68998031-673d-4820-89e9-7542054abdfe
-- title:
--   PTube Deep Area Count
-- statement:
--   Definitions and structural lemmas for PTube Deep Area Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PTubeDeepAreaCount.lean

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
namespace TubeDeepAreaCount
variable {n d : ℕ}
def phiPoly (A : Matrix (Fin (d + 1)) (Fin n) ℂ) (P : MvPolynomial (Fin (d + 1)) ℂ) (I : Fin d → Fin n) :
    Fin (d + 1) → MvPolynomial (Fin n) ℂ :=
  vecCons (pullback A P) fun i => X (I i)
end TubeDeepAreaCount
end
end GroundTheory.Heights₂.Heights


