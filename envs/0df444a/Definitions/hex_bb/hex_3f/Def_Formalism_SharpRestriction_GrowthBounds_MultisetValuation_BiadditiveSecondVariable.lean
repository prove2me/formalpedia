-- Prove2me | Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:31:42.274714+00:00
-- url     : https://prove2.me/theorems/bb3f09c6-724d-5a36-8fa9-3a5439508b4f
-- title:
--   Biadditive Second Variable
-- statement:
--   Definitions and structural lemmas for Biadditive Second Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/BiadditiveSecondVariable.lean

import Definitions.hex_4c.hex_0f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveFirstVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF Gser IsLawOfLog cob at1 in3 d1 swap2 DivAB BetaHyp UnrOK)
attribute [local instance] Formalism.InvariantFactorPaths.G7.WModel.nf sx_charZero
variable {p : ℕ} [hp : Fact p.Prime]
def sx_j : Fin 2 → ℕ := ![0, 1]
def sx_rho (p : ℕ) [Fact p.Prime] : ℕ → MvPowerSeries (Fin 2) (K0 p) :=
  fun k => if k = 0 then MvPowerSeries.X 0 else if k = 1 then MvPowerSeries.X 1 else 0
end Formalism.MainNotions.FormalGroupSystem.Pf


