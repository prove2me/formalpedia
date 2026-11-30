-- Prove2me | Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:32:18.964753+00:00
-- url     : https://prove2.me/theorems/04ca5bf8-7158-576c-aa40-93d77afe850f
-- title:
--   Exists At Pi G1 Eq CPow Mul Integral Series
-- statement:
--   Definitions and structural lemmas for Exists At Pi G1 Eq CPow Mul Integral Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ExistsAtPiG1EqCPowMulIntegralSeries.lean

import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
section Scale
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
end Scale
end Formalism.MainNotions.FormalGroupSystem.Pf


