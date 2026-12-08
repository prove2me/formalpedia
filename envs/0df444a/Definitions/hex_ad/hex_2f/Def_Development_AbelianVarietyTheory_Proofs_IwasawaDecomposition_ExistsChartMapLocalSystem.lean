-- Prove2me | Definitions.hex_ad.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystem
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartMapLocalSystem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T06:54:38.22183+00:00
-- url     : https://prove2.me/theorems/ad2fb358-f704-587a-9d37-3c9c9729a2f2
-- title:
--   Exists Chart Map Local System
-- statement:
--   Definitions and structural lemmas for Exists Chart Map Local System, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartMapLocalSystem.lean

import Mathlib
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_6b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenImmersionGeneric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
namespace GlobalTheory.LocM.ChartLift
end GlobalTheory.LocM.ChartLift


