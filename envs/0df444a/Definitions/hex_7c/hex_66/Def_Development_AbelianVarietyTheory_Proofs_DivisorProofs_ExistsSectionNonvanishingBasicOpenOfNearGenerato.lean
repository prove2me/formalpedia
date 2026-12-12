-- Prove2me | Definitions.hex_7c.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonvanishingBasicOpenOfNearGenerato
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonvanishingBasicOpenOfNearGenerato
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:50:38.315479+00:00
-- url     : https://prove2.me/theorems/7c66cf14-7593-5815-8a97-515ca2a64f75
-- title:
--   Exists Section Nonvanishing Basic Open Of Near Generato
-- statement:
--   Definitions and structural lemmas for Exists Section Nonvanishing Basic Open Of Near Generato, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionNonvanishingBasicOpenOfNearGenerato.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_b0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleOfLocallyAmpleOnAffineCover
import Definitions.hex_f9.hex_91.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqBasicOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm GlobalTheory.AmpleOverBase
namespace GlobalTheory.GenNearExtend
end GlobalTheory.GenNearExtend


