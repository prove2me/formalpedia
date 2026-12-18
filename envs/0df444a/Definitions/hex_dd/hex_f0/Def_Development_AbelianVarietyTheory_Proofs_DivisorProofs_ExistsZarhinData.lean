-- Prove2me | Definitions.hex_dd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsZarhinData
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T04:07:32.200231+00:00
-- url     : https://prove2.me/theorems/ddf04952-eadb-5499-955e-df5ed4e391f4
-- title:
--   Exists Zarhin Data
-- statement:
--   Definitions and structural lemmas for Exists Zarhin Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsZarhinData.lean

import Mathlib
import Definitions.hex_c6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationThetaEquivariance
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc


