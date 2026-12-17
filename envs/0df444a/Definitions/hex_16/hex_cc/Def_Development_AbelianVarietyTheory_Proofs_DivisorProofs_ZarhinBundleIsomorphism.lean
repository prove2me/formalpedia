-- Prove2me | Definitions.hex_16.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinBundleIsomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinBundleIsomorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:12:23.247109+00:00
-- url     : https://prove2.me/theorems/16ccc067-79b1-5133-82a1-478254334efc
-- title:
--   Zarhin Bundle Isomorphism
-- statement:
--   Definitions and structural lemmas for Zarhin Bundle Isomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinBundleIsomorphism.lean

import Mathlib
import Definitions.hex_8d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinFamilyInclusionPullback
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


