-- Prove2me | Definitions.hex_01.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIsoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIsoStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T05:13:49.312496+00:00
-- url     : https://prove2.me/theorems/0152b632-b403-525d-bb44-07e43cec5c01
-- title:
--   Semiabelian Hodge Bundle Iso Statement
-- statement:
--   Definitions and structural lemmas for Semiabelian Hodge Bundle Iso Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianHodgeBundleIsoStatement.lean

import Mathlib
import Definitions.hex_6b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIso
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj


