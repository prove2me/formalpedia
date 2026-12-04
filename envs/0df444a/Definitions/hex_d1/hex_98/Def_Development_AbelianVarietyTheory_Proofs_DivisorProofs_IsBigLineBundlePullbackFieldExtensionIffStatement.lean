-- Prove2me | Definitions.hex_d1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigLineBundlePullbackFieldExtensionIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigLineBundlePullbackFieldExtensionIffStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:46:58.274661+00:00
-- url     : https://prove2.me/theorems/d1986da7-41b1-5c61-ba0b-d4cd2a9e1ea1
-- title:
--   Is Big Line Bundle Pullback Field Extension Iff Statement
-- statement:
--   Definitions and structural lemmas for Is Big Line Bundle Pullback Field Extension Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBigLineBundlePullbackFieldExtensionIffStatement.lean

import Mathlib
import Definitions.hex_cc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBigLineBundlePullbackFieldExtensionIff
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh


