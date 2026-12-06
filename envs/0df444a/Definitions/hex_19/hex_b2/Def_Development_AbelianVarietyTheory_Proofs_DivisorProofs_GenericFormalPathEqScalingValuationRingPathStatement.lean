-- Prove2me | Definitions.hex_19.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFormalPathEqScalingValuationRingPathStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFormalPathEqScalingValuationRingPathStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:38:49.561039+00:00
-- url     : https://prove2.me/theorems/19b2bcf5-c012-54b5-b5b2-6f021f405d4f
-- title:
--   Generic Formal Path Eq Scaling Valuation Ring Path Statement
-- statement:
--   Definitions and structural lemmas for Generic Formal Path Eq Scaling Valuation Ring Path Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFormalPathEqScalingValuationRingPathStatement.lean

import Mathlib
import Definitions.hex_79.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFormalPathEqScalingValuationRingPath
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc


