-- Prove2me | Definitions.hex_e4.hex_76.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteCoverOfQuasiFinite
-- name    : Development_AutomorphicArithmetic_DivisorFrames_FiniteCoverOfQuasiFinite
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:56.759982+00:00
-- url     : https://prove2.me/theorems/e476ff3c-1a86-548f-b3bc-a23df2608c47
-- title:
--   Finite Cover Of Quasi Finite
-- statement:
--   Definitions and structural lemmas for Finite Cover Of Quasi Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FiniteCoverOfQuasiFinite.lean

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart


