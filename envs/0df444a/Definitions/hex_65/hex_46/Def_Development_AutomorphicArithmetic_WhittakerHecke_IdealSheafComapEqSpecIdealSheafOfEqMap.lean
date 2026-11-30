-- Prove2me | Definitions.hex_65.hex_46.Def_Development_AutomorphicArithmetic_WhittakerHecke_IdealSheafComapEqSpecIdealSheafOfEqMap
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_IdealSheafComapEqSpecIdealSheafOfEqMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:58.471826+00:00
-- url     : https://prove2.me/theorems/65465b60-9e99-4784-8876-967b8a278e46
-- title:
--   Ideal Sheaf Comap Eq Spec Ideal Sheaf Of Eq Map
-- statement:
--   Definitions and structural lemmas for Ideal Sheaf Comap Eq Spec Ideal Sheaf Of Eq Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IdealSheafComapEqSpecIdealSheafOfEqMap.lean

import Mathlib
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open FunctorialResolution.Blowup


