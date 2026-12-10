-- Prove2me | Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoprodDescOfSmoothPiecesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoprodDescOfSmoothPiecesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:27:22.443226+00:00
-- url     : https://prove2.me/theorems/36f42e93-b54d-5fe3-8de4-5acc39bdb0ab
-- title:
--   Smooth Coprod Desc Of Smooth Pieces Statement
-- statement:
--   Definitions and structural lemmas for Smooth Coprod Desc Of Smooth Pieces Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCoprodDescOfSmoothPiecesStatement.lean

import Mathlib
import Definitions.hex_e2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCoprodDescOfSmoothPieces
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory


