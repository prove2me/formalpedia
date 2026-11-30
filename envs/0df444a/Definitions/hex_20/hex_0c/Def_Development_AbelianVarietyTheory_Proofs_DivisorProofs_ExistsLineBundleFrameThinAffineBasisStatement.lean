-- Prove2me | Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasisStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:38:20.218462+00:00
-- url     : https://prove2.me/theorems/200c0ffa-e1b3-5b48-b5b0-342306000025
-- title:
--   Exists Line Bundle Frame Thin Affine Basis Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Frame Thin Affine Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleFrameThinAffineBasisStatement.lean

import Mathlib
import Definitions.hex_db.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFrameThinAffineBasis
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory


