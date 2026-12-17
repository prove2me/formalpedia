-- Prove2me | Definitions.hex_4f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatioAgreeOnOverlapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatioAgreeOnOverlapStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:54:14.250149+00:00
-- url     : https://prove2.me/theorems/4f7fab3d-631b-57ad-954a-5749afd1e3a4
-- title:
--   Ratio Agree On Overlap Statement
-- statement:
--   Definitions and structural lemmas for Ratio Agree On Overlap Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RatioAgreeOnOverlapStatement.lean

import Mathlib
import Definitions.hex_5f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatioAgreeOnOverlap
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_ab.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsSMulRegularNatCast
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProperToroidalModelStructureMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
attribute [local instance] Over.cartesianMonoidalCategory


