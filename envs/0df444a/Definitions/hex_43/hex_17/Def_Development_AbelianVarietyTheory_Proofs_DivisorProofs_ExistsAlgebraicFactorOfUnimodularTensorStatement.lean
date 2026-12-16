-- Prove2me | Definitions.hex_43.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicFactorOfUnimodularTensorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicFactorOfUnimodularTensorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:21.144846+00:00
-- url     : https://prove2.me/theorems/4317ca61-3d97-5b5f-994d-04e891113f41
-- title:
--   Exists Algebraic Factor Of Unimodular Tensor Statement
-- statement:
--   Definitions and structural lemmas for Exists Algebraic Factor Of Unimodular Tensor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAlgebraicFactorOfUnimodularTensorStatement.lean

import Mathlib
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicFactorOfUnimodularTensor
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


