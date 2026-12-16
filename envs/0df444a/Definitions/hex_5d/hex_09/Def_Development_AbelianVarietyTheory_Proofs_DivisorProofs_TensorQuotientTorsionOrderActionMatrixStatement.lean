-- Prove2me | Definitions.hex_5d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorQuotientTorsionOrderActionMatrixStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorQuotientTorsionOrderActionMatrixStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:30.415107+00:00
-- url     : https://prove2.me/theorems/5d094c0a-da12-5723-a374-51e9bb38d7fa
-- title:
--   Tensor Quotient Torsion Order Action Matrix Statement
-- statement:
--   Definitions and structural lemmas for Tensor Quotient Torsion Order Action Matrix Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorQuotientTorsionOrderActionMatrixStatement.lean

import Mathlib
import Definitions.hex_f4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorQuotientTorsionOrderActionMatrix
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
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
open GlobalTheory.Ex GlobalTheory.Mum.TensTor


