-- Prove2me | Definitions.hex_c3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestrictionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestrictionStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T23:12:54.832563+00:00
-- url     : https://prove2.me/theorems/c3b82dd6-e87c-5453-94c7-a37a780861ce
-- title:
--   Cotangent Torsion Compat Restriction Statement
-- statement:
--   Definitions and structural lemmas for Cotangent Torsion Compat Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentTorsionCompatRestrictionStatement.lean

import Mathlib
import Definitions.hex_44.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentTorsionCompatRestriction
import Mathlib
import Definitions.hex_a4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpOverFstComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory.SqZeroPt
open scoped GlobalTheory.SqZeroPt
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.OpenOmega


