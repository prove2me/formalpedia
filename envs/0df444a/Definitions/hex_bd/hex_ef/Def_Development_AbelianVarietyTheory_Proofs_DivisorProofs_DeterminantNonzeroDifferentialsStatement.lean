-- Prove2me | Definitions.hex_bd.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentialsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentialsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:04:21.914473+00:00
-- url     : https://prove2.me/theorems/bdef0a83-db17-5c4d-8652-a3a806603230
-- title:
--   Determinant Nonzero Differentials Statement
-- statement:
--   Definitions and structural lemmas for Determinant Nonzero Differentials Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantNonzeroDifferentialsStatement.lean

import Mathlib
import Definitions.hex_55.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantNonzeroDifferentials
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory


