-- Prove2me | Definitions.hex_18.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSignStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSignStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:13:57.095665+00:00
-- url     : https://prove2.me/theorems/18aac6dc-9b60-5eea-bed3-d4c199a484a2
-- title:
--   Torus Point Permutation Sign Statement
-- statement:
--   Definitions and structural lemmas for Torus Point Permutation Sign Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusPointPermutationSignStatement.lean

import Mathlib
import Definitions.hex_e2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSign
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


