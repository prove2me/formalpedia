-- Prove2me | Definitions.hex_99.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T05:35:55.783002+00:00
-- url     : https://prove2.me/theorems/99d46686-0b61-5138-b60a-b93102ee03f7
-- title:
--   Local Ring Finite Ideals Of Maximal Ideal Principal Nilp
-- statement:
--   Definitions and structural lemmas for Local Ring Finite Ideals Of Maximal Ideal Principal Nilp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalRingFiniteIdealsOfMaximalIdealPrincipalNilp.lean

import Mathlib
import Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IwLevel
namespace GlobalTheory
end GlobalTheory


