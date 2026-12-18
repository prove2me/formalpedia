-- Prove2me | Definitions.hex_af.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopfStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopfStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T22:44:10.046331+00:00
-- url     : https://prove2.me/theorems/afd35298-49b5-5296-b6c8-f5fa804b3eda
-- title:
--   Grouplike Of Multiplicative Function Hopf Statement
-- statement:
--   Definitions and structural lemmas for Grouplike Of Multiplicative Function Hopf Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GrouplikeOfMultiplicativeFunctionHopfStatement.lean

import Mathlib
import Definitions.hex_c4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrouplikeOfMultiplicativeFunctionHopf
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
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
attribute [local instance] Over.cartesianMonoidalCategory


