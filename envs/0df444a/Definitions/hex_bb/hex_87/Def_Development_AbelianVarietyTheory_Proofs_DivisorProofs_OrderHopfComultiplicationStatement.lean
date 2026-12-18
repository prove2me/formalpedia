-- Prove2me | Definitions.hex_bb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderHopfComultiplicationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderHopfComultiplicationStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T22:55:51.297708+00:00
-- url     : https://prove2.me/theorems/bb87ec0a-0a7d-599e-9047-2c05562df5a9
-- title:
--   Order Hopf Comultiplication Statement
-- statement:
--   Definitions and structural lemmas for Order Hopf Comultiplication Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderHopfComultiplicationStatement.lean

import Mathlib
import Definitions.hex_67.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderHopfComultiplication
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


