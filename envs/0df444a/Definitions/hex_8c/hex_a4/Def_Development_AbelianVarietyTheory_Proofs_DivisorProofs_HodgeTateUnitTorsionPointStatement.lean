-- Prove2me | Definitions.hex_8c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateUnitTorsionPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateUnitTorsionPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:36:54.358472+00:00
-- url     : https://prove2.me/theorems/8ca4f5e5-ce61-553c-82e6-e5e55b778bd8
-- title:
--   Hodge Tate Unit Torsion Point Statement
-- statement:
--   Definitions and structural lemmas for Hodge Tate Unit Torsion Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateUnitTorsionPointStatement.lean

import Mathlib
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateUnitTorsionPoint
import Mathlib
import Definitions.hex_fe.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PtMapDualBCLeft
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
open GlobalTheory.FlatModel GlobalTheory.FinPartAt
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete


