-- Prove2me | Definitions.hex_d5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentSurjectsOfOpenClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentSurjectsOfOpenClosedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:46:27.154896+00:00
-- url     : https://prove2.me/theorems/d501b59b-0957-5a64-9554-fb1686790865
-- title:
--   Component Surjects Of Open Closed Statement
-- statement:
--   Definitions and structural lemmas for Component Surjects Of Open Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComponentSurjectsOfOpenClosedStatement.lean

import Mathlib
import Definitions.hex_0f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentSurjectsOfOpenClosed
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open NumberField IsDedekindDomain
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.HTLat.OmegaRank GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.LineNorm
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.FlatModel


