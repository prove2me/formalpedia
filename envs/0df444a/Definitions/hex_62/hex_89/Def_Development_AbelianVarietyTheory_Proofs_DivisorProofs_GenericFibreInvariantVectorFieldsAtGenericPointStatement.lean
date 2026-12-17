-- Prove2me | Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreInvariantVectorFieldsAtGenericPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreInvariantVectorFieldsAtGenericPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:58.581998+00:00
-- url     : https://prove2.me/theorems/6289d468-1cda-58e0-9cd8-20cbe4f5aa8c
-- title:
--   Generic Fibre Invariant Vector Fields At Generic Point Statement
-- statement:
--   Definitions and structural lemmas for Generic Fibre Invariant Vector Fields At Generic Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreInvariantVectorFieldsAtGenericPointStatement.lean

import Mathlib
import Definitions.hex_dc.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreInvariantVectorFieldsAtGenericPoint
import Mathlib
import Definitions.hex_15.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOpSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory


