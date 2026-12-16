-- Prove2me | Definitions.hex_f4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSignatureSumEqTwiceDimensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSignatureSumEqTwiceDimensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:32:12.674116+00:00
-- url     : https://prove2.me/theorems/f44fc73d-ef1f-5ed4-85cd-c3aa685eb2cb
-- title:
--   Cm Type Signature Sum Eq Twice Dimension Statement
-- statement:
--   Definitions and structural lemmas for Cm Type Signature Sum Eq Twice Dimension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTypeSignatureSumEqTwiceDimensionStatement.lean

import Mathlib
import Definitions.hex_5f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTypeSignatureSumEqTwiceDimension
import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigRank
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
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory


