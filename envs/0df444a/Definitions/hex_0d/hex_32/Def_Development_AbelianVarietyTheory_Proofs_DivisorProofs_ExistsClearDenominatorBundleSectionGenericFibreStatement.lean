-- Prove2me | Definitions.hex_0d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClearDenominatorBundleSectionGenericFibreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClearDenominatorBundleSectionGenericFibreStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:46:20.824553+00:00
-- url     : https://prove2.me/theorems/0d3251ba-74e3-56d0-84a7-bb8076558826
-- title:
--   Exists Clear Denominator Bundle Section Generic Fibre Statement
-- statement:
--   Definitions and structural lemmas for Exists Clear Denominator Bundle Section Generic Fibre Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClearDenominatorBundleSectionGenericFibreStatement.lean

import Mathlib
import Definitions.hex_d0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClearDenominatorBundleSectionGenericFibre
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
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


