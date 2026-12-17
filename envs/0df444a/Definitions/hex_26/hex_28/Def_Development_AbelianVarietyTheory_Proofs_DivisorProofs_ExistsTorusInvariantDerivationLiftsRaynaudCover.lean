-- Prove2me | Definitions.hex_26.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantDerivationLiftsRaynaudCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantDerivationLiftsRaynaudCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:01:50.278303+00:00
-- url     : https://prove2.me/theorems/2628f1b7-0d4d-55e0-9045-b542e1d3d6d7
-- title:
--   Exists Torus Invariant Derivation Lifts Raynaud Cover
-- statement:
--   Definitions and structural lemmas for Exists Torus Invariant Derivation Lifts Raynaud Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusInvariantDerivationLiftsRaynaudCover.lean

import Definitions.hex_c1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantLiftDerivationRaynaudStatement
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
set_option autoImplicit false


