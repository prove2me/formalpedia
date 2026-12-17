-- Prove2me | Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupPointSameDerivations
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupPointSameDerivations
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:16:58.867124+00:00
-- url     : https://prove2.me/theorems/c91f5e18-1335-5986-b395-c7f90fcc0c6a
-- title:
--   Exists Uniformised Group Point Same Derivations
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Group Point Same Derivations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedGroupPointSameDerivations.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantVectorFieldSemiAbelianTripleAffinStatement
import Definitions.hex_2e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTangentBasisOfRaynaudBasisStatement
import Definitions.hex_88.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointFromFormalRaynaudPointSameDerivaStatement
import Definitions.hex_8b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfInvariantDerivativesVanishSemiAbelianStatement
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
namespace GlobalTheory.FormalPointG
end GlobalTheory.FormalPointG


