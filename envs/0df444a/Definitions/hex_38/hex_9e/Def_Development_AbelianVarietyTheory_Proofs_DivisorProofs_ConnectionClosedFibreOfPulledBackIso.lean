-- Prove2me | Definitions.hex_38.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionClosedFibreOfPulledBackIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionClosedFibreOfPulledBackIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:48:04.898952+00:00
-- url     : https://prove2.me/theorems/389e88af-4f23-5767-be4a-9cc18037d2ea
-- title:
--   Connection Closed Fibre Of Pulled Back Iso
-- statement:
--   Definitions and structural lemmas for Connection Closed Fibre Of Pulled Back Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionClosedFibreOfPulledBackIso.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnK
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Definitions.hex_5a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfAgreeOnClosedFibreDualNumbersStatement
import Definitions.hex_7b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueAddEpsMulOnDualNumberThickeningStatement
import Definitions.hex_bf.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPullbackIsomorphismUnitConstantPlusEpsFunctioStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PotIso
open GlobalTheory.KS GlobalTheory.KS.AdjDlog
end GlobalTheory.PotIso


