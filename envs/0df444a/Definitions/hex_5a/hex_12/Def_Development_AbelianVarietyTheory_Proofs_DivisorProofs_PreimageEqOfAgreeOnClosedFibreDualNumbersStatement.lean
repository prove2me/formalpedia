-- Prove2me | Definitions.hex_5a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfAgreeOnClosedFibreDualNumbersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfAgreeOnClosedFibreDualNumbersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:31:04.244478+00:00
-- url     : https://prove2.me/theorems/5a12df04-6cde-5f99-911e-16f84aa5236b
-- title:
--   Preimage Eq Of Agree On Closed Fibre Dual Numbers Statement
-- statement:
--   Definitions and structural lemmas for Preimage Eq Of Agree On Closed Fibre Dual Numbers Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreimageEqOfAgreeOnClosedFibreDualNumbersStatement.lean

import Mathlib
import Definitions.hex_de.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfAgreeOnClosedFibreDualNumbers
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4d.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConnK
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


