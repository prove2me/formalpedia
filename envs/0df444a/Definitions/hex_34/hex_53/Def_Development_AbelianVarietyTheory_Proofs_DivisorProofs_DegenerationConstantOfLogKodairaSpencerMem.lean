-- Prove2me | Definitions.hex_34.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationConstantOfLogKodairaSpencerMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationConstantOfLogKodairaSpencerMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T06:49:48.243397+00:00
-- url     : https://prove2.me/theorems/34538a8e-4fe4-5c4e-a21a-32cc0d9ec96a
-- title:
--   Degeneration Constant Of Log Kodaira Spencer Mem
-- statement:
--   Definitions and structural lemmas for Degeneration Constant Of Log Kodaira Spencer Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegenerationConstantOfLogKodairaSpencerMem.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_4c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageOfClosedPoint
import Definitions.hex_8b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromSpecAppLETopEq
import Definitions.hex_8e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailMore
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConstAlongOfKodairaSpencerZeroChartStatement
import Definitions.hex_51.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroOfToricChartToGenericFibre
import Definitions.hex_cc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAbelianLocusToricChartIffNotMemBoundary
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricChartCompGenericFibreInclusionEqSpecChartMa
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentBasisPullbackToSpecOfAffineOpen
import Definitions.hex_d0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerPullbackSemiAbelianMapStatement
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
open GlobalTheory.LocM GlobalTheory.PolFan ReciprocityTheory.AnForm.R
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartDer
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChartConst
end GlobalTheory.ChartConst


