-- Prove2me | Definitions.hex_39.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorSymbolUniquePrincipalPolarisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorSymbolUniquePrincipalPolarisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:58:08.792179+00:00
-- url     : https://prove2.me/theorems/3936dfe8-c227-536a-b1a9-dce28a512585
-- title:
--   Heat Operator Symbol Unique Principal Polarisation
-- statement:
--   Definitions and structural lemmas for Heat Operator Symbol Unique Principal Polarisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorSymbolUniquePrincipalPolarisation.lean

import Mathlib
import Definitions.hex_15.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOpSub
import Definitions.hex_17.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubOfScaledSectionValuesStatement
import Definitions.hex_db.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulOfScaledSectionValuesStatement
import Definitions.hex_ca.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSymbolZeroOfBracketPreservingStatement
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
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
namespace GlobalTheory.HeatSym
end GlobalTheory.HeatSym


