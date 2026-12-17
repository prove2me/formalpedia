-- Prove2me | Definitions.hex_10.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSecondOrderSymbolVanishesOfPolarisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalSecondOrderSymbolVanishesOfPolarisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:50:05.523335+00:00
-- url     : https://prove2.me/theorems/109a0a25-bf8c-55ef-9035-c0046d6cbf03
-- title:
--   Vertical Second Order Symbol Vanishes Of Polarisation
-- statement:
--   Definitions and structural lemmas for Vertical Second Order Symbol Vanishes Of Polarisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalSecondOrderSymbolVanishesOfPolarisation.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_36.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineCoverByPolarizationPowerSectionsStatement
import Definitions.hex_87.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstOfRegularOnCoverAbelianVarietyStatement
import Definitions.hex_e4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageNonemptyOpenOfPointValueInjectiveStatement
import Definitions.hex_50.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRelationZeroDerivationOfShiftedStatement
import Definitions.hex_74.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatSymbolRegularOnSectionNonvanishingLocusStatement
import Definitions.hex_cc.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolEntriesRegularAffineOpenStatement
import Definitions.hex_7b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixZeroDerivationEqZeroStatement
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


