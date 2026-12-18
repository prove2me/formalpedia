-- Prove2me | Definitions.hex_31.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationDataStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-17T23:55:56.607416+00:00
-- url     : https://prove2.me/theorems/31a80355-f2dc-504f-b149-a8190a8870d7
-- title:
--   Nonempty Polarization Data Statement
-- statement:
--   Definitions and structural lemmas for Nonempty Polarization Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyPolarizationDataStatement.lean

import Mathlib
import Definitions.hex_51.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyPolarizationData
import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff


