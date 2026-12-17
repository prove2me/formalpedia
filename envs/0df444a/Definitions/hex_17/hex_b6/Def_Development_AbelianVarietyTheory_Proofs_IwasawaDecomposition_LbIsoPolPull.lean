-- Prove2me | Definitions.hex_17.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoPolPull
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LbIsoPolPull
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:46:57.972832+00:00
-- url     : https://prove2.me/theorems/17b6a264-0d37-5fc2-86c7-acb8c28c300a
-- title:
--   Lb Iso Pol Pull
-- statement:
--   Definitions and structural lemmas for Lb Iso Pol Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LbIsoPolPull.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_8a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDeterminantIsoStatement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagBoundaryIsoStatement
import Definitions.hex_90.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelationStatement
import Definitions.hex_74.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootDivisorSumTrivialStatement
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


