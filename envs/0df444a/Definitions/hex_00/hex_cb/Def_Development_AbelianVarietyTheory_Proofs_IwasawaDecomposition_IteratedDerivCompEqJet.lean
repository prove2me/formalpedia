-- Prove2me | Definitions.hex_00.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivCompEqJet
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivCompEqJet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:38:25.602136+00:00
-- url     : https://prove2.me/theorems/00cb897a-4add-5a5f-9048-daf54177fab9
-- title:
--   Iterated Deriv Comp Eq Jet
-- statement:
--   Definitions and structural lemmas for Iterated Deriv Comp Eq Jet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IteratedDerivCompEqJet.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_cb.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricSmoothBiholomorphicTransferStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetricStatement
import Definitions.hex_01.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricJetTransferBiholomorphicStatement
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChristoffelTransferBiholomorphicStatement
import Definitions.hex_90.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeodesicJetHolomorphicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff


