-- Prove2me | Definitions.hex_8d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieBasisExpCoordsDetBoundedAlongArc
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LieBasisExpCoordsDetBoundedAlongArc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:36:00.245382+00:00
-- url     : https://prove2.me/theorems/8d6e464d-9631-5c0f-a998-b39884926b8c
-- title:
--   Lie Basis Exp Coords Det Bounded Along Arc
-- statement:
--   Definitions and structural lemmas for Lie Basis Exp Coords Det Bounded Along Arc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LieBasisExpCoordsDetBoundedAlongArc.lean

import Mathlib
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_ee.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeyAtIffExistsKeyAtVia
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_17.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantLieBasisAnalyticBasisArcStatement
import Definitions.hex_f9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcLieBasisExponentialCoordsHasSumStatement
import Definitions.hex_3b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBoundedConvergentPowerSeriesMatrixETwoPiStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
noncomputable section
namespace GlobalTheory.ArcNormal
end GlobalTheory.ArcNormal


