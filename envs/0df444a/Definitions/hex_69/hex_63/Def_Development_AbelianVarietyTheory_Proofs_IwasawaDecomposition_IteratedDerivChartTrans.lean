-- Prove2me | Definitions.hex_69.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivChartTrans
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivChartTrans
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:51:19.279877+00:00
-- url     : https://prove2.me/theorems/6963e96a-2fe2-597c-acd0-f26e1dc9f72f
-- title:
--   Iterated Deriv Chart Trans
-- statement:
--   Definitions and structural lemmas for Iterated Deriv Chart Trans, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IteratedDerivChartTrans.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_00.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivCompEqJet
import Definitions.hex_81.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertibleStatement
import Definitions.hex_09.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixChangeOfCoordinatesStatement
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
set_option autoImplicit false
namespace GlobalTheory.ChernReg.ExphOn
end GlobalTheory.ChernReg.ExphOn


