-- Prove2me | Definitions.hex_84.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOn
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsExphOn
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:13:27.300996+00:00
-- url     : https://prove2.me/theorems/847d3b87-d9da-5b26-ba7f-e1a5f03e4ef8
-- title:
--   Exists Is Exph On
-- statement:
--   Definitions and structural lemmas for Exists Is Exph On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsExphOn.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_dc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocMapOfMem
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixSmoothInvertible
import Definitions.hex_69.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IteratedDerivChartTrans
import Definitions.hex_63.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticFormPositiveNearCompactStatement
import Definitions.hex_19.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothMapStaysInChartTargetStatement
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
noncomputable section
namespace GlobalTheory.ChernReg.ExphLoc
end GlobalTheory.ChernReg.ExphLoc


