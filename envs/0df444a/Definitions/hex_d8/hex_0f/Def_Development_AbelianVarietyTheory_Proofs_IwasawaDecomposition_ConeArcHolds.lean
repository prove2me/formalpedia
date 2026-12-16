-- Prove2me | Definitions.hex_d8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeArcHolds
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeArcHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:47.709401+00:00
-- url     : https://prove2.me/theorems/d80f1b52-dae7-5f5a-a0bd-307fbb928b51
-- title:
--   Cone Arc Holds
-- statement:
--   Definitions and structural lemmas for Cone Arc Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeArcHolds.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_47.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBase
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowerSeriesArcAbelianLocus
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
import Definitions.hex_07.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPhiDivisorStatement
import Definitions.hex_2d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcIntegralStatement
import Definitions.hex_20.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcAdmissibleBaseStatement
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcBaseUniformizerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.ConeArc
end GlobalTheory.ConeArc


