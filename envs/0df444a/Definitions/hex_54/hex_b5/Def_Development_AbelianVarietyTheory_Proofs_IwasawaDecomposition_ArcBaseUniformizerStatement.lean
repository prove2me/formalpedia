-- Prove2me | Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcBaseUniformizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcBaseUniformizerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:37:46.157542+00:00
-- url     : https://prove2.me/theorems/54b5bd69-c63b-593e-9923-d7b6670f0692
-- title:
--   Arc Base Uniformizer Statement
-- statement:
--   Definitions and structural lemmas for Arc Base Uniformizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcBaseUniformizerStatement.lean

import Mathlib
import Definitions.hex_d6.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcBaseUniformizer
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_47.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPAdicArcBase
import Definitions.hex_6f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowerSeriesArcAbelianLocus
import Definitions.hex_9b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CompactifiedModuliPartOne
import Definitions.hex_37.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationData
import Definitions.hex_a9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_AdmissibleBasePowerSeriesSpanX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef


