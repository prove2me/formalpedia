-- Prove2me | Definitions.hex_a1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidificationMatchingFramesTorsionFramesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidificationMatchingFramesTorsionFramesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:49:05.81221+00:00
-- url     : https://prove2.me/theorems/a1d8e868-10fb-5e6c-b4c1-70f10ac894a0
-- title:
--   Exists Rigidification Matching Frames Torsion Frames Statement
-- statement:
--   Definitions and structural lemmas for Exists Rigidification Matching Frames Torsion Frames Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRigidificationMatchingFramesTorsionFramesStatement.lean

import Mathlib
import Definitions.hex_04.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidificationMatchingFramesTorsionFrames
import Mathlib
import Definitions.hex_3f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStalkZeta
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_7a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TxFrameTranslate
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep


