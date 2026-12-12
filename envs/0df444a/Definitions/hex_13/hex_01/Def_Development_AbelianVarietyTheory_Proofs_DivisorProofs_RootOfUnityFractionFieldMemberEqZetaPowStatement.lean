-- Prove2me | Definitions.hex_13.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfUnityFractionFieldMemberEqZetaPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfUnityFractionFieldMemberEqZetaPowStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:34.109705+00:00
-- url     : https://prove2.me/theorems/1301935a-1a34-5742-9a1f-083b6a4446c8
-- title:
--   Root Of Unity Fraction Field Member Eq Zeta Pow Statement
-- statement:
--   Definitions and structural lemmas for Root Of Unity Fraction Field Member Eq Zeta Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootOfUnityFractionFieldMemberEqZetaPowStatement.lean

import Mathlib
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootOfUnityFractionFieldMemberEqZetaPow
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


