-- Prove2me | Definitions.hex_7c.hex_45.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbelianFactorTightFieldActionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbelianFactorTightFieldActionStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-02T18:33:22.993551+00:00
-- url     : https://prove2.me/theorems/7c452ffa-e86c-5058-a94f-745eef3cd0cf
-- title:
--   Abelian Factor Tight Field Action Statement
-- statement:
--   Definitions and structural lemmas for Abelian Factor Tight Field Action Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/AbelianFactorTightFieldActionStatement.lean

import Mathlib
import Definitions.hex_fd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AbelianFactorTightFieldAction
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_42.hex_3f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsFinFlatSub
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory


