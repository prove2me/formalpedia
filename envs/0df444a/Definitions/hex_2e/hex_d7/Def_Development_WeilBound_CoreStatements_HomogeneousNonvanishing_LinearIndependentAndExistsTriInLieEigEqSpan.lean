-- Prove2me | Definitions.hex_2e.hex_d7.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LinearIndependentAndExistsTriInLieEigEqSpan
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LinearIndependentAndExistsTriInLieEigEqSpan
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T18:18:31.789349+00:00
-- url     : https://prove2.me/theorems/2ed7d8d4-fe7a-51e7-84a7-e89fd51e54cf
-- title:
--   Linear Independent And Exists Tri In Lie Eig Eq Span
-- statement:
--   Definitions and structural lemmas for Linear Independent And Exists Tri In Lie Eig Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/LinearIndependentAndExistsTriInLieEigEqSpan.lean

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_53.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecFracExt
import Definitions.hex_65.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameFinalStatement
import Definitions.hex_6e.hex_38.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramePointAbelianMapCompatStatement
import Definitions.hex_e0.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrPullbackSemiabelianStatement
import Definitions.hex_da.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorLieModelLiftStatement
import Definitions.hex_bc.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLieModelCompleteDvrStatement
import Definitions.hex_8c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelEigenFrameStatement
import Definitions.hex_fb.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianMapLieModelLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.LieBasis
open Limits
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.LieBasis
section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end


