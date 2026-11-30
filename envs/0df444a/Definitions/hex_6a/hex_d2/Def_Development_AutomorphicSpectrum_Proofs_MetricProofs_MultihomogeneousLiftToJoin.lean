-- Prove2me | Definitions.hex_6a.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_MultihomogeneousLiftToJoin
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:14.684332+00:00
-- url     : https://prove2.me/theorems/6ad294fb-3602-521a-8c45-24ddc3712ce3
-- title:
--   Multihomogeneous Lift To Join
-- statement:
--   Definitions and structural lemmas for Multihomogeneous Lift To Join, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MultihomogeneousLiftToJoin.lean

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_02.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjoinCoordsArithVar
import Definitions.hex_be.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularValuesInAdjoinedField
import Definitions.hex_58.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StandardSmoothChartOfNonzero
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HomogeneousFormNonvanishingPoint
import Theorems.hex_c3.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_aeval_segForm
import Theorems.hex_db.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_segForm_multiHomog
import Theorems.hex_e0.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_SncRes_SegreForm_aeval_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.Ar.Giv
section Top
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.SegreChart (segForm aeval_segForm segForm_multiHomog)
open GlobalTheory.CompanionTheory.Ar.SncRes.SegreForm (aeval_const_mul)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
end Top
end GlobalTheory.CompanionTheory.Ar.Giv


