-- Prove2me | Definitions.hex_57.hex_3e.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoB
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoB
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:41:54.612351+00:00
-- url     : https://prove2.me/theorems/573e9aed-2e04-5b11-b68a-62b1a5bf8917
-- title:
--   Vu Onto B
-- statement:
--   Definitions and structural lemmas for Vu Onto B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuOntoB.lean

import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Definitions.hex_ba.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenframeSpecializationUniformBoundStatement
import Definitions.hex_e2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorInvLePowHolomorphicOrbitPeriodBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt DifferentiableLines
noncomputable section
namespace PositivityTheory.UnitarySelfGeneration.VuOnto
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
section ThetaShiftProofs
open Limits GlobalTheory.CxPts Filter Topology GlobalTheory.ShFam GlobalTheory.ShFam.BdArc GlobalTheory.Toroidal MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
end ThetaShiftProofs
open GlobalTheory.CxPts Filter Topology ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
end PositivityTheory.UnitarySelfGeneration.VuOnto


