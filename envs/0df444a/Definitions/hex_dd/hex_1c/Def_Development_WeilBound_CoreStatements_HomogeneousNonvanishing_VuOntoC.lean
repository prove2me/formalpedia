-- Prove2me | Definitions.hex_dd.hex_1c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoC
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:19:39.512315+00:00
-- url     : https://prove2.me/theorems/dd1cb5c6-d849-564d-9619-f8c6f6b712ed
-- title:
--   Vu Onto C
-- statement:
--   Definitions and structural lemmas for Vu Onto C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/VuOntoC.lean

import Definitions.hex_e1.hex_0a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoA
import Definitions.hex_57.hex_3e.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_VuOntoB
import Definitions.hex_29.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SerreHolomorphicSectionsHolds
import Definitions.hex_16.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToroidalFlagSmoothProjectiveStatement
import Definitions.hex_25.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexSectionFiniteCombinationStatement
import Definitions.hex_40.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicExtensionSectionReadingStatement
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
open GlobalTheory.CxPts
end PositivityTheory.UnitarySelfGeneration.VuOnto


