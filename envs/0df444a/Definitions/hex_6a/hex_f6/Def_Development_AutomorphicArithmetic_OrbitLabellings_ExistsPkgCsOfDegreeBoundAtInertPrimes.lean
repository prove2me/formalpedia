-- Prove2me | Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsPkgCsOfDegreeBoundAtInertPrimes
-- name    : Development_AutomorphicArithmetic_OrbitLabellings_ExistsPkgCsOfDegreeBoundAtInertPrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:23:06.627795+00:00
-- url     : https://prove2.me/theorems/6af643d2-8213-52d7-9120-63898ae8e326
-- title:
--   Exists Pkg Cs Of Degree Bound At Inert Primes
-- statement:
--   Definitions and structural lemmas for Exists Pkg Cs Of Degree Bound At Inert Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/ExistsPkgCsOfDegreeBoundAtInertPrimes.lean

import Mathlib
import Definitions.hex_99.hex_89.Def_Development_AutomorphicArithmetic_OrbitLabellings_RowDefs
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_4e.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMemCFin
import Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFlagS
import Definitions.hex_33.hex_57.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsOrbitLabellingAtInertPrimeOfOddOrder
import Definitions.hex_ab.hex_27.Def_Development_AutomorphicArithmetic_OrbitLabellings_LabelSetGeoOfEvenOfRankOKOfNotDvdDiscr
import Definitions.hex_e8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsCanonGaugeMapFB
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CmHostIdempotentTraceEqOne
import Definitions.hex_ea.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsClosedCompleteFieldOverPlace
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RealPlaceLabellingInertFrobeniusNotConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Classical
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth UpperTheory.G2 NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace UpperTheory.OrbitFamilyRestriction
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
noncomputable def gaT (Dw : Datum H) (a : (E →+* ℂ) × ℕ → ℕ) (τ : E →+* ℂ) : ℕ → ℕ :=
  GlobalTheory.RowAt.gap (Dw.mult τ) fun i => a (τ, i)
end UpperTheory.OrbitFamilyRestriction


