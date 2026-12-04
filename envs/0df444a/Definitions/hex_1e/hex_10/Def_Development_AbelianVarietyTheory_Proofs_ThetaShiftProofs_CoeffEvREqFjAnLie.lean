-- Prove2me | Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffEvREqFjAnLie
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CoeffEvREqFjAnLie
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:30:11.315474+00:00
-- url     : https://prove2.me/theorems/1e10edde-c191-500f-9d48-d19be36e5e2b
-- title:
--   Coeff Ev REq Fj An Lie
-- statement:
--   Definitions and structural lemmas for Coeff Ev REq Fj An Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CoeffEvREqFjAnLie.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_f8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LaurentCoeffSectionValueArcEqFourierJacobi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory.ArcCoeff
namespace GlobalTheory.ArcCoeffAt
end GlobalTheory.ArcCoeffAt


