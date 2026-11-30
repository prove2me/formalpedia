-- Prove2me | Definitions.hex_80.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArIntConj
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_ArIntConj
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:43:10.760564+00:00
-- url     : https://prove2.me/theorems/80b8d562-3369-4a24-a503-feafa15c4930
-- title:
--   Ar Int Conj
-- statement:
--   Definitions and structural lemmas for Ar Int Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ArIntConj.lean

import Mathlib
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_98.hex_b3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CArint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
namespace GlobalTheory.CompanionTheory.Ar.Cmp
end GlobalTheory.CompanionTheory.Ar.Cmp


