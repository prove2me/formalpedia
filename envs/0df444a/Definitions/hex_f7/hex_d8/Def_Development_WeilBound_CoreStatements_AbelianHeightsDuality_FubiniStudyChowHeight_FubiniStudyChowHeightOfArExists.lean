-- Prove2me | Definitions.hex_f7.hex_d8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:07:55.027916+00:00
-- url     : https://prove2.me/theorems/f7d8385f-e434-5843-bbb1-c8d8304b6d82
-- title:
--   Fubini Study Chow Height Of Ar Exists
-- statement:
--   Definitions and structural lemmas for Fubini Study Chow Height Of Ar Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/FubiniStudyChowHeight/FubiniStudyChowHeightOfArExists.lean

import Mathlib
import Definitions.hex_86.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FubiniStudyChowHeight_a61d9f133da7044d
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_6f.hex_25.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowFormHeightOfArch
import Definitions.hex_e6.hex_41.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralOfLintegral
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ProjSpace ChowFormHeightComparison₂.CF
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FubiniStudyChowHeightFormula₂.Fs
variable (R : Type) [CommRing R] (N : ℕ)
end FubiniStudyChowHeightFormula₂.Fs


