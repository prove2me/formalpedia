-- Prove2me | Definitions.hex_dd.hex_b6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_FubiniStudyChowHeightFormula
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_FubiniStudyChowHeightFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:49:12.9173+00:00
-- url     : https://prove2.me/theorems/ddb6bda3-3e08-5589-ad85-9344cfaaf82d
-- title:
--   Fubini Study Chow Height Formula
-- statement:
--   Definitions and structural lemmas for Fubini Study Chow Height Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/FubiniStudyChowHeightFormula.lean

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_f7.hex_d8.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_FubiniStudyChowHeight_FubiniStudyChowHeightOfArExists
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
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
end
end


