-- Prove2me | Definitions.hex_ab.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSnc
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSnc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-09T20:50:04.596079+00:00
-- url     : https://prove2.me/theorems/abccc406-30fe-5d4e-ac4e-10a03b2b8a85
-- title:
--   Nonempty Toroidal Boundary Data Of Snc
-- statement:
--   Definitions and structural lemmas for Nonempty Toroidal Boundary Data Of Snc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NonemptyToroidalBoundaryDataOfSnc.lean

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_61.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromSpecStalkMemZeroLocusIff
import Definitions.hex_2c.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcLogNormBoundedByKaehlerStatement
import Definitions.hex_fa.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjInvariantDivisorNormStatement
import Definitions.hex_4b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleKaehlerFormsStatement
import Definitions.hex_0b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleLieMetricStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ShFam
end GlobalTheory.ShFam


