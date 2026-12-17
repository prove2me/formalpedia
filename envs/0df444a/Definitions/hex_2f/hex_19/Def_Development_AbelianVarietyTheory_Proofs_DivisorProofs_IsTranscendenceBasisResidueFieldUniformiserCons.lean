-- Prove2me | Definitions.hex_2f.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisResidueFieldUniformiserCons
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisResidueFieldUniformiserCons
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:00:54.692014+00:00
-- url     : https://prove2.me/theorems/2f198702-cd3f-50ff-acff-54bddd636d0d
-- title:
--   Is Transcendence Basis Residue Field Uniformiser Cons
-- statement:
--   Definitions and structural lemmas for Is Transcendence Basis Residue Field Uniformiser Cons, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTranscendenceBasisResidueFieldUniformiserCons.lean

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisUniformiserConsResidualLifts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FieldPair.ResidueTrBasis
open IsLocalRing
end GlobalTheory.FieldPair.ResidueTrBasis


