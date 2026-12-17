-- Prove2me | Definitions.hex_bc.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleModelCommutes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:04:49.075689+00:00
-- url     : https://prove2.me/theorems/bca715b6-8e5e-57b3-bddf-87cdcecb9996
-- title:
--   Admissible Model Commutes
-- statement:
--   Definitions and structural lemmas for Admissible Model Commutes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdmissibleModelCommutes.lean

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsVResEqZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
namespace GlobalTheory.VertCommAdm
end GlobalTheory.VertCommAdm


