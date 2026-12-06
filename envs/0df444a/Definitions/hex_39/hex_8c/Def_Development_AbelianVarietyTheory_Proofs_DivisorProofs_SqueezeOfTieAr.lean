-- Prove2me | Definitions.hex_39.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqueezeOfTieAr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqueezeOfTieAr
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:21:10.16197+00:00
-- url     : https://prove2.me/theorems/398cfeb1-50bd-5c2a-93a9-c5aca92c9191
-- title:
--   Squeeze Of Tie Ar
-- statement:
--   Definitions and structural lemmas for Squeeze Of Tie Ar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SqueezeOfTieAr.lean

import Mathlib
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Definitions.hex_55.hex_06.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolHomog_f929d41cd7910941
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_51.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLowerHeightStatement
import Definitions.hex_c1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionUpperDenseSmallStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.Mean4 GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
end GlobalTheory.Mean4O


