-- Prove2me | Definitions.hex_2d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemiabelianActionPullbackWeight
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SemiabelianActionPullbackWeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:20.821919+00:00
-- url     : https://prove2.me/theorems/2d62a502-6e0a-58a6-8b74-6737879f7272
-- title:
--   Semiabelian Action Pullback Weight
-- statement:
--   Definitions and structural lemmas for Semiabelian Action Pullback Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SemiabelianActionPullbackWeight.lean

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisBaseChange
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
namespace GlobalTheory.IntegralEigFrame
open Matrix
section Lie
variable {R K O : Type} [CommRing R] [CommRing K] [CommRing O]
end Lie
end GlobalTheory.IntegralEigFrame


