-- Prove2me | Definitions.hex_9c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisConjugateGenericBundleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisConjugateGenericBundleIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:38:55.467556+00:00
-- url     : https://prove2.me/theorems/9c4214aa-f500-5506-8ad2-c099e701fa13
-- title:
--   Exists Galois Conjugate Generic Bundle Iso
-- statement:
--   Definitions and structural lemmas for Exists Galois Conjugate Generic Bundle Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisConjugateGenericBundleIso.lean

import Mathlib
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
namespace GlobalTheory.Mum.GenDesc
end GlobalTheory.Mum.GenDesc


