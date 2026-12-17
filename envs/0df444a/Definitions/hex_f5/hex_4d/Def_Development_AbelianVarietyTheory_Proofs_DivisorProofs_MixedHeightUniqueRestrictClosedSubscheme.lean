-- Prove2me | Definitions.hex_f5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightUniqueRestrictClosedSubscheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedHeightUniqueRestrictClosedSubscheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:59:19.210507+00:00
-- url     : https://prove2.me/theorems/f54d9c40-57b3-5316-9470-42e146ee33fd
-- title:
--   Mixed Height Unique Restrict Closed Subscheme
-- statement:
--   Definitions and structural lemmas for Mixed Height Unique Restrict Closed Subscheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedHeightUniqueRestrictClosedSubscheme.lean

import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_f1.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPointClosureDimBasicProjArithAmbientStatement
import Definitions.hex_64.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoheightOneIffPointClosureDimProjArithStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option autoImplicit false
namespace GlobalTheory.MixHt.Uniq
variable {k : Type} [CommRing k]
end GlobalTheory.MixHt.Uniq


