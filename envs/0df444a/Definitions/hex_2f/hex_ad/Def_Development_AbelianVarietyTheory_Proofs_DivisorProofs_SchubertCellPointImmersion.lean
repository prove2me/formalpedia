-- Prove2me | Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:48:03.198576+00:00
-- url     : https://prove2.me/theorems/2fad0166-4884-5faf-a0d4-369f1d4bd8da
-- title:
--   Schubert Cell Point Immersion
-- statement:
--   Definitions and structural lemmas for Schubert Cell Point Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchubertCellPointImmersion.lean

import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory.ProjSpace
namespace GlobalTheory.FlagZ
variable {N : ℕ} {A : Type} [CommRing A]
variable {ι κ : Type} (a : κ → ι) (l : κ → Fin (N + 1))
end GlobalTheory.FlagZ


