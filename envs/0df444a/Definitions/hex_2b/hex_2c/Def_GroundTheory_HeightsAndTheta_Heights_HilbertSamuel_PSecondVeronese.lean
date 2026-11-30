-- Prove2me | Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:32.854078+00:00
-- url     : https://prove2.me/theorems/2b2c80dc-8d75-5bd9-9db1-62a865cc5828
-- title:
--   PSecond Veronese
-- statement:
--   Definitions and structural lemmas for PSecond Veronese, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSecondVeronese.lean

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Veronese
def polyMap (D : ℕ) : MvPolynomial (Fin (D + 1)) ℤ →+* Fld D :=
  (algebraMap (MvPolynomial (Fin (D + 1)) ℚ) (Fld D)).comp (MvPolynomial.map (Int.castRingHom ℚ))
end Veronese
open Veronese
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


