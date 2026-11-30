-- Prove2me | Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:32:02.01233+00:00
-- url     : https://prove2.me/theorems/70c37bfb-7ee1-481f-bd8b-0ec2bfd0735f
-- title:
--   Constant Coeff Alg Hom
-- statement:
--   Definitions and structural lemmas for Constant Coeff Alg Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ConstantCoeffAlgHom.lean

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
namespace Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]
def qn (Y Z : PowerSeries O) (n : ℕ) : PowerSeries O :=
  ∑ i ∈ Finset.range n, Y ^ i * Z ^ (n - 1 - i)
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation


