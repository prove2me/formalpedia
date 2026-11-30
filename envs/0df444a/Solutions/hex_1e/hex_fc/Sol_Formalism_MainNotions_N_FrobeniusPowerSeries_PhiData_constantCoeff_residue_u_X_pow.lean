-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PhiData.constantCoeff_residue_u_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:11.050826+00:00
-- url     : https://prove2.me/submissions/1157472a-e09d-4cdb-a5e9-327c3c27e0a3

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace PhiData
theorem _root_.solution :
    constantCoeff ((P.u * X ^ l).map (IsLocalRing.residue O)) = 0 := by
  have hl : l ≠ 0 := Nat.Prime.ne_zero Fact.out
  simp [map_mul, map_pow, PowerSeries.map_X, hl, zero_pow]
end PhiData
end Formalism.MainNotions.N.FrobeniusPowerSeries
