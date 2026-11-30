-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_padicValNat_minkM__649f826588d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:58:37.961084+00:00
-- url     : https://prove2.me/submissions/8c95e0bc-7487-41e0-a1c5-82a450cdaf94

import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_57.hex_ac.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_MinkowskiNumberDvdFactorial
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_3a.hex_fd.Thm_Formalism_BasicNotions_minkowskiExp_eq_sum
import Theorems.hex_6e.hex_2c.Thm_Formalism_BasicNotions_padicValNat_minkM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open Formalism.HermitianLatticeCounting.S6 (minkowskiM minkowskiExp)
namespace Formalism.BasicNotions
theorem _root_.solution (n p K : ℕ) (hp : p.Prime) (hK : n + 1 ≤ K) :
    padicValNat p (minkM n) = ∑ i ∈ Finset.range K, n / (p ^ i * (p - 1)) :=
  (padicValNat_minkM n p hp).trans (minkowskiExp_eq_sum hp.two_le hK)
end Formalism.BasicNotions
