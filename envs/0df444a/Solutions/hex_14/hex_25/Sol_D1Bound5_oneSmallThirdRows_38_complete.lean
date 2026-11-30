-- Prove2me | solution 1 for D1Bound5.oneSmallThirdRows_38_complete
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-24T00:25:47.463371+00:00
-- url     : https://prove2.me/submissions/ce3d98bc-3d20-4dcb-b9b6-0754fb0b30e8

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Definitions.hex_ae.hex_c7.Def_D1Bound5_Coordinates_Definitions
import Definitions.hex_01.hex_93.Def_D1Bound5_OneSmallRows_Definitions
import Definitions.hex_2c.hex_cc.Def_D1Bound5_OneSmallThirdData_Definitions_002
import Definitions.hex_80.hex_b8.Def_D1Bound5_PairExtensionCore_Definitions
import Theorems.hex_16.hex_b4.Thm_D1Bound5_oneSmallThirds_38_complete

section
namespace D1Bound5
open QuadInt



























































































theorem _root_.solution :
    OneSmallThirdRowProperty oneSmallPairA_38 oneSmallPairB_38 := by
  intro s hbound horder ha hb hpair
  have hm := oneSmallThirds_38_complete s hbound horder ha hb hpair
  simp only [oneSmallThirds_38, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Or.inr ⟨1281, by unfold OneSmallRowMembership; decide +kernel⟩
  · exact Or.inr ⟨2561, by unfold OneSmallRowMembership; decide +kernel⟩



end D1Bound5
end
