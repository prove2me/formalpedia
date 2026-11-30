-- Prove2me | solution 1 for N4Code.ClassI_swap36Code
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:33:01.651424+00:00
-- url     : https://prove2.me/submissions/efb297d3-7c2a-4004-9158-dfb2fc03c5af

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_91.hex_18.Thm_N4Code_count_swap36Code_one
import Theorems.hex_e1.hex_1f.Thm_N4Code_count_swap36Code_three
import Theorems.hex_b4.hex_85.Thm_N4Code_count_swap36Code_five
import Theorems.hex_f7.hex_1c.Thm_N4Code_count_swap36Code_six
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : ClassI C) : ClassI (swap36Code C) := by
  unfold ClassI
  rcases h with ⟨hodd1, hpar, htotal⟩
  have htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6 := by
    intro u
    exact types_1356_of_totalCounts C htotal u
  have hc1 : count (swap36Code C) 1 = count C 1 := count_swap36Code_one C htypes
  have hc3 : count (swap36Code C) 3 = count C 6 := count_swap36Code_three C htypes
  have hc5 : count (swap36Code C) 5 = count C 5 := count_swap36Code_five C htypes
  have hc6 : count (swap36Code C) 6 = count C 3 := count_swap36Code_six C htypes
  refine ⟨?_, ?_, ?_⟩
  · simpa [hc1] using hodd1
  · rcases hpar with hEven | hOdd
    · left
      exact ⟨by simpa [hc3] using hEven.2.2, by simpa [hc5] using hEven.2.1, by simpa [hc6] using hEven.1⟩
    · right
      exact ⟨by simpa [hc3] using hOdd.2.2, by simpa [hc5] using hOdd.2.1, by simpa [hc6] using hOdd.1⟩
  · unfold totalCounts
    simp [hc1, hc3, hc5, hc6]
    have htot : count C 1 + count C 3 + count C 5 + count C 6 = n := by
      simp [totalCounts] at htotal
      omega
    omega
end N4Code
