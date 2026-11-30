-- Prove2me | solution 1 for PeterfalviProblem.primeLineGenerator_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:28.501053+00:00
-- url     : https://prove2.me/submissions/25e14deb-4568-4211-9fa6-710e423dfed4

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Theorems.hex_23.hex_10.Thm_PeterfalviProblem_inl_mem_primeLine_iff

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution : primeLineGenerator p q ∈ primeLine p q :=
  (inl_mem_primeLine_iff p q 1).mpr ⟨1, map_one _⟩
end PeterfalviProblem
