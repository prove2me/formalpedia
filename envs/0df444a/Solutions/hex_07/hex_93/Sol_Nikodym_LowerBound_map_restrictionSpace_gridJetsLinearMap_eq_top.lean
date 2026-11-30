-- Prove2me | solution 1 for Nikodym.LowerBound.map_restrictionSpace_gridJetsLinearMap_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:23:16.175028+00:00
-- url     : https://prove2.me/submissions/c47f1270-62b0-4239-bddf-ff93ccecd5ca

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Theorems.hex_23.hex_59.Thm_Nikodym_LowerBound_gridJets_restriction_surjective

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
variable (F)
namespace Nikodym.LowerBound
theorem _root_.solution :
    (restrictionSpace I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1))).map
      (gridJetsLinearMap (F := F) I r) = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  obtain ⟨v, hv, rfl⟩ := gridJets_restriction_surjective I r w
  exact Submodule.mem_map_of_mem hv
end Nikodym.LowerBound
