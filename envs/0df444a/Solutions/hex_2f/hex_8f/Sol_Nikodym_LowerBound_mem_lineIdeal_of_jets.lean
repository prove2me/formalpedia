-- Prove2me | solution 1 for Nikodym.LowerBound.mem_lineIdeal_of_jets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:33:45.257788+00:00
-- url     : https://prove2.me/submissions/49130b15-6803-4cbf-9129-f06be435a8ae

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Theorems.hex_81.hex_cb.Thm_Nikodym_LowerBound_lineRes_eq_zero_of_jets
import Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → F) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ) {g : MvPolynomial (Fin d) K}
    (hdeg : g.totalDegree ≤ r * (Fintype.card F - 1) - 1)
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    g ∈ lineIdeal (liftPt b) (liftPt v) :=
  mem_lineIdeal.mpr (lineRes_eq_zero_of_jets b v hI r hdeg hr hg)
end Nikodym.LowerBound
