-- Prove2me | solution 1 for Nikodym.LowerBound.lineRes_eq_zero_of_jets_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:04:06.309993+00:00
-- url     : https://prove2.me/submissions/ebf4d855-e156-410c-bc97-3afc3865e08c

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Theorems.hex_81.hex_cb.Thm_Nikodym_LowerBound_lineRes_eq_zero_of_jets
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → F)
    {I : Ideal (MvPolynomial (Fin d) K)} (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) (r : ℕ)
    {g : MvPolynomial (Fin d) K}
    (hdeg : g ∈ restrictTotalDegree (Fin d) K (r * (Fintype.card F - 1) - 1))
    (hr : 1 ≤ r * (Fintype.card F - 1))
    (hg : ∀ a : F, a ≠ 0 → g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    lineRes (liftPt b) (liftPt v) g = 0 :=
  lineRes_eq_zero_of_jets b v hI r (mem_restrictTotalDegree_iff.mp hdeg) hr hg
end Nikodym.LowerBound
