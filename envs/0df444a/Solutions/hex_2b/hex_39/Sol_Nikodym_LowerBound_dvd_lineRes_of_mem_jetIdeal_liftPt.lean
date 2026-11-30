-- Prove2me | solution 1 for Nikodym.LowerBound.dvd_lineRes_of_mem_jetIdeal_liftPt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:53:52.012618+00:00
-- url     : https://prove2.me/submissions/2e9853ff-7f0e-4d0b-8c14-63bf3fb53050

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Theorems.hex_f3.hex_b9.Thm_Nikodym_LowerBound_dvd_lineRes_of_mem_jetIdeal
import Theorems.hex_d8.hex_03.Thm_Nikodym_LowerBound_liftPt_add
import Theorems.hex_36.hex_ea.Thm_Nikodym_LowerBound_liftPt_smul


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution (b v : Fin d → F) (a : F)
    {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : I ≤ lineIdeal (liftPt b) (liftPt v)) {g : MvPolynomial (Fin d) K} (r : ℕ)
    (hg : g ∈ jetIdeal I (liftPt (b + a • v)) r) :
    (Polynomial.X - Polynomial.C (algebraMap F K a)) ^ r ∣
      lineRes (liftPt b) (liftPt v) g := by
  have hg' : g ∈ jetIdeal I (liftPt b + algebraMap F K a • liftPt v) r := by
    rwa [← liftPt_smul K, ← liftPt_add K]
  exact dvd_lineRes_of_mem_jetIdeal (liftPt b) (liftPt v) (algebraMap F K a) hI r hg'
end Nikodym.LowerBound
