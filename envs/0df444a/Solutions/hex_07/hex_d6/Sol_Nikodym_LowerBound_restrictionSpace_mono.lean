-- Prove2me | solution 1 for Nikodym.LowerBound.restrictionSpace_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:02:51.824039+00:00
-- url     : https://prove2.me/submissions/85826b7f-1af6-427d-956e-14b3e7d7d7b7

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Theorems.hex_ff.hex_db.Thm_Nikodym_LowerBound_restrictTotalDegree_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {s t : ℕ} (h : s ≤ t) :
    restrictionSpace I s ≤ restrictionSpace I t :=
  Submodule.map_mono (restrictTotalDegree_mono h)
end Nikodym.LowerBound
