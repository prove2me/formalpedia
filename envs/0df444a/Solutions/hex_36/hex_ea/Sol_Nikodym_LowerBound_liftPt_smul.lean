-- Prove2me | solution 1 for Nikodym.LowerBound.liftPt_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:51:23.557125+00:00
-- url     : https://prove2.me/submissions/ec921190-1b6c-4e2b-8a7e-db69f5675b01

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
namespace Nikodym.LowerBound
theorem _root_.solution (a : F) (v : Fin d → F) :
    liftPt (K := K) (a • v) = algebraMap F K a • liftPt v := by
  ext i
  simp
end Nikodym.LowerBound
