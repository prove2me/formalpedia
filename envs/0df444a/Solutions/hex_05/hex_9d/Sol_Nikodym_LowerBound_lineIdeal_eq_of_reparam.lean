-- Prove2me | solution 1 for Nikodym.LowerBound.lineIdeal_eq_of_reparam
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:03:29.15438+00:00
-- url     : https://prove2.me/submissions/8612094c-1913-4aa2-932d-7cd958aa160d

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_3d.hex_8d.Thm_Nikodym_LowerBound_lineIdeal_le_lineIdeal_reparam

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (a c : K) (hc : c ≠ 0) :
    lineIdeal (b + a • v) (c • v) = lineIdeal b v := by
  refine le_antisymm ?_ (lineIdeal_le_lineIdeal_reparam b v a c)
  have h1 : (b + a • v) + (-a / c) • (c • v) = b := by
    rw [smul_smul, neg_div, neg_mul, div_mul_cancel₀ _ hc, neg_smul, add_neg_cancel_right]
  have h2 : c⁻¹ • (c • v) = v := by
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have := lineIdeal_le_lineIdeal_reparam (b + a • v) (c • v) (-a / c) c⁻¹
  rwa [h1, h2] at this
end Nikodym.LowerBound
