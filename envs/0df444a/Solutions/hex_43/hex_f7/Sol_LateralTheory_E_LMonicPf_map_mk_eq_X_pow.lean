-- Prove2me | solution 1 for LateralTheory.E.LMonicPf.map_mk_eq_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:07.689353+00:00
-- url     : https://prove2.me/submissions/0eef63b3-8768-404e-8306-68b28bc8cd1c

import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Definitions.hex_d4.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LMonicPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LMonicPf
namespace LateralTheory.E.LMonicPf
theorem _root_.solution {A : Type} [CommRing A] (I : Ideal A) (p : A[X]) (hp : p.Monic)
    (h : ∀ i ≠ p.natDegree, p.coeff i ∈ I) :
    p.map (Ideal.Quotient.mk I) = X ^ p.natDegree := by
  ext i
  rw [coeff_map, coeff_X_pow]
  split_ifs with hi
  · subst hi; rw [hp.coeff_natDegree, map_one]
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i hi)
end LateralTheory.E.LMonicPf
