-- Prove2me | solution 1 for LateralTheory.E.ZCovPf.D_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:29.9114+00:00
-- url     : https://prove2.me/submissions/cbaef5ad-c9ad-4e70-9fe4-a575db9b6ee8

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_4d.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_ZCovPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
open LateralTheory LateralTheory.E LateralTheory.E.ZCovPf
set_option linter.style.haveILetI false
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.E.ZCovPf
theorem _root_.solution (i : Fin 2) : IsAffineOpen (D i) :=
  Proj.isAffineOpen_basicOpen _ _ (f_deg := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (MvPolynomial.isHomogeneous_X ℤ i)) (hm := Nat.one_pos)
end LateralTheory.E.ZCovPf
