-- Prove2me | solution 1 for LateralTheory.E.LJacPf.LJac_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:47.798161+00:00
-- url     : https://prove2.me/submissions/efc7332a-63ae-4dfd-bfc7-bd3167415490

import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Definitions.hex_8c.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_LJacPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.LJacPf
namespace LateralTheory.E.LJacPf
theorem _root_.solution : LateralTheory.E.HensIdemCut.LJac := by
  intro A _ I hH B _ φ hφ
  letI := φ.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hφ⟩
  have hI : I ≤ Ideal.jacobson ⊥ := hH.jac
  rw [Ideal.jacobson]
  refine le_sInf ?_
  rintro m ⟨-, hm⟩
  rw [Ideal.map_le_iff_le_comap]
  have : (m.comap (algebraMap A B)).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal m
  refine hI.trans ?_
  rw [Ideal.jacobson]
  exact sInf_le ⟨bot_le, this⟩
end LateralTheory.E.LJacPf
