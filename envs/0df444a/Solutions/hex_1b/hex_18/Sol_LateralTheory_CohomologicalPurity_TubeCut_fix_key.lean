-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.fix_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T07:39:53.478997+00:00
-- url     : https://prove2.me/submissions/3ef40889-21a8-400f-bcae-f64b61a87f97

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
import Theorems.hex_8e.hex_9b.Thm_LateralTheory_CohomologicalPurity_TubeCut_etale_double_inl_sigma_inl_eq_inl
import Theorems.hex_ab.hex_29.Thm_LateralTheory_CohomologicalPurity_TubeCut_etale_double_inr_sigma_inl_eq_retraction_jj_inr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {P' P : Arrow Spc} (φ : P' ⟶ P)
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (q : ℕ) :
    (chains (ZMod q)).map (sig φ ≫ dbl.inl (QQ φ)) ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ))) =
      cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ))) := by
  have h := (chains (ZMod q)).map_isPushout (IsPushout.of_hasPushout (QQ φ).hom (QQ φ).hom)
  apply h.hom_ext
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ))))
      ((chains (ZMod q)).map_comp (dbl.inl (QQ φ)) (sig φ ≫ dbl.inl (QQ φ))).symm).trans
      (congrArg (fun f => (chains (ZMod q)).map f ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ)))) (etale_double_inl_sigma_inl_eq_inl φ)))
  · have c0 : (chains (ZMod q)).map (dbl.inr (QQ φ)) ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ))) = 0 :=
      cokernel.condition _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ))))
      ((chains (ZMod q)).map_comp (dbl.inr (QQ φ)) (sig φ ≫ dbl.inl (QQ φ))).symm).trans
      ((congrArg (fun f => (chains (ZMod q)).map f ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ)))) (etale_double_inr_sigma_inl_eq_retraction_jj_inr φ)).trans
      ((congrArg (· ≫ cokernel.π ((chains (ZMod q)).map (dbl.inr (QQ φ)))) ((chains (ZMod q)).map_comp (rr φ ≫ jj φ) (dbl.inr (QQ φ)))).trans
      ((Category.assoc _ _ _).trans ((congrArg ((chains (ZMod q)).map (rr φ ≫ jj φ) ≫ ·) c0).trans
      (Limits.comp_zero.trans c0.symm))))))
end LateralTheory.CohomologicalPurity.TubeCut
