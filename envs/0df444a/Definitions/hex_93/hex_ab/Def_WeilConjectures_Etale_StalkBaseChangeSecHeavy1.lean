-- Prove2me | Definitions.hex_93.hex_ab.Def_WeilConjectures_Etale_StalkBaseChangeSecHeavy1
-- name    : WeilConjectures_Etale_StalkBaseChangeSecHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:23.964603+00:00
-- url     : https://prove2.me/theorems/93ab5c1d-87c1-58ea-82e6-8b1e958a8e1b
-- title:
--   The two sections over the base change square agree
-- statement:
--   The two composite maps from the final étale object of $Y'\times_{X'}\operatorname{Spec}\mathcal O^{sh}_{s'}$ to the base change of a neighbourhood of $gs'$, one through `bfp` and the base change of étale objects, the other through `tY` and `phiY`, agree (`sections_eq`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** This statement carries a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_be.hex_4d.Thm_WeilConjectures_Etale_ShStalk_topEt_hom_ext
import Definitions.hex_86.hex_ad.Def_WeilConjectures_Etale_StalkBaseChangeSec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The two sections over the base change square agree -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe w u

open ProLim CohPb

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f']
  [QuasiSeparated f'] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

set_option maxHeartbeats 400000 in

lemma sections_eq (j : I₀ (s' ≫ g)) (k : I₀ s')
    (b : (J₀ s').obj k ⟶ (bcN g s').obj ((J₀ (s' ≫ g)).obj j)) :
    gamma (c := cY s' f') (psh s' f') (hpY s' f') k ≫
        (smallEtaleBaseChange (psh s' f')).map (bfp f' s' b ≫ (bcTau h).app ((D₀ (s' ≫ g)).obj j)) ≫
          (bcComp (psh s' f') g').inv.app ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j)) =
      (tY h s' ≫ (smallEtaleBaseChange (phiY h s')).map
          (gamma (c := cY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) j) ≫
        (bcComp (phiY h s') (psh (s' ≫ g) f)).inv.app
            ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j))) ≫
          eqToHom (by rw [phiY_psh]) := by
  have : IsAffine ((J₀ (s' ≫ g)).obj j).1.left := ((incl (s' ≫ g)).obj j).2
  have : IsAffine ((J₀ s').obj k).1.left := ((incl s').obj k).2
  apply WeilConjectures.Etale.ShStalk.topEt_hom_ext (psh s' f' ≫ g') f
  rw [comp_bc_inv_left_fst_assoc, gamma_left_fst'_assoc, bcTau_comp_left_fst_fst]
  erw [bfp_left_fst_assoc f' s' b]
  rw [cY_π_fst_assoc, cD_π_app, MorphismProperty.Comma.comp_left, Category.assoc]
  rw [eqToHom_bc_left_fst_assoc (phiY_psh h s')]
  rw [comp_bc_inv_left_fst_assoc (phiY h s') (psh (s' ≫ g) f)
    ((smallEtaleBaseChange f).obj ((D₀ (s' ≫ g)).obj j)) (tY h s')
    (gamma (c := cY (s' ≫ g) f) (psh (s' ≫ g) f) (hpY (s' ≫ g) f) j)]
  rw [tY_left_fst'_assoc]
  rw [gammaY_left_fst_assoc f (s' ≫ g) j, cY_π_fst f (s' ≫ g) j, phiY_snd_assoc, cD_π_app, psi_sig g s' _ _ b]
  rfl

end WeilConjectures.Etale.ShStalk


