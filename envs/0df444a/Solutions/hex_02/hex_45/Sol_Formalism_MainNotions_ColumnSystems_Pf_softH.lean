-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.softH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T11:18:35.383192+00:00
-- url     : https://prove2.me/submissions/25d77252-3a2c-4152-9b6c-14b32d0f026d

import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Definitions.hex_00.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopKeyFormSelfSoft
import Theorems.hex_24.hex_85.Thm_Formalism_MainNotions_ColumnSystems_Pf_softOK_hTop
import Theorems.hex_27.hex_bf.Thm_Formalism_MainNotions_ColumnSystems_Pf_EhatT_int
import Theorems.hex_52.hex_77.Thm_Formalism_MainNotions_ColumnSystems_Pf_EhatT_wh
import Theorems.hex_bf.hex_6d.Thm_Formalism_MainNotions_ColumnSystems_Pf_hpow_congr
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_5b.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_congr_sg
import Theorems.hex_1a.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_pow
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_ColumnSystems_Pf_SoftOK_pow
import Theorems.hex_ef.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_pow
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_bb.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_iff
import Theorems.hex_9d.hex_60.Thm_Formalism_MainNotions_ColumnSystems_Pf_wN_pair
import Theorems.hex_85.hex_72.Thm_Formalism_MainNotions_LemmaBAlt_mem_intSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (x : X.TT) (e : ℕ) :
    SoftOK S.w (hTop O X x ^ (X.p ^ e)) (X.p ^ e) (EhatT O X x (X.p ^ e)) (fun l => X.p ^ e * dgH x l) where
  fac := by
    have := ((softOK_hTop S.w x).pow (X.p ^ e)).fac
    rw [mul_one] at this
    exact this.congr_sg (hpow_congr S hS x e) ((mem_intSub O _).1 (EhatT_int x _))
  sgHom := ndHom_iff.2 (by
    have := EhatT_wh (O := O) (wN X) 1 x (X.p ^ e) (wN_pair x)
    rwa [mul_one] at this)
  liftPol := ((softOK_hTop S.w x).pow (X.p ^ e)).liftPol
  sgPol := mem_Pol_iff.2 fun l => EhatT_wh (wL X l) _ x _ fun _ => rfl
end Formalism.MainNotions.ColumnSystems.Pf
