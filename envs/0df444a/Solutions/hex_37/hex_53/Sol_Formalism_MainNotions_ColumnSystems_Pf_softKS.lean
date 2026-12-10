-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.softKS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:48:24.925525+00:00
-- url     : https://prove2.me/submissions/1c91a997-f9e1-4a70-b60b-665f15e3a183

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
import Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
import Theorems.hex_8e.hex_0f.Thm_Formalism_MainNotions_ColumnSystems_Pf_normal_weight_vector_zero_eq_zero
import Theorems.hex_32.hex_ec.Thm_Formalism_MainNotions_ColumnSystems_Pf_normal_weight_covector_zero
import Theorems.hex_c6.hex_be.Thm_Formalism_MainNotions_ColumnSystems_Pf_wh_powX
import Theorems.hex_3b.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_two_le_pd
import Theorems.hex_57.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_kS_pol
import Theorems.hex_ee.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_kS_inA
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_97.hex_56.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_of_exact
import Theorems.hex_85.hex_dd.Thm_Formalism_MainNotions_ColumnSystems_Pf_X_int
import Theorems.hex_4e.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_mem_Pol
import Theorems.hex_a0.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_key3One_S
import Theorems.hex_b6.hex_ea.Thm_Formalism_MainNotions_ColumnSystems_Pf_key3Ord
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_bb.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_iff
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
theorem _root_.solution (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) :
    SoftOK S.w (kSkey O X j i) 1 (sgKS O X j i) (dgKS X j i) where
  fac := by
    refine IsFac.of_exact (e := X.p ^ (segDists X.TT j).get i - 1)
      (r := ∑ c : Fin X.m, MvPolynomial.X ((topStart X j, true), c.succ) ^ (X.p ^ (segDists X.TT j).get i) *
        MvPolynomial.X ((topOdd X j i, false), c.succ)) (kS_inA j i)
      (fun g hg => (key3Ord X O S hS hD j i g hg).1) (two_le_pd hD j i) ?_ ?_ ?_
    · exact (mem_intSub O _).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_int _) _) (X_int _))
    · exact (mem_intSub O _).1 (Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_int _) _) (X_int _))
    · rw [key3One_S, pow_one]; rfl
  sgHom := ndHom_iff.2 (by
    have := wh_powX (K := KK O) (wN X) ((topStart X j, true), 0) ((topOdd X j i, false), 0)
      (X.p ^ (segDists X.TT j).get i)
    rwa [normal_weight_vector_zero_eq_zero, normal_weight_covector_zero, mul_zero, zero_add] at this)
  liftPol := identity_lift_mem_Pol _ (kS_pol j i)
  sgPol := mem_Pol_iff.2 fun l => wh_powX (wL X l) _ _ _
end Formalism.MainNotions.ColumnSystems.Pf
