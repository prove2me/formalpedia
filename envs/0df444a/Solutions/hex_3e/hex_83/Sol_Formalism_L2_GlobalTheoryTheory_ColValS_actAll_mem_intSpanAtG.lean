-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.actAll_mem_intSpanAtG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:48:39.881061+00:00
-- url     : https://prove2.me/submissions/64b9fee2-b15d-4d41-a4f7-9cf5c4ca6e8e

import Definitions.hex_d0.hex_ad.Def_Formalism_LocalToGlobal_GlobalTheory_ElemZeroZeroMulApply
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_6b.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_ActAllMemIntSpanAtG
import Theorems.hex_99.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_zpow_mem_intW
import Theorems.hex_d4.hex_d0.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_wO_stable
import Theorems.hex_8b.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_subAll_rename
import Theorems.hex_4a.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_ten_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.BasicNotions Formalism.GradedWeylDivisibility
variable {LL : Type} [Field LL] (Pl : Rows.Places LL) {Tau : Type} [Fintype Tau] (w : Pl.Pl) {n : ℕ}
  (lam : Tau → DomWeight n)
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution (k : Tau → Matrix (Fin n) (Fin n) (intW Pl w))
    (hk : ∀ τ, IsUnit (k τ).det) {p : MvPolynomial (Tau × Fin n × Fin n) LL}
    (hp : p ∈ Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam) :
    Formalism.MainNotions.flipTwoThree.actAll lam (fun τ => (k τ).map (intW Pl w).subtype) p ∈ Formalism.MainNotions.flipTwoThree.IntSpanAtG Pl w lam := by
  induction hp using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r, f, hr, hf, rfl⟩ := hx
    have hT : Formalism.MainNotions.flipTwoThree.ten (fun τ => rowAct LL (((k τ).map (intW Pl w).subtype).transpose)
        (MvPolynomial.map (Int.castRingHom LL) (f τ))) ∈ isO Pl w lam := by
      apply ten_mem
      intro τ
      rw [← Matrix.transpose_map]
      refine wO_stable (intW Pl w) _ (k τ).transpose (by rw [Matrix.det_transpose]; exact hk τ) ?_
      unfold wO
      exact Submodule.subset_span ⟨f τ, hf τ, rfl⟩
    have hc : (∏ τ, ((k τ).map (intW Pl w).subtype).det ^ (lam τ).detShift) ∈ intW Pl w := by
      refine prod_mem (fun τ _ => ?_)
      obtain ⟨u, hu⟩ := hk τ
      have hd : ((k τ).map (intW Pl w).subtype).det = (((k τ).det : intW Pl w) : LL) :=
        (RingHom.map_det (intW Pl w).subtype (k τ)).symm
      rw [hd, ← hu]
      first
        | exact zpow_mem_intW Pl w u _
        | exact pow_mem (u : intW Pl w).2 _
    have e : Formalism.MainNotions.flipTwoThree.actAll lam (fun τ => (k τ).map (intW Pl w).subtype)
        (r • Formalism.MainNotions.flipTwoThree.ten (fun τ => MvPolynomial.map (Int.castRingHom LL) (f τ))) =
        (∏ τ, ((k τ).map (intW Pl w).subtype).det ^ (lam τ).detShift) • r •
          Formalism.MainNotions.flipTwoThree.ten (fun τ => rowAct LL (((k τ).map (intW Pl w).subtype).transpose)
            (MvPolynomial.map (Int.castRingHom LL) (f τ))) := by
      unfold Formalism.MainNotions.flipTwoThree.actAll
      congr 1
      rw [map_smul]
      congr 1
      show subAll (fun τ => (k τ).map (intW Pl w).subtype) (Formalism.MainNotions.flipTwoThree.ten _) = _
      unfold Formalism.MainNotions.flipTwoThree.ten
      rw [map_prod]
      refine Finset.prod_congr rfl (fun τ _ => ?_)
      exact subAll_rename _ τ _
    rw [e]
    exact (isO Pl w lam).smul_mem ⟨_, hc⟩ ((isO Pl w lam).smul_mem ⟨r, hr⟩ hT)
  | zero =>
    unfold Formalism.MainNotions.flipTwoThree.actAll
    rw [map_zero, smul_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    unfold Formalism.MainNotions.flipTwoThree.actAll at hx hy ⊢
    rw [map_add, smul_add]
    exact add_mem hx hy
  | neg x _ hx =>
    unfold Formalism.MainNotions.flipTwoThree.actAll at hx ⊢
    rw [map_neg, smul_neg]
    exact neg_mem hx
end Formalism.L2.GlobalTheoryTheory.ColValS
