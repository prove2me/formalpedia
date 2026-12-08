-- Prove2me | solution 1 for GlobalTheory.LastOpPf.lastOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:07.744497+00:00
-- url     : https://prove2.me/submissions/70e61ab3-2ffc-44d8-b2be-86a52763c43b

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_e1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawCombinationsOperatorDatum
import Theorems.hex_13.hex_6b.Thm_GlobalTheory_LastOpPf_mxAt_mul_l
import Theorems.hex_97.hex_e7.Thm_GlobalTheory_LastOpPf_mxAt_mul_r
import Theorems.hex_29.hex_be.Thm_GlobalTheory_LastOpPf_mxAt_add
import Theorems.hex_1e.hex_ec.Thm_GlobalTheory_LastOpPf_mxAt_zero
import Theorems.hex_29.hex_46.Thm_GlobalTheory_LastOpPf_combAt_single
import Theorems.hex_af.hex_d1.Thm_GlobalTheory_LastOpPf_mxAt_kapInv
import Theorems.hex_dc.hex_4f.Thm_GlobalTheory_LastOpPf_mxAt_kap
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_LastOpPf_biComb_lastBi
import Theorems.hex_f5.hex_6c.Thm_GlobalTheory_LastOpPf_lastBi_comb
import Theorems.hex_28.hex_0a.Thm_GlobalTheory_LastOpPf_sum_equivFin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_31.hex_a4.Thm_GlobalTheory_MixModel_OrthDec_resS_symm_apply
import Theorems.hex_ca.hex_8d.Thm_GlobalTheory_MixModel_OrthDec_resT_symm_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastOpPf
variable {D : D7}
namespace GlobalTheory.LastOpPf
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.LastOp D := by
  intro D ψ V₀ A L S X T L'' o o'' τ hL hL'' hτ P
  refine ⟨fun e he => ?_, fun d d' hd hd' => ?_⟩
  · refine ⟨⟨e.support.card, fun i => Finsupp.single (o.resS S (e.support.equivFin.symm i : WO V₀ S)).1
        (e (e.support.equivFin.symm i : WO V₀ S)), fun i => Finsupp.single ((o''.resT S).symm
        (0, kapInv τ S (o.resS S (e.support.equivFin.symm i : WO V₀ S)).2)) 1⟩, fun i => ⟨?_, ?_⟩, fun Ξ Φ₂ => ?_⟩
    · exact combAt_single (mxAt_mul_r (he _ (e.support.equivFin.symm i).2) _) _
    · refine combAt_single ?_ 1
      rw [OrthDec.resT_symm_apply]
      exact mxAt_add (mxAt_mul_l _ mxAt_zero) (mxAt_mul_l _ (mxAt_kapInv τ S (mxAt_mul_r (he _ (e.support.equivFin.symm i).2) _)))
    · rw [lastBi_comb o o'' τ hL hL'' hτ ψ e Ξ Φ₂, sum_equivFin]
      rfl
  · refine ⟨(d.support ×ˢ d'.support).card,
      fun i => Finsupp.single ((o.resS S).symm (((d.support ×ˢ d'.support).equivFin.symm i : WO A S × WO S X).1,
        kap τ S (o''.resT S ((d.support ×ˢ d'.support).equivFin.symm i : WO A S × WO S X).2).2))
        (d ((d.support ×ˢ d'.support).equivFin.symm i : WO A S × WO S X).1 *
          d' ((d.support ×ˢ d'.support).equivFin.symm i : WO A S × WO S X).2),
      fun i => Finsupp.single (o''.resT S ((d.support ×ˢ d'.support).equivFin.symm i : WO A S × WO S X).2).1 1,
      fun i => ⟨?_, ?_⟩, fun Ξ Φ₂ => ?_⟩
    · have hp := Finset.mem_product.1 ((d.support ×ˢ d'.support).equivFin.symm i).2
      refine combAt_single ?_ _
      rw [OrthDec.resS_symm_apply]
      exact mxAt_add (mxAt_mul_r (hd _ hp.1) _) (mxAt_mul_r (mxAt_kap τ S (mxAt_mul_l _ (hd' _ hp.2))) _)
    · have hp := Finset.mem_product.1 ((d.support ×ˢ d'.support).equivFin.symm i).2
      exact combAt_single (mxAt_mul_l _ (hd' _ hp.2)) _
    · rw [biComb_lastBi o o'' τ hτ ψ d d' Ξ Φ₂, sum_equivFin]
end GlobalTheory.LastOpPf
