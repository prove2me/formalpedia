-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness.eq_of_prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:19:01.34177+00:00
-- url     : https://prove2.me/submissions/9d6f34a7-67a7-40cc-8eb5-58aac95175e4

import Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
import Definitions.hex_22.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_PolynomialPairSpaces_InfUniq
import Theorems.hex_be.hex_91.Thm_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalUniqueness_prod_X_add_C_eq
import Theorems.hex_24.hex_56.Thm_PositivityTheory_Rg_BcB_F_LemDd_InfinitesimalUniqueness_eval_prod_X_add_C
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.LemDd PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness
namespace PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness
theorem _root_.solution (m m' : Multiset ℂ) (h : ∀ u : ℂ, (m.map fun x => u + x).prod = (m'.map fun x => u + x).prod) :
    m = m' := by
  have hP : (m.map fun x => (X + C x : ℂ[X])).prod = (m'.map fun x => (X + C x : ℂ[X])).prod := by
    apply Polynomial.funext
    intro u
    rw [eval_prod_X_add_C, eval_prod_X_add_C, h u]
  rw [prod_X_add_C_eq, prod_X_add_C_eq] at hP
  have hr := congrArg Polynomial.roots hP
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hr
  exact Multiset.map_injective neg_injective hr
end PositivityTheory.Rg.BcB.F.LemDd.InfinitesimalUniqueness
