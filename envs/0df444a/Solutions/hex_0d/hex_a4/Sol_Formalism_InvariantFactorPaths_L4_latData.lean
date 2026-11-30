-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.latData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:33:58.872078+00:00
-- url     : https://prove2.me/submissions/b28f4cdb-5bb2-4964-a02d-f690af9858c1

import Definitions.hex_43.hex_59.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_LatDefs
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_30.hex_45.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_DerivativeKillsDegreeZero
import Theorems.hex_f7.hex_24.Thm_Formalism_InvariantFactorPaths_L4_EX_zero_succ
import Theorems.hex_c1.hex_8d.Thm_Formalism_InvariantFactorPaths_L4_EX_succ_zero
import Theorems.hex_48.hex_60.Thm_Formalism_InvariantFactorPaths_L4_EX_succ_succ
import Theorems.hex_6b.hex_c6.Thm_Formalism_InvariantFactorPaths_L4_castSucc_mem_erase
import Theorems.hex_39.hex_4b.Thm_Formalism_InvariantFactorPaths_L4_wtot_stable
import Theorems.hex_2c.hex_b3.Thm_Formalism_InvariantFactorPaths_L4_wtot_fd
import Theorems.hex_71.hex_dc.Thm_Formalism_InvariantFactorPaths_L4_wtot_bound
import Theorems.hex_9d.hex_9e.Thm_Formalism_InvariantFactorPaths_L4_wtot_finW
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_c1.hex_3b.Thm_Formalism_InvariantFactorPaths_L4_intPol_iff_norm
import Theorems.hex_35.hex_80.Thm_Formalism_InvariantFactorPaths_L4_smul_int
import Theorems.hex_cc.hex_ae.Thm_Formalism_InvariantFactorPaths_PW_Top_divInt
import Theorems.hex_e3.hex_2e.Thm_Formalism_InvariantFactorPaths_PW_Top_latBasisPol
import Theorems.hex_8c.hex_97.Thm_Formalism_InvariantFactorPaths_PW_intPol_iff_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply



set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K s : ℕ}
variable (LL : Letters (K + 1)) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (c : ℤ)
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (hU : UDivInt) (hD : DWDivInt) (hs : 1 ≤ s) (hv : LL.vec (Fin.last K) = true) (k0 : Fin q)
    (hk0 : K + 1 ≤ J k0) (hc : M k0 = ((c : ℤ) : WithTop ℤ)) (hmin : ∀ k, K + 1 ≤ J k → M k0 ≤ M k)
    (hcd : c < LL.total)
    (G : GlW ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (s + 1)) (hE : G.E = EX p LL c)
    (hcomp : ∀ μ x m, coeff m (G.comp μ x) = if wtX LL c m = μ then coeff m x else 0) :
    LatData p G (Wtot p LL J M (Fin.last s)) (IntPol p (Fin (K + 1) × Fin (s + 1))).toAddSubgroup (4 * LL.total) where
  stable := wtot_stable LL J M c hs hv k0 hk0 hc hmin G hE
  fd := wtot_fd LL J M c hs hv k0 hk0 hc
  finW := wtot_finW LL J M c hs hv k0 hk0 hc G hcomp
  bound := wtot_bound LL J M c hs hv k0 hk0 hc hcd G hcomp
  closed := fun a ha x hx => smul_int a ha x hx
  div := by
    rw [hE]
    intro a b hab k x hx
    show _ ∈ IntPol p (Fin (K + 1) × Fin (s + 1))
    have hx' : x ∈ IntPol p (Fin (K + 1) × Fin (s + 1)) := hx
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · exact absurd rfl hab
      · rw [EX_zero_succ]
        exact hD p K (s + 1) (Fin.castSucc j) k x hx'
    · rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · rw [EX_succ_zero]
        exact hU p K (s + 1) LL c _ (Fin.castSucc i) k (castSucc_mem_erase i) x hx'
      · rw [EX_succ_succ]
        refine Formalism.InvariantFactorPaths.PW.Top.divInt p (K + 1) (s + 1) LL (K + 1) _ _ (fun h => hab ?_) k x hx'
        rw [Fin.castSucc_injective s h]
  graded := by
    intro μ x hx
    show _ ∈ IntPol p (Fin (K + 1) × Fin (s + 1))
    have hx' : x ∈ IntPol p (Fin (K + 1) × Fin (s + 1)) := hx
    rw [intPol_iff_norm] at hx' ⊢
    intro m
    rw [hcomp]
    split_ifs
    · exact hx' m
    · simp
  basis := by
    intro U hUW
    have := wtot_fd (p := p) LL J M c hs hv k0 hk0 hc
    exact Formalism.InvariantFactorPaths.PW.Top.latBasisPol p _ U (Submodule.finiteDimensional_of_le hUW)
end Formalism.InvariantFactorPaths.L4
