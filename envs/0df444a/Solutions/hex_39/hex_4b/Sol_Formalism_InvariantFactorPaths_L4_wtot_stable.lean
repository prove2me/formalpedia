-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.wtot_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:52:45.487428+00:00
-- url     : https://prove2.me/submissions/7a9666fb-2c10-4cb8-be8e-a29a89466a90

import Definitions.hex_43.hex_59.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_LatDefs
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_30.hex_45.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_DerivativeKillsDegreeZero
import Theorems.hex_5f.hex_d1.Thm_Formalism_InvariantFactorPaths_L4_EX_zero_zero
import Theorems.hex_f7.hex_24.Thm_Formalism_InvariantFactorPaths_L4_EX_zero_succ
import Theorems.hex_c1.hex_8d.Thm_Formalism_InvariantFactorPaths_L4_EX_succ_zero
import Theorems.hex_48.hex_60.Thm_Formalism_InvariantFactorPaths_L4_EX_succ_succ
import Theorems.hex_ea.hex_ac.Thm_Formalism_InvariantFactorPaths_L4_u_x
import Theorems.hex_53.hex_ba.Thm_Formalism_InvariantFactorPaths_L4_gl_action_preserves_space
import Theorems.hex_62.hex_84.Thm_Formalism_InvariantFactorPaths_L4_derivative_lowers_degree
import Theorems.hex_7d.hex_61.Thm_Formalism_InvariantFactorPaths_L4_derivative_kills_degree_zero
import Theorems.hex_f3.hex_41.Thm_Formalism_InvariantFactorPaths_L4_euler_last_letter_eigen
import Theorems.hex_9c.hex_f0.Thm_Formalism_InvariantFactorPaths_L4_mem_wtot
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
theorem _root_.solution (hs : 1 ≤ s) (hv : LL.vec (Fin.last K) = true) (k0 : Fin q) (hk0 : K + 1 ≤ J k0)
    (hc : M k0 = ((c : ℤ) : WithTop ℤ)) (hmin : ∀ k, K + 1 ≤ J k → M k0 ≤ M k)
    (G : GlW ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (s + 1)) (hE : G.E = EX p LL c) :
    G.Stable (Wtot p LL J M (Fin.last s)) := by
  intro a b x hx
  rw [hE]
  have key : ∀ o : ℕ, ∀ y ∈ XSp p (setLast LL o) J M (Fin.last s),
      EX p LL c a b y ∈ Wtot p LL J M (Fin.last s) := by
    intro o y hy
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero =>
        rw [EX_zero_zero]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
        rw [euler_last_letter_eigen LL J M o y hy]
        exact mem_wtot LL J M o _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hy))
      | succ j =>
        rw [EX_zero_succ]
        cases o with
        | zero =>
          rw [derivative_kills_degree_zero LL J M (Fin.castSucc j) y hy]
          exact Submodule.zero_mem _
        | succ o => exact mem_wtot LL J M o _ (derivative_lowers_degree LL J M hs hv j o y hy)
    | succ i =>
      induction b using Fin.cases with
      | zero =>
        rw [EX_succ_zero]
        exact mem_wtot LL J M (o + 1) _ (u_x LL J M c hs hv k0 hk0 hc hmin i o y hy)
      | succ j =>
        rw [EX_succ_succ]
        exact mem_wtot LL J M o _ (gl_action_preserves_space LL J M i j o y hy)
  have hle : (⨆ o : ℕ, XSp p (setLast LL o) J M (Fin.last s)) ≤
      (Wtot p LL J M (Fin.last s)).comap (EX p LL c a b) :=
    iSup_le fun o y hy => key o y hy
  have hx' : x ∈ ⨆ o : ℕ, XSp p (setLast LL o) J M (Fin.last s) := hx
  exact hle hx'
end Formalism.InvariantFactorPaths.L4
