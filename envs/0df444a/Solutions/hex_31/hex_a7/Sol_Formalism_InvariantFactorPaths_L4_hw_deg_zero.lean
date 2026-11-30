-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.hw_deg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:47:48.111632+00:00
-- url     : https://prove2.me/submissions/250f40a9-aafd-4a77-afe7-fa94279b2e34

import Definitions.hex_43.hex_59.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_LatDefs
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_30.hex_45.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_DerivativeKillsDegreeZero
import Theorems.hex_f7.hex_24.Thm_Formalism_InvariantFactorPaths_L4_EX_zero_succ
import Theorems.hex_f3.hex_41.Thm_Formalism_InvariantFactorPaths_L4_euler_last_letter_eigen
import Theorems.hex_ed.hex_35.Thm_Formalism_InvariantFactorPaths_L4_isWt_supp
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
import Theorems.hex_af.hex_37.Thm_Formalism_GM_ProjS_eulL_apply
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
import Theorems.hex_cf.hex_9f.Thm_Formalism_InvariantFactorPaths_L4_compL_of_mem
import Theorems.hex_13.hex_b6.Thm_Formalism_InvariantFactorPaths_L4_compL_of_not
import Theorems.hex_44.hex_b3.Thm_Formalism_InvariantFactorPaths_L4_eulW_eq
import Theorems.hex_a3.hex_0b.Thm_Formalism_InvariantFactorPaths_L4_mem_xsp
import Theorems.hex_28.hex_0b.Thm_Formalism_InvariantFactorPaths_L4_pderiv_free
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
theorem _root_.solution (G : GlW ℚ_[p] (MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (s + 1)) (hE : G.E = EX p LL c)
    (hcomp : ∀ μ x m, coeff m (G.comp μ x) = if wtX LL c m = μ then coeff m x else 0)
    (la : Fin (s + 1) → ℤ) (h : MvPolynomial (Fin (K + 1) × Fin (s + 1)) ℚ_[p]) (hh : G.IsHW la h)
    (hW : h ∈ Wtot p LL J M (Fin.last s)) : h ∈ XSp p (setLast LL 0) J M (Fin.last s) := by
  by_cases h0 : h = 0
  · rw [h0]; exact Submodule.zero_mem _
  obtain ⟨m0, hm0⟩ : h.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    exact fun h' => h0 (support_eq_empty.mp h')
  obtain ⟨o0, ho0⟩ : ∃ o0 : ℕ, o0 = ∑ a : Fin (s + 1), m0 (Fin.last K, a) := ⟨_, rfl⟩
  have hdeg : ∀ m ∈ h.support, ∑ a : Fin (s + 1), m (Fin.last K, a) = o0 := by
    intro m hm
    have h1 := congrFun (isWt_supp LL c G hcomp la h hh.1 m hm) 0
    have h2 := congrFun (isWt_supp LL c G hcomp la h hh.1 m0 hm0) 0
    have h3 : c - ∑ a : Fin (s + 1), (m (Fin.last K, a) : ℤ) = c - ∑ a : Fin (s + 1), (m0 (Fin.last K, a) : ℤ) :=
      h1.trans h2.symm
    have h4 : ∑ a : Fin (s + 1), (m (Fin.last K, a) : ℤ) = ∑ a : Fin (s + 1), (m0 (Fin.last K, a) : ℤ) := by linarith
    rw [ho0]
    exact_mod_cast h4
  let Pr : (Fin (K + 1) × Fin (s + 1) →₀ ℕ) → Prop := fun m => ∑ a : Fin (s + 1), m (Fin.last K, a) = o0
  have hfix : compL ℚ_[p] Pr h = h := compL_of_mem Pr h (by
    rw [mem_restrictSupport_iff]
    intro m hm
    exact hdeg m (Finset.mem_coe.mp hm))
  have hall : Wtot p LL J M (Fin.last s) ≤ (XSp p (setLast LL o0) J M (Fin.last s)).comap (compL ℚ_[p] Pr) := by
    refine iSup_le fun o x hx => ?_
    show compL ℚ_[p] Pr x ∈ XSp p (setLast LL o0) J M (Fin.last s)
    have hxP := ((mem_xsp _ J M _ x).mp hx).1
    rw [Pol, mem_restrictSupport_iff] at hxP
    have hl : ∀ m ∈ x.support, ∑ a : Fin (s + 1), m (Fin.last K, a) = o := fun m hm => by
      have := hxP (Finset.mem_coe.mpr hm) (Fin.last K)
      simpa [setLast] using this
    by_cases ho : o = o0
    · subst ho
      rw [compL_of_mem Pr x (by
        rw [mem_restrictSupport_iff]
        intro m hm
        exact hl m (Finset.mem_coe.mp hm))]
      exact hx
    · rw [compL_of_not Pr x (by
        rw [mem_restrictSupport_iff]
        intro m hm
        show ¬ (∑ a : Fin (s + 1), m (Fin.last K, a) = o0)
        rw [hl m (Finset.mem_coe.mp hm)]
        exact ho)]
      exact Submodule.zero_mem _
  have hX : h ∈ XSp p (setLast LL o0) J M (Fin.last s) := by
    have := hall hW
    rwa [Submodule.mem_comap, hfix] at this
  have hF := ((mem_xsp _ J M _ h).mp hX).2.1
  have e1 := euler_last_letter_eigen LL J M o0 h hX
  have e2 : eulW p K (s + 1) h = 0 := by
    rw [eulW_eq, ProjS.eulL_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have e3 : pderiv (Fin.last K, a) h = 0 := by
      refine Fin.lastCases ?_ (fun j => ?_) a
      · exact pderiv_free _ h hF
      · have h5 := hh.2 0 j.succ (Fin.succ_pos j)
        rw [hE, EX_zero_succ] at h5
        exact h5
    rw [e3, mul_zero]
  rw [e2] at e1
  have h6 : ((o0 : ℕ) : ℚ_[p]) = 0 := (smul_eq_zero.mp e1.symm).resolve_right h0
  have h7 : o0 = 0 := Nat.cast_eq_zero.mp h6
  rw [h7] at hX
  exact hX
end Formalism.InvariantFactorPaths.L4
