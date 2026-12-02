-- Prove2me | solution 1 for PositivityTheory.KReal.gen_oneDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:05:41.352181+00:00
-- url     : https://prove2.me/submissions/1ed78be5-621a-4fe1-8b8a-4109f1481e3f

import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Definitions.hex_7d.hex_a1.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGen
import Theorems.hex_1b.hex_cf.Thm_PI_FJMF_span_jset
import Theorems.hex_39.hex_5c.Thm_PositivityTheory_KReal_hwK_of_hwSub
import Theorems.hex_36.hex_06.Thm_PositivityTheory_KReal_mem_polChi_iff_hw
import Theorems.hex_ec.hex_cc.Thm_fock_degree_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (c : ℂ) (c0 : ℚ) (hc : c = c0) {g : Pol p q r s} (h0 : g ≠ 0)
    (hj : g ∈ jHarm p q r s) (hχ : g ∈ polChi p q r s c) :
    ∃ d : ℕ, (d : ℚ) = degW (cPair r s) (fun _ : Ix p q => c0) ∧ g ∈ homog (Ix p q × Ix r s) d := by
  have hJ : g ∈ Jset p q r s := PI.FJMF.span_jset g hj
  refine (fock_degree_one p q r s).1 _ g h0 ⟨Submodule.span ℂ {g}, inferInstance,
    Submodule.mem_span_singleton_self g, ?_, ?_⟩ hJ.2
  · intro X hX w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h1 : fockAct1 p q r s X g = chiTr c X • g := by
      have := (Submodule.mem_iInf _).1 hχ ⟨X, hX⟩
      rw [LinearMap.mem_ker] at this
      exact sub_eq_zero.1 this
    rw [map_smul, h1]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self g))
  · intro ν w hw hhw
    have hwχ : w ∈ polChi p q r s c := (Submodule.span_singleton_le_iff_mem _ _).2 hχ hw
    have h1 := (hwK_of_hwSub.1 ((mem_polChi_iff_hw c c0 hc w).1 hwχ)).1
    have h2 := (hwK_of_hwSub.1 hhw.2).1
    funext a
    have h3 : ((ν a : ℚ) : ℂ) • w = ((c0 : ℚ) : ℂ) • w := (h2 a).symm.trans (h1 a)
    have h4 := smul_left_injective ℂ hhw.1 h3
    exact_mod_cast h4
end PositivityTheory.KReal
