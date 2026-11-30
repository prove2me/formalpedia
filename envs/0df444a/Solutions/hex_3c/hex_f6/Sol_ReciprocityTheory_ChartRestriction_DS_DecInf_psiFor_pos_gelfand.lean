-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.psiFor_pos_gelfand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T17:13:25.586242+00:00
-- url     : https://prove2.me/submissions/b9fe4ea5-ce2b-4169-a6a6-a18b4423d543

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_36.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfChar
import Definitions.hex_3b.hex_59.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Sandwich
import Definitions.hex_79.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PsiPos
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_88.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_PsiForPosGelfand
import Theorems.hex_dc.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_opGelfand_congr
import Theorems.hex_d5.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_rightE_congr
import Theorems.hex_67.hex_f2.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_rightEanti_congr
import Theorems.hex_2d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_w_ne_zero
import Theorems.hex_13.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_mu
import Theorems.hex_80.hex_b1.Thm_ReciprocityTheory_ChartRestriction_DS_S7_inUJ_kexp
import Theorems.hex_72.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiAll
import Theorems.hex_39.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_psi_exp_isPositive
import Theorems.hex_3b.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_puniq_psi_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} (hlam : S7.IsHCParam lam) {h : ℝ}
    (hgap : GapAtLeast ε lam h) (hth : thrStar ε < h) (hq : 1 ≤ S7.q0 ε) (hP : IsPsiFor ε lam T Ψ) :
    (∀ X, inP ε X → (Ψ (NormedSpace.exp X)).IsPositive) ∧
      ∀ (k : ℕ) (g : Matrix (Fin n) (Fin n) ℂ), inUJ ε g →
        S7.opGelfand (S7.rightE ε) k Ψ g = gval (icShift lam) k • Ψ g ∧
          S7.opGelfand (S7.rightEanti ε) k Ψ g = gval (icShift (-lam)) k • Ψ g := by
  obtain ⟨Ψ', h1, h2, h3, h4, -, h6, h7, h8⟩ := S7.psiAll (n := n) ε lam h T hlam hgap hq
  have hT1 : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) + 1 ≤ thrStar ε := le_max_left _ _
  have hT2 : 16 * (n : ℝ) * (S7.q0 ε : ℝ) + 8 * Real.sqrt (2 * (S7.q0 ε : ℝ)) ≤ thrStar ε :=
    le_max_right _ _
  have h8' : 8 * (n : ℝ) * S7.q0 ε < h := by
    have : 0 ≤ (n : ℝ) * (S7.q0 ε : ℝ) := by positivity
    have : 0 ≤ Real.sqrt (2 * (S7.q0 ε : ℝ)) := Real.sqrt_nonneg _
    nlinarith
  have hstd : StdGap ε lam := ⟨hlam.1, h, hgap, by linarith⟩
  have hP' : IsPsiFor ε lam T Ψ' := ⟨h1, h2, h3, h4, fun μ hμ => (h6 μ hμ).2.1 h8'⟩
  have heq : ∀ g ∈ UJset ε, Ψ' g = Ψ g := puniq_psi_eq hstd hP hP' (HW.KType.w_ne_zero T)
  have heq' : ∀ g, inUJ ε g → Ψ g = Ψ' g := fun g hg => (heq g hg).symm
  refine ⟨fun X hX => ?_, fun k g hg => ?_⟩
  · obtain ⟨μ, hμ⟩ := S7.exists_mu hlam
    have hX1 : inUJ ε (NormedSpace.exp X) := by
      have := S7.inUJ_kexp (1 : S7.KG ε) hX
      have hk1 : S7.toMK (1 : S7.KG ε) = 1 := rfl
      rwa [hk1, one_mul] at this
    rw [heq' _ hX1]
    exact psi_exp_isPositive T Ψ' μ hμ (h8 μ hμ) X hX
  · obtain ⟨e1, e2⟩ := h7 k g hg
    refine ⟨?_, ?_⟩
    · rw [opGelfand_congr _ rightE_congr k heq' hg, e1, heq' g hg]
    · rw [opGelfand_congr _ rightEanti_congr k heq' hg, e2, heq' g hg]
end ReciprocityTheory.ChartRestriction.DS.DecInf
