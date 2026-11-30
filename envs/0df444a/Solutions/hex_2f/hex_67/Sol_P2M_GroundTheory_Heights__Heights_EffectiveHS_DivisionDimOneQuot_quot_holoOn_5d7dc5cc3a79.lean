-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_holoOn_5d7dc5cc3a79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:44:52.146156+00:00
-- url     : https://prove2.me/submissions/50bf2fc0-6e33-41c1-a55b-875872cdc4ce

import Mathlib
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_54.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOneQuot
import Theorems.hex_e8.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_s_mem_efcf46857add
import Theorems.hex_68.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_mem_zeroSet_of_d0518780b2e5
import Theorems.hex_ff.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_chart_data_eda563a0276b
import Theorems.hex_9d.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_locQ_analyticAt_1245377bcad7
import Theorems.hex_9d.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_DivisionDimOneQuot_quot_eventuallyEq_20e193e81ce1
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
variable {U : Type} [TopologicalSpace U]
variable {X : EmbDatum 1} (Z : ZeroDatum X)
namespace GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
theorem _root_.solution {m : ℕ} {F : Fin X.A.n → X.U → ℂ}
    (hF : F ∈ topSections X.A X.L₂ X.L (1 + (m + 1))) (hfil : IsFil X.A Z.s F m)
    (j : Fin X.A.n) : X.A.HoloOn (X.A.chart j).source (quot X (Z.s 0) F m j) := by
  intro i y hy'
  obtain ⟨hy, hyj⟩ := hy'
  have hs := s_mem Z
  have hyj' : (X.A.chart i).symm y ∈ (X.A.chart j).source := hyj
  by_cases hs0 : Z.s 0 j ((X.A.chart i).symm y) = 0
  · have hz := mem_zeroSet_of Z hyj' hs0
    obtain ⟨Q, hQ, hFQ, hne⟩ := chart_data Z hF hfil hz
    have heq := quot_eventuallyEq Z hF hyj' hQ hFQ hne hs0
    have hx₀c : (X.A.chart i).symm y ∈ (X.A.chart (chartIdx X.A ((X.A.chart i).symm y))).source :=
      Classical.choose_spec (X.A.cover _)
    have han := locQ_analyticAt Q j (chartIdx X.A ((X.A.chart i).symm y)) i hy hyj' hx₀c hQ
    exact han.congr ((((X.A.chart i).continuousAt_symm hy).eventually heq).mono
      fun _ h => h.symm)
  · have hFa : AnalyticAt ℂ (F j ∘ (X.A.chart i).symm) y := hF.1 j i y ⟨hy, hyj⟩
    have hsa : AnalyticAt ℂ (Z.s 0 j ∘ (X.A.chart i).symm) y := hs.1 j i y ⟨hy, hyj⟩
    have hev : ∀ᶠ y' in 𝓝 y, Z.s 0 j ((X.A.chart i).symm y') ≠ 0 :=
      hsa.continuousAt.eventually_ne hs0
    refine (hFa.div (hsa.pow m) (pow_ne_zero _ hs0)).congr (hev.mono fun y' hy' => ?_)
    show F j ((X.A.chart i).symm y') / Z.s 0 j ((X.A.chart i).symm y') ^ m =
      quot X (Z.s 0) F m j ((X.A.chart i).symm y')
    simp only [quot, hy', and_false, if_false]
end GroundTheory.Heights₂.Heights.EffectiveHS.DivisionDimOneQuot
