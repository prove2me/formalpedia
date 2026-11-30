-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.zeroGenerators_le_thetaSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:38:01.165416+00:00
-- url     : https://prove2.me/submissions/ef3dedf9-d062-42a9-a24e-fa16555cdde9

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Theorems.hex_c2.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_mono
import Theorems.hex_2f.hex_77.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_secPow_mul_mem_upO
import Theorems.hex_cc.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_thetaSpan_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (hΘ : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T))
    (hw : ∀ k, G.w k ∈ X.WWc S.sW wL) (hth : ∀ k, G.th0 k ∈ X.Thc S.s0 (X.wF0 wL wF))
    (hal : ∀ k, ∑ i, G.alz k i = a0 D j T) :
    Zl G la ≤ Th1 X la G.N (addL wF wL T) S wL wF T := by
  refine Submodule.span_le.2 ?_
  rintro f ⟨k, hf⟩
  refine (mem_thetaSpan_iff G la S hΘ f).2 ?_
  rw [hf]
  have h := secPow_mul_mem_upO la G.w hw (G.alz k) (n := a0 D j T) (hal k).le
    (A := X.emb (X.wF0 wL wF) (X.Thc S.s0 (X.wF0 wL wF))) ⟨G.th0 k, hth k, rfl⟩
  rw [hal k, Nat.sub_self, pow_zero, mul_one] at h
  exact upO_mono la G.N (le_sup_of_le_left le_sup_right) h
end Formalism.MainNotions.Gaps.EtaleWeightGaps
