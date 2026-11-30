-- Prove2me | solution 1 for PI.PoleLengthCount.good_of_mem_AAp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:42:12.760189+00:00
-- url     : https://prove2.me/submissions/146af72c-cb7b-48c8-978e-11cd9219bbe3

import Definitions.hex_e4.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_RestrictedDerivativeLinear
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Theorems.hex_15.hex_fc.Thm_PI_PoleLengthCount_good_add
import Theorems.hex_44.hex_2f.Thm_PI_PoleLengthCount_good_of_mem
import Theorems.hex_21.hex_f3.Thm_PI_PoleLengthCount_good_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1e.hex_8d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_eq_zero_iff
import Theorems.hex_84.hex_b1.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_toWK_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) {T : ℕ} {m : PtsG G la → ℕ} (ha : 0 < a0 D j T)
    {z : WK X la G.w wF (a0 D j T)} (hz : z ∈ Q.AAp T m) :
    ∀ x : ↥(HK X la G.w wF), toWK X la G.w wF (a0 D j T) x = z → GoodP Q T m x := by
  unfold LocalPointData.AAp at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g, ⟨hg1, hg2⟩, rfl⟩ := hz
    intro x hx
    have hgood : GoodP Q T m g := fun β hβ ζ => by rw [rD_eq G la β g (hg1 β hβ)]; exact hg2 β hβ ζ
    have hd : x - g ∈ Jid X la G.w ^ a0 D j T • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF)) := by
      rw [← toWK_eq_zero_iff, map_sub, hx, sub_self]
    have := good_add hC hgood (good_of_mem hC ha hd)
    convert this using 1
    abel
  | zero =>
    intro x hx
    exact good_of_mem hC ha ((toWK_eq_zero_iff X la G.w wF _ x).1 hx)
  | add z1 z2 _ _ h1 h2 =>
    intro x hx
    obtain ⟨x1, rfl⟩ := toWK_surjective X la G.w wF _ z1
    have hx2 : toWK X la G.w wF (a0 D j T) (x - x1) = z2 := by rw [map_sub, hx, add_sub_cancel_left]
    have := good_add hC (h1 x1 rfl) (h2 _ hx2)
    convert this using 1
    abel
  | smul r z _ h =>
    intro x hx
    obtain ⟨x1, rfl⟩ := toWK_surjective X la G.w wF _ z
    have e : toWK X la G.w wF (a0 D j T) (algebraMap (Op X la G.N) (Kp X la G.N) r • x1) =
        r • toWK X la G.w wF (a0 D j T) x1 := by
      rw [LinearMap.map_smul_of_tower]
      rfl
    have hd : x - algebraMap (Op X la G.N) (Kp X la G.N) r • x1 ∈
        Jid X la G.w ^ a0 D j T • (⊤ : Submodule ↥(Frac0 X la G.w) ↥(HK X la G.w wF)) := by
      rw [← toWK_eq_zero_iff, map_sub, hx, e, sub_self]
    have := good_add hC (good_smul hC (h x1 rfl) r) (good_of_mem hC ha hd)
    convert this using 1
    abel
end PI.PoleLengthCount
