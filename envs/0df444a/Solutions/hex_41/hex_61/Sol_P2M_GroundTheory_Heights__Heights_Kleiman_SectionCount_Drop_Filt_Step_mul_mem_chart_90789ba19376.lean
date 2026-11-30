-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_chart_90789ba19376
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:42.707912+00:00
-- url     : https://prove2.me/submissions/1dfe2983-7620-4d74-9481-ed3ec1fc6a94

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Theorems.hex_fd.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_idealMod_of_mem_480299b090ee

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
theorem _root_.solution {J₁ pp : Ideal (Poly S N)} {g : Poly S N} {e : ℕ}
    (hpp : ∀ f, f ∈ pp ↔ f * g ∈ J₁) (hg : g.IsHomogeneous e) (I : Chart x) {i : Fin (N + 1)}
    (hi : i ∈ I.1) (Qi : Submodule (chartRing S x I) Ω) {y : Ω}
    (hy : y ∈ idealMod pp I * (twistMod S x (-(e : ℤ)) I * Qi)) :
    aeval x g * y ∈ idealMod J₁ I * Qi := by
  rw [twistMod_eq_span _ I hi] at hy
  have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := chartRing S x I) (aeval x g)) hy
  rw [mul_left_comm (idealMod pp I), ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
    ← mul_assoc] at h1
  have hle : Submodule.span (chartRing S x I) {aeval x g * x i ^ (-(e : ℤ))} * idealMod pp I ≤
      idealMod J₁ I := by
    refine Submodule.mul_le.mpr fun m hm n hn ↦ ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    rw [smul_mul_assoc, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact Submodule.smul_mem _ c (mul_mem_idealMod_of_mem hpp hg hi hn)
  exact (Submodule.mul_le.mpr fun m hm n hn ↦ Submodule.mul_mem_mul (hle hm) hn) h1
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
