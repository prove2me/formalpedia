-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_chart_0fd1b1b81b12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:53:53.015474+00:00
-- url     : https://prove2.me/submissions/1a1e9575-5f89-4894-8ee5-a01c5fbd58bd

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Theorems.hex_28.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_idealMod_sup_span_le_382962ee1235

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
theorem _root_.solution {J₁ : Ideal (Poly S N)}
    (hJ : ∀ f ∈ J₁, ∀ d : ℕ, homogeneousComponent d f ∈ J₁) {g : Poly S N} {e : ℕ}
    (hg : g.IsHomogeneous e) (I : Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1)
    (Qi : Submodule (chartRing S x I) Ω) {s : Ω}
    (hs : s ∈ idealMod (J₁ ⊔ Ideal.span {g}) I * Qi) :
    ∃ y ∈ twistMod S x (-(e : ℤ)) I * Qi, s - aeval x g * y ∈ idealMod J₁ I * Qi := by
  have hs' : s ∈ (idealMod J₁ I ⊔ Submodule.span (chartRing S x I) {aeval x g / x i ^ e}) * Qi :=
    (Submodule.mul_le.mpr fun m hm n hn ↦
      Submodule.mul_mem_mul (idealMod_sup_span_le hJ hg I hi hm) hn) hs
  rw [Submodule.sup_mul] at hs'
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs'
  obtain ⟨q, hq, rfl⟩ := Submodule.mem_span_singleton_mul.mp hb
  refine ⟨x i ^ (-(e : ℤ)) * q, ?_, ?_⟩
  · rw [twistMod_eq_span _ I hi]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hq
  · have h : aeval x g * (x i ^ (-(e : ℤ)) * q) = aeval x g / x i ^ e * q := by
      rw [← mul_assoc, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [h, add_sub_cancel_right]
    exact ha
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
