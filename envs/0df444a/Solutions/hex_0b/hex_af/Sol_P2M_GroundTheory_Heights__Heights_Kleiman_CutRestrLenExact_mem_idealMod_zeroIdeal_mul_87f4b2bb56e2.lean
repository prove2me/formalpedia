-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_mem_idealMod_zeroIdeal_mul_87f4b2bb56e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:57:54.141562+00:00
-- url     : https://prove2.me/submissions/7c2128e0-657b-4afd-a1b7-d30eeabb8e43

import Mathlib
import Definitions.hex_e1.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StCutRestrLenExact
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_34.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionMulInj
import Definitions.hex_8e.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeAway
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_6f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PZeroIdealChart
import Definitions.hex_83.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCutRestrLenExact
import Theorems.hex_cc.hex_42.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_mul_mem_idealMod_zeroIdeal_f73d46a3714e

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
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
theorem _root_.solution (L : LineBundle S x) {σ : Ω} (I : Chart x) (hσ : σ ∈ L.sub I) :
    σ ∈ idealMod (zeroIdeal L.toSubSystem σ) I * L.sub I := by
  obtain ⟨L', hL'⟩ := L.invertible I
  have h1 : (1 : Ω) ∈ L.sub I * L' := by rw [hL']; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
  have hle : L.sub I * L' ≤ (idealMod (zeroIdeal L.toSubSystem σ) I * L.sub I).comap
      (LinearMap.mulLeft (chartRing S x I) σ) := by
    refine Submodule.mul_le.mpr fun a ha b hb => ?_
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    have hb' : ∀ δ ∈ L.sub I, b * δ ∈ chartRing S x I := by
      intro δ hδ
      have h2 : b * δ ∈ (1 : Submodule (chartRing S x I) Ω) := by
        rw [← hL', mul_comm b]; exact Submodule.mul_mem_mul hδ hb
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp h2
      rw [← hr]; exact r.2
    have h3 := Submodule.mul_mem_mul (mul_mem_idealMod_zeroIdeal L I hσ b hb') ha
    convert h3 using 1
    ring
  have := hle h1
  rwa [Submodule.mem_comap, LinearMap.mulLeft_apply, mul_one] at this
end GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
