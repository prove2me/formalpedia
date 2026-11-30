-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.js_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:52:51.580139+00:00
-- url     : https://prove2.me/submissions/0dc87736-8eac-46b3-88d7-8bf30f7b7cf5

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero
import Theorems.hex_9f.hex_dd.Thm_Formalism_MainNotions_G_LatticeSystems_js_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v0 : Fin G.P.nV) (T : G.P.Tup → Submodule G.O G.P.Xsp) (E : ℕ) (W : G.Fn)
    (hW : W ∈ G.funMod T)
    (hpt : ∀ i L, G.P.IsLatTup L → W i L ∈ sc G ((p : G.O) ^ E) (T L)) :
    W ∈ sc G ((p : G.O) ^ E) (G.funMod T) := by
  have hp : (p : G.Kf) ≠ 0 := by
    have := kp_p_ne_zero G v0
    rwa [map_natCast] at this
  have hq : ∀ x : G.P.Xsp, (p : G.O) ^ E • ((((p : G.Kf) ^ E)⁻¹) • x) = x := by
    intro x
    rw [← algebraMap_smul G.Kf ((p : G.O) ^ E) ((((p : G.Kf) ^ E)⁻¹) • x), smul_smul, map_pow, map_natCast,
      mul_inv_cancel₀ (pow_ne_zero _ hp), one_smul]
  have hq' : ∀ x : G.P.Xsp, (((p : G.Kf) ^ E)⁻¹) • ((p : G.O) ^ E • x) = x := by
    intro x
    rw [smul_comm, hq]
  refine ⟨fun i L => (((p : G.Kf) ^ E)⁻¹) • W i L, ?_, ?_⟩
  · rw [SetLike.mem_coe, js_mem]
    intro i
    obtain ⟨_, b, c⟩ := (js_mem G T W).1 hW i
    refine ⟨fun L hL => ?_, fun L hL => ?_, fun γ L => ?_⟩
    · obtain ⟨z, hz, hzW⟩ := hpt i L hL
      have hzW' : (p : G.O) ^ E • z = W i L := hzW
      show (((p : G.Kf) ^ E)⁻¹) • W i L ∈ T L
      rw [← hzW', hq']
      exact hz
    · show (((p : G.Kf) ^ E)⁻¹) • W i L = 0
      rw [b L hL, smul_zero]
    · show (((p : G.Kf) ^ E)⁻¹) • W i ((G.lev i).smul γ L) =
        ((G.lev i).χ γ : G.O) • (G.lev i).actX γ ((((p : G.Kf) ^ E)⁻¹) • W i L)
      rw [c γ L, map_smul, smul_comm]
  · funext i L
    exact hq (W i L)
end Formalism.MainNotions.G.LatticeSystems
