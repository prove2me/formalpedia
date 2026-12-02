-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:46.928118+00:00
-- url     : https://prove2.me/submissions/ec3a6a1e-a8a4-48f7-a647-d5e2103e5c7c

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
import Theorems.hex_57.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msBound_eq
import Theorems.hex_8b.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msLat_nonneg
import Theorems.hex_30.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_log_card_le
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9d.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_card_le_of_frames
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (C₀ : ℝ) (hC : 1 ≤ C₀) (hI : IsoCount D C₀) (hQ : DualIdx D) : MsCount D C₀ := by
  intro u hT
  have hM0 : 0 < Tu D u * D.host.g 0 * D.host.g 1 := by
    have := (D.mem u).A.T_prime.pos; have := (D.host.g_prime 0).pos; have := (D.host.g_prime 1).pos
    positivity
  have hlogM : Real.log ((Tu D u * D.host.g 0 * D.host.g 1 : ℕ) : ℝ) =
      Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1) := by
    have := (D.mem u).A.T_prime.pos; have := (D.host.g_prime 0).pos; have := (D.host.g_prime 1).pos
    push_cast
    rw [mul_assoc, Real.log_mul (by positivity) (by positivity)]
  have hlg : 0 ≤ Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1) := by
    rw [← hlogM]; exact Real.log_nonneg (by exact_mod_cast hM0)
  have key : ∀ (n K Rc : ℕ), K ≤ Rc * ((Tu D u * D.host.g 0 * D.host.g 1) ^ (2 * D.R.f * n)) ^ n →
      Real.log Rc ≤ msLat D u C₀ n → Real.log K ≤ msBound D u C₀ n := by
    intro n K Rc hK hR
    have hQ1 : 1 ≤ (Tu D u * D.host.g 0 * D.host.g 1) ^ (2 * D.R.f * n) := Nat.one_le_pow _ _ hM0
    have hlogQ : (n : ℝ) * Real.log (((Tu D u * D.host.g 0 * D.host.g 1) ^ (2 * D.R.f * n) : ℕ) : ℝ) =
        2 * D.R.f * (n : ℝ) ^ 2 * (Real.log (Tu D u) + Real.log ((D.host.g 0 : ℝ) * D.host.g 1)) := by
      rw [Nat.cast_pow, Real.log_pow, hlogM]; push_cast; ring
    have hB := log_card_le hK hQ1 _ hR (by
      rw [hlogQ]; exact add_nonneg (msLat_nonneg D u C₀ hC n) (mul_nonneg (by positivity) hlg))
    rw [hlogQ] at hB
    rw [msBound_eq]; exact hB
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨hLat, e, he, hsep⟩ := hT.1 i hi
    obtain ⟨R, hR, hlog⟩ := (hI u).1 i hi _ (D.clsLat u i) (fun c => ⟨D.clsLat_lat u i c, hLat c⟩)
    refine key _ _ R.card ?_ hlog
    refine card_le_of_frames (D.sp.X i) _ (D.R.N i) (D.clsLat u i) e he hsep R hR _ (fun r _ => ?_)
    rw [(hQ u _ hM0).1 i hi _ (D.clsLat_lat u i r) (hLat r)]
    exact ⟨pow_ne_zero _ hM0.ne', le_rfl⟩
  · obtain ⟨LP, hLP, e, he, hsep⟩ := hT.2
    obtain ⟨R, hR, hlog⟩ := (hI u).2 _ LP hLP
    refine key _ _ R.card ?_ hlog
    refine card_le_of_frames D.sp.X' _ _ LP e he hsep R hR _ (fun r _ => ?_)
    rw [(hQ u _ hM0).2 _ (hLP r).1 (hLP r).2]
    exact ⟨pow_ne_zero _ hM0.ne', le_rfl⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
