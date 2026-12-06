-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.thin_size
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:27.085061+00:00
-- url     : https://prove2.me/submissions/4f12d2eb-0026-4174-910e-f8b97484f64b

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Theorems.hex_cf.hex_a3.Thm_GlobalTheory_EX_rank_basic_bounds
import Theorems.hex_06.hex_6b.Thm_GlobalTheory_Mem_HostFrames_log_add_rpow_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution (eps : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) : ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks),
    s.eps = eps → x0 ≤ s.x → RankVal s R → 100 * (R.r : ℝ) ^ 4 + 1 ≤ s.w'' R.n := by
  obtain ⟨x1, h1⟩ := rank_basic_bounds eps he he'
  obtain ⟨x2, h2⟩ := log_add_rpow_le eps he
  refine ⟨max (max x1 x2) 202, fun s R hs hx hR => ?_⟩
  have hx1 : x1 ≤ s.x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : x2 ≤ s.x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 202 ≤ s.x := (le_max_right _ _).trans hx
  obtain ⟨-, -, hr, -⟩ := h1 s R hs hx1 hR
  have hl := h2 s.x hx2
  have hx0 : 0 < s.x := by linarith
  have hxone : 1 ≤ s.x := by linarith
  obtain ⟨⟨n1, n2⟩, -⟩ := hR
  have hn1 : 1 ≤ (R.n : ℝ) := (Real.one_le_rpow hxone (by rw [hs]; positivity)).trans n1
  have hn3 : (R.n : ℝ) ≤ 2 * s.x ^ 3 := by
    refine n2.trans ?_
    have : s.x ^ (2 + 8 * s.eps) ≤ s.x ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hxone (by rw [hs]; linarith)
    rw [Real.rpow_ofNat] at this
    linarith
  have hr4 : (R.r : ℝ) ^ 4 ≤ s.x ^ 20 := by
    have := pow_le_pow_left₀ (by positivity) hr 4
    calc (R.r : ℝ) ^ 4 ≤ (s.x ^ 5) ^ 4 := by exact_mod_cast this
      _ = s.x ^ 20 := by ring
  have hw : s.w'' R.n = Real.exp (s.L - s.x ^ (s.eps / 3)) / R.n := by
    simp only [Scale.w'', Scale.b', Scale.a, Scale.b, Scale.X', Real.exp_sub]
    field_simp
  have hexp : s.x ^ 24 ≤ Real.exp (s.L - s.x ^ (s.eps / 3)) := by
    have : Real.log (s.x ^ 24) ≤ s.L - s.x ^ (s.eps / 3) := by
      rw [Real.log_pow, Scale.L, hs]; push_cast; linarith
    calc s.x ^ 24 = Real.exp (Real.log (s.x ^ 24)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  rw [hw, le_div_iff₀ (by linarith)]
  have a1 : 1 ≤ s.x ^ 20 := one_le_pow₀ hxone
  have a2 : 100 * (R.r : ℝ) ^ 4 + 1 ≤ 101 * s.x ^ 20 := by linarith
  calc (100 * (R.r : ℝ) ^ 4 + 1) * R.n ≤ (101 * s.x ^ 20) * (2 * s.x ^ 3) :=
        mul_le_mul a2 hn3 (by linarith) (by positivity)
    _ = 202 * s.x ^ 23 := by ring
    _ ≤ s.x * s.x ^ 23 := by gcongr
    _ = s.x ^ 24 := by ring
    _ ≤ _ := hexp
