-- Prove2me | solution 1 for CutwidthCircuitLB.theorem_4_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:02:19.125882+00:00
-- url     : https://prove2.me/submissions/7b8309d3-e98b-4810-85f0-0375f78e9256

import Mathlib
import Definitions.hex_ad.hex_49.Def_CutwidthCircuitLB_IsSubcubic
import Definitions.hex_e8.hex_24.Def_CutwidthCircuitLB_IsConnected
import Definitions.hex_b0.hex_f5.Def_CutwidthCircuitLB_edgeMultiset
import Definitions.hex_b4.hex_d1.Def_CutwidthCircuitLB_cutSize
import Definitions.hex_b8.hex_2b.Def_CutwidthCircuitLB_CutwidthLE
import Definitions.hex_8a.hex_ee.Def_CutwidthCircuitLB_CubicCutwidthAtMost
import Definitions.hex_91.hex_bb.Def_CutwidthCircuitLB_kappaE
import Theorems.hex_b0.hex_45.Thm_CutwidthCircuitLB_section_4_3_regular_restriction
import Theorems.hex_4a.hex_bd.Thm_CutwidthCircuitLB_appendix_A_cubic_cutwidth
import Theorems.hex_e0.hex_62.Thm_CutwidthCircuitLB_section_1_1_numeric

namespace CutwidthCircuitLB.Dev46

open CutwidthCircuitLB

theorem cw_mono {N : ℕ} {E : Multiset (Sym2 (Fin N))} {w w' : ℝ} (h : CutwidthLE E w)
    (hw : w ≤ w') : CutwidthLE E w' := by
  obtain ⟨π, hπ⟩ := h
  exact ⟨π, fun i hi => (hπ i hi).trans hw⟩

theorem reg3 : CubicCutwidthAtMost3Reg (2 * kappaE) := by
  intro β hβ
  set ξ := β / 2 - kappaE with hξdef
  have hξ : 0 < ξ := by rw [hξdef]; linarith
  obtain ⟨C, hC⟩ := appendix_A_cubic_cutwidth ξ hξ
  refine ⟨fun _ => |C|, ?_, ?_⟩
  · exact Asymptotics.isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop))
  · intro N H _ _ hreg
    have hsum := H.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v, H.degree v = 3 * N := by
      simp [hreg.degree_eq]; ring
    have hcard : (H.edgeFinset.card : ℝ) = 3 * N / 2 := by
      have : 3 * N = 2 * H.edgeFinset.card := by rw [← hdeg]; exact hsum
      have h2 : (3 * N : ℝ) = 2 * H.edgeFinset.card := by exact_mod_cast this
      linarith
    refine cw_mono (hC N H hreg) ?_
    rw [hcard]
    have := le_abs_self C
    have hb : β * (3 * (N:ℝ) / 2 - N) = (kappaE + ξ) * N := by rw [hξdef]; ring
    rw [hb]; linarith

theorem kappa_pos : 0 < kappaE := by
  unfold kappaE
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : Real.arccos ((1 + 2 * Real.sqrt 2) / 4) > 0 := by
    apply Real.arccos_pos.2; linarith
  positivity

theorem bounds : (0.28070 : ℝ) ≤ 2 * kappaE ∧ 2 * kappaE < (0.28071 : ℝ) := by
  obtain ⟨h1, h2⟩ := section_1_1_numeric
  have hk := kappa_pos
  have hp : 0 < 2 * kappaE := by linarith
  rw [abs_lt] at h2
  obtain ⟨h2a, h2b⟩ := h2
  have hu : 3.5624976 < 1 / (2 * kappaE) ∧ 1 / (2 * kappaE) < 3.5624978 := by
    constructor <;> norm_num at h2a h2b ⊢ <;> linarith
  obtain ⟨ua, ub⟩ := hu
  set x := 2 * kappaE
  have hxu : 1 / x * x = 1 := by field_simp
  constructor
  · by_contra h
    push_neg at h
    nlinarith
  · by_contra h
    push_neg at h
    nlinarith

end CutwidthCircuitLB.Dev46

namespace CutwidthCircuitLB

theorem chk_theorem_4_6 :
    CubicCutwidthAtMost (2 * kappaE) ∧ (0.28070 : ℝ) ≤ 2 * kappaE ∧
      2 * kappaE < (0.28071 : ℝ) :=
  ⟨(section_4_3_regular_restriction (2 * kappaE)).2 Dev46.reg3, Dev46.bounds⟩

end CutwidthCircuitLB

theorem solution : type_of% @CutwidthCircuitLB.chk_theorem_4_6 := @CutwidthCircuitLB.chk_theorem_4_6

