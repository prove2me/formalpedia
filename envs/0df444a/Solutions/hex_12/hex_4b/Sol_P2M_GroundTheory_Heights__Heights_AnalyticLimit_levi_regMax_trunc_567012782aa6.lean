-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_levi_regMax_trunc_567012782aa6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:38:03.67792+00:00
-- url     : https://prove2.me/submissions/8e25cf9c-64dd-45ce-bb67-9565f20a35db

import Mathlib
import Definitions.hex_97.hex_04.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshRegMax
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_2b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_EnergyStep
import Definitions.hex_24.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncSmooth
import Theorems.hex_66.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_contDiffAt_regMax_trunc_04b413eb85b2
import Theorems.hex_55.hex_16.Thm_ReciprocityTheory_AnForm_A_regMaxLevi_thm
import Theorems.hex_a4.hex_02.Thm_ReciprocityTheory_AnForm_A_regMax_thm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open scoped ContDiff
open ReciprocityTheory.AnForm (levi levi_add_smul levi_congr)
open ReciprocityTheory.AnForm.A (regMax regMax_thm regMaxLevi_thm)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh pot_contDiffAt_two)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {D : ℕ} {O : Set (Fin D → ℂ)} (hO : IsOpen O) {f a : (Fin D → ℂ) → ℝ}
    {y : Fin D → ℂ} (hy : y ∈ O) (c : ℝ) {η : ℝ} (hη : 0 < η) (hf : ContDiffAt ℝ 2 f y)
    (ha : ContDiffOn ℝ 2 a O) (w : Fin D → ℂ) (h1 : 0 ≤ levi f y w)
    (h2 : 0 ≤ levi (fun z => f z + a z) y w) :
    0 ≤ levi (fun z => f z + (regMax η ![a z, c] - η)) y w := by
  have haAt : ContDiffAt ℝ 2 a y := ha.contDiffAt (hO.mem_nhds hy)
  have hT := contDiffAt_regMax_trunc (WithTop.coe_le_coe.mpr le_top) c hη haAt
  have e1 : levi (fun z => f z + (regMax η ![a z, c] - η)) y w =
      levi f y w + 1 * levi (fun z => regMax η ![a z, c] - η) y w := by
    rw [← levi_add_smul 1 hf hT w]
    simp only [one_mul]
  have e2 : levi (fun z => regMax η ![a z, c] - η) y w =
      levi (fun z => regMax η (fun j => (![a, fun _ => c] : Fin 2 → (Fin D → ℂ) → ℝ) j z)) y w := by
    have : (fun z => regMax η ![a z, c] - η) =
        fun z => regMax η (fun j => (![a, fun _ => c] : Fin 2 → (Fin D → ℂ) → ℝ) j z) + (-η) := by
      funext z
      rw [sub_eq_add_neg]
      congr 2
      funext j
      fin_cases j <;> rfl
    rw [this, levi_add_const]
  have e3 : levi (fun z => f z + a z) y w = levi f y w + 1 * levi a y w := by
    rw [← levi_add_smul 1 hf haAt w]
    simp only [one_mul]
  have hR := regMaxLevi_thm D (Fin 2) η O ![a, fun _ => c] hO hη
    (fun j => by
      fin_cases j
      · exact ha
      · exact contDiffOn_const) y hy w (-levi f y w)
    (fun j => by
      fin_cases j
      · show -levi f y w ≤ levi a y w
        linarith
      · show -levi f y w ≤ levi (fun _ => c) y w
        rw [levi_const]
        linarith)
  rw [e1, e2]
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
