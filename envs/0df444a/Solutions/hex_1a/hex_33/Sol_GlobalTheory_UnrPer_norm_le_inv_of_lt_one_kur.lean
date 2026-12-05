-- Prove2me | solution 1 for GlobalTheory.UnrPer.norm_le_inv_of_lt_one_kur
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:34:53.15223+00:00
-- url     : https://prove2.me/submissions/152063a2-5def-4af8-a97b-8ac3cb00865f

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
import Theorems.hex_af.hex_83.Thm_Formalism_MainNotions_N_PreambleDegrees_Loc_norm_Kur_zpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
open GlobalTheory GlobalTheory.UnrPer
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime]
theorem solution (c : ↥(MaximalUnramifiedExtension l)) (hc : ‖(c : Om l)‖ < 1) :
    ‖(c : Om l)‖ ≤ (l : ℝ) ^ (-(1 : ℤ)) := by
  by_cases h0 : (c : Om l) = 0
  · rw [h0, norm_zero]; positivity
  obtain ⟨k, hk⟩ := Formalism.MainNotions.N.PreambleDegrees.Loc.norm_Kur_zpow c.2 h0
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.out.one_lt
  rw [hk] at hc ⊢
  have hk0 : k < 0 := by
    by_contra hk0
    push_neg at hk0
    exact absurd hc (not_lt.2 (one_le_zpow₀ hl1.le hk0))
  exact zpow_le_zpow_right₀ hl1.le (by omega)
