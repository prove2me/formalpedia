-- Prove2me | solution 1 for UpperTheory.Lit.Cas.exists_radius_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:21:16.849729+00:00
-- url     : https://prove2.me/submissions/822973d3-9799-4e5a-9358-c6feb2609a7d

import Mathlib
import Definitions.hex_44.hex_c7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_CasselmanSuffTemp
import Definitions.hex_96.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeSpectralOfStrictExponent
import Definitions.hex_40.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientHeckeDecay
import Definitions.hex_2f.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableOfHeckeSpectral
import Definitions.hex_7a.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_GlnSuff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel GlobalTheory.CompanionTheory.CoeffBound
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Cas
namespace UpperTheory.Lit.Cas
theorem _root_.solution {q p : ℝ} (hq : 1 < q) (hp : 2 < p) (a : ℕ) (ha : 0 < a) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ q ^ (-((a : ℝ) / 2)) < ρ ∧ q ^ a * ρ ^ p < 1 := by
  have hq0 : 0 < q := by linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : (0 : ℝ) < (2 + p) / 2 := by linarith
  refine ⟨q ^ (-((a : ℝ) / ((2 + p) / 2))), (Real.rpow_pos_of_pos hq0 _).le, ?_, ?_⟩
  · refine Real.rpow_lt_rpow_of_exponent_lt hq (neg_lt_neg ?_)
    exact div_lt_div_of_pos_left ha' (by norm_num) (by linarith)
  · rw [← Real.rpow_mul hq0.le, ← Real.rpow_natCast, ← Real.rpow_add hq0]
    refine Real.rpow_lt_one_of_one_lt_of_neg hq ?_
    have : (a : ℝ) < (a : ℝ) / ((2 + p) / 2) * p := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hs]
      exact mul_lt_mul_of_pos_left (by linarith) ha'
    linarith
end UpperTheory.Lit.Cas
