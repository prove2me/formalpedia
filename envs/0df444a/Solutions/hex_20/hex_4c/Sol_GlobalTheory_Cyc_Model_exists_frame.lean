-- Prove2me | solution 1 for GlobalTheory.Cyc.Model.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:16:35.076355+00:00
-- url     : https://prove2.me/submissions/9d29e942-cc45-4e7d-ace8-586d945dcc08

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Theorems.hex_87.hex_c3.Thm_GlobalTheory_Cyc_Model_chi_val
import Theorems.hex_c7.hex_99.Thm_GlobalTheory_Cyc_Model_isCyc_chi
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_Cyc_Model_chi_cont
import Theorems.hex_4d.hex_60.Thm_GlobalTheory_Cyc_Model_exists_isGen
import Theorems.hex_f9.hex_1b.Thm_GlobalTheory_Cyc_Model_chi_Hinf
import Theorems.hex_4b.hex_52.Thm_GlobalTheory_Cyc_Model_pow_lt_first_radius
import Theorems.hex_7e.hex_3f.Thm_GlobalTheory_Cyc_Model_chiC_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Model
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.Model
theorem _root_.solution {m : ℕ} (h : Lev l m) :
    ∃ g, Frame chi (base l) m (Utw (l := l)) g ∧ Utw g ≠ 1 := by
  obtain ⟨g, hg⟩ := exists_isGen (isCyc_chi (l := l)) h.1
  have hn : ‖(Utw g - 1) 0 0‖ = (l : ℝ) ^ (-(m : ℤ)) := by
    rw [← hg.2, ← PadicComplex.norm_extends' l ((chi g : ℚ_[l]) - 1)]
    congr 1
    change chiC chi 1 g - 1 = algebraMap ℚ_[l] (PadicComplex l) ((chi g : ℚ_[l]) - 1)
    simp [chiC]
  refine ⟨g, ⟨hg, fun a b => ?_, fun σ _ a b => ⟨?_, ?_⟩, fun σ _ τ _ => ?_, fun σ hσ => ?_, fun a b => ?_⟩, ?_⟩
  · refine Continuous.continuousOn ?_
    simp only [Utw, chiC, zpow_one]
    exact (continuous_algebraMap ℚ_[l] (PadicComplex l)).comp chi_cont
  · exact ⟨_, IntermediateField.algebraMap_mem _ (chi σ : ℚ_[l]), (chiC_one σ).symm⟩
  · change ‖chiC chi 1 σ‖ ≤ 1
    rw [chiC_one, PadicComplex.norm_extends', chi_val]
    exact (chiZ σ : ℤ_[l]).2
  · ext a b; simp [Utw, chiC, Matrix.mul_apply]
  · ext a b
    have := chi_Hinf isCyc_chi _ hσ
    rw [Subsingleton.elim a b]
    simp [Utw, chiC, this]
  · rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hn]; exact pow_lt_first_radius h
  · intro h1
    rw [h1, sub_self, Matrix.zero_apply, norm_zero] at hn
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    exact absurd hn (zpow_pos this _).ne
end GlobalTheory.Cyc.Model
