-- Prove2me | solution 1 for GlobalTheory.TameLabel.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:31:32.152123+00:00
-- url     : https://prove2.me/submissions/b8b066d2-7384-44ce-a842-62b006dd596e

import Mathlib
import Definitions.hex_6a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsCharOne
import Definitions.hex_62.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalCharacterFormula
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameLabelsOfGenerator
import Theorems.hex_ce.hex_0b.Thm_GlobalTheory_TameLabel_teichU_val
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_TameLabel_theta_gen_pow
import Theorems.hex_2c.hex_f0.Thm_GlobalTheory_TameLabel_zpowers_top_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_f3.hex_6c.Thm_GlobalTheory_GLq_LabelDet_theta_gen_pow
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_78.hex_02.Thm_GlobalTheory_GoodCharsCompare_exists_unit_of_pow
import Theorems.hex_0e.hex_f0.Thm_GlobalTheory_GoodCharsCompare_unit_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters GlobalTheory.ParamLabel
open GlobalTheory GlobalTheory.TameLabel
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TameLabel
theorem _root_.solution (L : GlobalTheory.GLq.LabelDatum p) : ∃ g : (ZMod p)ˣ, orderOf g = p - 1 ∧
    ∀ (χ : (ZMod p)ˣ →* ℂˣ) (a : (ZMod p)ˣ), LabelsTame L χ a ↔ χ g = teichU L a := by
  have ho := L.gen_order 1 one_pos
  obtain ⟨g, hg⟩ := GlobalTheory.GoodCharsCompare.exists_unit_of_pow (g := p) (y := L.gen 1)
    (by rw [← ho, pow_orderOf_eq_one])
  have hog : orderOf g = p - 1 := by
    rw [← hg, pow_one] at ho
    rw [← ho, ← orderOf_units]
    exact (orderOf_injective (algebraMap (ZMod p) (Fbar p)).toMonoidHom
      (algebraMap (ZMod p) (Fbar p)).injective _).symm
  have hval : ∀ (a : (ZMod p)ˣ) (n : ℕ), GlobalTheory.GLq.thetaOf L 1 (algebraMap (ZMod p) (Fbar p) (a : ZMod p))
      (algebraMap (ZMod p) (Fbar p) ((g ^ n : (ZMod p)ˣ) : ZMod p)) = ((teichU L a : ℂˣ) : ℂ) ^ n := by
    intro a n
    rw [Units.val_pow_eq_pow_val, map_pow, teichU_val]
    have := theta_gen_pow L (GlobalTheory.GoodCharsCompare.unit_pow a) n
    rw [← hg] at this
    exact this
  refine ⟨g, hog, fun χ a => ⟨fun h => ?_, fun h u => ?_⟩⟩
  · have := hval a 1
    rw [pow_one, pow_one, h g] at this
    exact Units.ext this
  · have hu : u ∈ Subgroup.zpowers g := by rw [(zpowers_top_iff g).2 hog]; trivial
    obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers).2 hu
    rw [hval, map_pow, h, Units.val_pow_eq_pow_val]
end GlobalTheory.TameLabel
