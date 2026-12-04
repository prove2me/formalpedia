-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.detNorm_eq_one_of_mem_autGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:05.659133+00:00
-- url     : https://prove2.me/submissions/6c3ebddc-77c3-413f-9617-807aa5588763

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_d4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAut
import Theorems.hex_d5.hex_8f.Thm_GlobalTheory_FlagBase_Test_latAt_aut_mul
import Theorems.hex_51.hex_fb.Thm_GlobalTheory_LatFacts_lattice_facts
import Theorems.hex_52.hex_8b.Thm_GlobalTheory_OrbitTerm_detNorm_oneInf
import Theorems.hex_91.hex_9e.Thm_GlobalTheory_OrbitTerm_detNorm_pos_of_mem_autGL
import Theorems.hex_21.hex_27.Thm_GlobalTheory_OrbitTerm_mul_oneInf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory GlobalTheory.OrbitTerm
open MeasureTheory NumberField Matrix Finset
open MeasureTheory NumberField Matrix Finset
namespace GlobalTheory.OrbitTerm
namespace _root_.GlobalTheory.OrbitTerm
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E],
    IsTotallyComplex E → ∀ (j : ℕ) (Λ : Submodule (𝓞 E) (Fin j → E)), Submodule.IsLattice E Λ →
      ∀ γ ∈ _root_.GlobalTheory.FlagMeas.autGL E j Λ, _root_.GlobalTheory.FlagMeas.detNorm E j γ = 1 := by
  intro E _ _ hE j Λ hΛ γ hγ
  obtain ⟨κ, hκ, hcov⟩ := (_root_.GlobalTheory.LatFacts.lattice_facts E hE j).1 Λ hΛ
  have hpos := _root_.GlobalTheory.OrbitTerm.detNorm_pos_of_mem_autGL hγ
  have h1 := (hcov γ hpos).2.1
  have h2 := (hcov (_root_.GlobalTheory.OrbitTerm.oneInf E j) (by
    rw [_root_.GlobalTheory.OrbitTerm.detNorm_oneInf]; exact one_pos)).2.1
  rw [_root_.GlobalTheory.OrbitTerm.detNorm_oneInf, div_one] at h2
  have hmul := _root_.GlobalTheory.FlagBase.Test.latAt_aut_mul E j Λ hγ (_root_.GlobalTheory.OrbitTerm.oneInf E j)
  rw [_root_.GlobalTheory.OrbitTerm.mul_oneInf] at hmul
  rw [hmul, h2] at h1
  field_simp at h1
  linarith
end _root_.GlobalTheory.OrbitTerm
end GlobalTheory.OrbitTerm
