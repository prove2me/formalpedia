-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.mem_strIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:35.428424+00:00
-- url     : https://prove2.me/submissions/f4cb957e-b4b4-4af1-9312-8a2083997f99

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_51.hex_90.Thm_GlobalTheory_Amp_StabHaar_strIn_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (β : Fin r → ℕ) (A : Matrix (Fin r) (Fin r) ℂ) (hA : ∀ a b, ¬ (a < b ∧ β a = β b) → A a b = 0) :
    A ∈ Set.range (strIn β) := by
  refine ⟨fun p => A p.1.1.1 p.1.1.2, ?_⟩
  ext a b
  rw [strIn_apply]
  split_ifs with h
  · rfl
  · exact (hA a b h).symm
end GlobalTheory.Amp.StabHaar
