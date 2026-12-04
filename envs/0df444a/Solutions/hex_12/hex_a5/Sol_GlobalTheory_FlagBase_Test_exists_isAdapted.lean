-- Prove2me | solution 1 for GlobalTheory.FlagBase.Test.exists_isAdapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:55:55.931921+00:00
-- url     : https://prove2.me/submissions/82ccf95b-f670-478c-b385-4ff8a82b6146

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Theorems.hex_92.hex_c6.Thm_GlobalTheory_FlagBase_Test_isAdapted_rank_three
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AutInhab_exists_signature


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.Test
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.FlagBase.Test
theorem _root_.solution : ∃ (I I₀ : AutInst) (e : I₀.E ≃+* I.E) (xf : I.Gf)
    (S : Fin 2 → Submodule (𝓞 I.E) (Fin I.n → I.E)) (Λ : ∀ _ : Fin 1, Submodule (𝓞 I.E) (Fin 1 → I.E))
    (x₀ : I₀.Gf) (T T' : ∀ _ : Fin 1, Matrix (Fin I.n) (Fin 1) I.E) (T₀ : Matrix (Fin I.n) (Fin I₀.n) I.E),
    I.n = 3 ∧ I₀.n = 1 ∧ IsAdapted I I₀ e xf (a := 1) (fun _ => 1) S Λ x₀ T T' T₀ := by
  obtain ⟨I, -⟩ := exists_signature 0 0
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, isAdapted_rank_three I.cm⟩
end GlobalTheory.FlagBase.Test
