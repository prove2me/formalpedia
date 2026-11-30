-- Prove2me | solution 1 for GlobalTheory.Amp.Swap.uEmb_mul_pOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:25:46.533327+00:00
-- url     : https://prove2.me/submissions/1008e07f-3b33-40b9-baf9-5481a75c8992

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_33.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UEmbMulPEl
import Theorems.hex_8a.hex_62.Thm_GlobalTheory_Amp_Swap_uEmb_mul_pEl
import Theorems.hex_27.hex_7a.Thm_GlobalTheory_Amp_Swap_skew_skewAct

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
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Swap
open GlobalTheory.Amp.Rad GlobalTheory.Amp.UEmb
variable {k r : ℕ}
namespace GlobalTheory.Amp.Swap
theorem _root_.solution (u : Matrix (Fin r) (Fin r) ℂ) (hu : IsUnit u.det) (q : PPar k r) :
    uEmb k r u * pOf k r q = pOf k r (parAct u q) * uEmb k r u := by
  have h := skew_skewAct u q.2
  unfold pOf
  rw [uEmb_mul_pEl u hu]
  congr 2
  exact h.symm
end GlobalTheory.Amp.Swap
