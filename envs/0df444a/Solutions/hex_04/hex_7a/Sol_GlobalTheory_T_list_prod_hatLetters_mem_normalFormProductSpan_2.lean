-- Prove2me | solution 2 for GlobalTheory.T.list_prod_hatLetters_mem_normalFormProductSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:25:27.781681+00:00
-- url     : https://prove2.me/submissions/3ab53fda-d82b-4afe-b80b-f3147f0f41df

import Mathlib
import Definitions.hex_0f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ListProdHatLettersMemNormalFormProductSpan
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ListProdHatLettersMemNormalFormProductSpanStatement
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_06.hex_11.Thm_GlobalTheory_HatNF_hats_prod_mem_nfSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P : M.Par) (A : Type) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (d : Q.NFData P A), HatHyp d → ∀ (T : Set A) (a : ℕ), (∀ X ∈ hats d.L, X ∈ nfSpan d T 0 a 1) → ∀ H : List A, (∀ h ∈ H, h ∈ hats d.L) → H.prod ∈ nfSpan d T 0 (a * H.length) H.length := by
  first | exact @GlobalTheory.HatNF.hats_prod_mem_nfSpan | exact GlobalTheory.HatNF.hats_prod_mem_nfSpan | (intros; apply GlobalTheory.HatNF.hats_prod_mem_nfSpan <;> assumption)
end _root_.GlobalTheory.T
