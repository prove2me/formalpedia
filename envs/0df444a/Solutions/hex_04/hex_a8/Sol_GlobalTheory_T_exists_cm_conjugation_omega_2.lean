-- Prove2me | solution 2 for GlobalTheory.T.exists_cm_conjugation_omega
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:23.137483+00:00
-- url     : https://prove2.me/submissions/a55d5360-a579-4e8d-a92b-f1a58b7bb73e

import Mathlib
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmConjugationOmega
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_f0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmConjugationOmegaStatement
import Theorems.hex_16.hex_23.Thm_GlobalTheory_MemN_exists_isCMConjOm_nData


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (nd : NData R H what₂), ∃ c : nd.Om ≃+* nd.Om, IsCMConjOm H.E nd.Om c := by
  first | exact @GlobalTheory.MemN.exists_isCMConjOm_nData | exact GlobalTheory.MemN.exists_isCMConjOm_nData | (intros; apply GlobalTheory.MemN.exists_isCMConjOm_nData <;> assumption)
end _root_.GlobalTheory.T
