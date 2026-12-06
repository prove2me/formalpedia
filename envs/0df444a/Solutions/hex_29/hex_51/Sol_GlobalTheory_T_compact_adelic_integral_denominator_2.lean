-- Prove2me | solution 2 for GlobalTheory.T.compact_adelic_integral_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:44.38447+00:00
-- url     : https://prove2.me/submissions/fe8b46c1-e9a0-478d-87d1-fb2ec2867b34

import Mathlib
import Definitions.hex_57.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicIntegralDenominator
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_40.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicIntegralDenominatorStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_54.hex_3c.Thm_GlobalTheory_CompanionTheory_AdeleDen_exists_common_denominator
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (Q : Set (Af E)), IsCompact Q →
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x : E, algebraMap E (Af E) x ∈ Q → ∃ r : 𝓞 E, (r : E) = D * x := by
  first | exact @GlobalTheory.CompanionTheory.AdeleDen.exists_common_denominator | exact GlobalTheory.CompanionTheory.AdeleDen.exists_common_denominator | (intros; apply GlobalTheory.CompanionTheory.AdeleDen.exists_common_denominator <;> assumption)
end _root_.GlobalTheory.T
