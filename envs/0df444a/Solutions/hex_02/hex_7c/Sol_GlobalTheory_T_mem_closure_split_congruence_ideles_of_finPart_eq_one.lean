-- Prove2me | solution 1 for GlobalTheory.T.mem_closure_split_congruence_ideles_of_finPart_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:01:31.40598+00:00
-- url     : https://prove2.me/submissions/eaca4eb8-ac11-4a06-9252-58aeecd65245

import Mathlib
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_f8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOneStatement
import Theorems.hex_83.hex_3a.Thm_GlobalTheory_HeckeSplitGen_mem_closure_grpHF_of_finPart_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (N : ℕ), 0 < N → ∀ z : (AF F ⊗[F] E)ˣ, finPartF F E (z : AF F ⊗[F] E) = 1 → z ∈ closure (GlobalTheory.HeckeSplitGen.grpHF σ N : Set (AF F ⊗[F] E)ˣ) := by
  first | exact @GlobalTheory.HeckeSplitGen.mem_closure_grpHF_of_finPart_eq_one | exact GlobalTheory.HeckeSplitGen.mem_closure_grpHF_of_finPart_eq_one | (intros; apply GlobalTheory.HeckeSplitGen.mem_closure_grpHF_of_finPart_eq_one <;> assumption)
end _root_.GlobalTheory.T
