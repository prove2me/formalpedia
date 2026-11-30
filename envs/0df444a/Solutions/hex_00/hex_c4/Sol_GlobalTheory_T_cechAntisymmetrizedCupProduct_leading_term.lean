-- Prove2me | solution 1 for GlobalTheory.T.cechAntisymmetrizedCupProduct_leading_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T21:04:17.969612+00:00
-- url     : https://prove2.me/submissions/38280662-b3be-418e-ac65-5bd61ac25739

import Mathlib
import Definitions.hex_f8.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAntisymmetrizedCupProductLeadingTerm
import Definitions.hex_bc.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFlatLift
import Definitions.hex_3a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAntisymmetrizedCupProductLeadingTermStatement
import Theorems.hex_c4.hex_34.Thm_GlobalTheory_DI_PhiLead_leading_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DI
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [CommRing K] {V : Type} [AddCommGroup V] [Module K V] {ι : Type} [LinearOrder ι] (p : ℕ) (f : ι → V →+ V) (h : ι → ι → V →+ K), (∀ (a : ℕ) (v : Fin a → V) (j : ι), alt f h a v {j} = ((-1 : ℤ) ^ a * (a.factorial : ℤ)) • ExteriorAlgebra.ιMulti K a (fun k => f j (v k))) ∧ ∀ (Φ : ExteriorAlgebra K V →+ (Finset ι → ExteriorAlgebra K V)) (j : ι) (γ : ExteriorAlgebra K V →+* ExteriorAlgebra K V), IsPhi p f h Φ → IsGamma p (f j) γ → ∀ a, ∀ x ∈ forms (Set.univ : Set K) (Set.univ : Set V) a, Φ x {j} = ((-1 : ℤ) ^ a * (a.factorial : ℤ)) • γ x := by
  first | exact @GlobalTheory.DI.PhiLead.leading_term | exact GlobalTheory.DI.PhiLead.leading_term | (intros; apply GlobalTheory.DI.PhiLead.leading_term <;> assumption)
end _root_.GlobalTheory.T
