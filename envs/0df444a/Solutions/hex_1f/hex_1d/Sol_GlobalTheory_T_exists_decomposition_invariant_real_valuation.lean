-- Prove2me | solution 1 for GlobalTheory.T.exists_decomposition_invariant_real_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T16:33:10.429172+00:00
-- url     : https://prove2.me/submissions/90946a2b-755b-431b-ac05-1cb017c92334

import Mathlib
import Definitions.hex_f4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionInvariantRealValuation
import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDecompositionInvariantRealValuationStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9c.hex_e7.Thm_GlobalTheory_RecOne_exists_real_valuation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∃ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ x ∈ A) ∧ (∀ s ∈ Dec (F := ℚ) A, ∀ x : Ω, v (s x) = v x) ∧ 0 < v (l : Ω) ∧ v (l : Ω) < 1 := by
  first | (exact @GlobalTheory.RecOne.exists_real_valuation) | (exact GlobalTheory.RecOne.exists_real_valuation) | (intros; apply GlobalTheory.RecOne.exists_real_valuation  <;> assumption)
end _root_.GlobalTheory.T
