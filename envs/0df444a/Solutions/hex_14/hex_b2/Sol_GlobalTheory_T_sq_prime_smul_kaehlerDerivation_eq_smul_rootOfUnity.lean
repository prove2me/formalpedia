-- Prove2me | solution 1 for GlobalTheory.T.sq_prime_smul_kaehlerDerivation_eq_smul_rootOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T19:38:55.547827+00:00
-- url     : https://prove2.me/submissions/205ac8e2-f449-40fc-8efd-2187df2f32ed

import Mathlib
import Definitions.hex_74.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqPrimeSmulKaehlerDerivationEqSmulRootOfUnity
import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_90.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqPrimeSmulKaehlerDerivationEqSmulRootOfUnityStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_05.hex_92.Thm_GlobalTheory_RecOne_l_sq_smul_dA_eq_smul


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ v : A, ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ z : A, IsPrimitiveRoot (z : Ω) (l ^ N) → ∃ y : A, ((l : A) ^ 2) • dA A v = y • dA A z := by
  first | exact @GlobalTheory.RecOne.l_sq_smul_dA_eq_smul | exact GlobalTheory.RecOne.l_sq_smul_dA_eq_smul | (intros; apply GlobalTheory.RecOne.l_sq_smul_dA_eq_smul <;> assumption)
end _root_.GlobalTheory.T
