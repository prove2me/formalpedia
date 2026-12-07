-- Prove2me | solution 1 for GlobalTheory.HoweR.fock_pack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:34:40.354591+00:00
-- url     : https://prove2.me/submissions/ce218e38-20f4-4ba5-aa16-34b92d66da88

import Mathlib
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_4b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionsLieRationalWeightsCommuteStatement
import Definitions.hex_de.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionIsLocallyBlockUnitaryStatement
import Definitions.hex_2c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSecondActionQuadraticIdentityModCoinvariantsStatement
import Definitions.hex_ca.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegTransposeFockSecondActionQuadraticModCoinvariStatement
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissibleStatement
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOStatement
import Definitions.hex_4c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoweQuotientFiniteLengthFockPolynomials
import Theorems.hex_0c.hex_54.Thm_GlobalTheory_T_fockAction_isLocallyBlockUnitary
import Theorems.hex_ad.hex_12.Thm_GlobalTheory_T_fockActions_lie_rationalWeights_commute
import Theorems.hex_0e.hex_49.Thm_GlobalTheory_T_fockCoinvariantKernel_stable_and_admissible
import Theorems.hex_b9.hex_6c.Thm_GlobalTheory_T_fockCoinvariants_highestWeightCyclic_multiplicityOne
import Theorems.hex_94.hex_83.Thm_GlobalTheory_T_fockSecondAction_quadraticIdentity_mod_coinvariants
import Theorems.hex_76.hex_e7.Thm_GlobalTheory_T_negTranspose_fockSecondAction_quadratic_mod_coinvariants


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR
namespace GlobalTheory.HoweR
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℂ), Pack (fockAct2 P Q R S) (coinv P Q R S x) := by
  intro P Q R S x
  obtain ⟨-, hLie, -, hWt, -⟩ := GlobalTheory.T.fockActions_lie_rationalWeights_commute P Q R S
  obtain ⟨hStab, hAdm⟩ := GlobalTheory.T.fockCoinvariantKernel_stable_and_admissible P Q R S x
  obtain ⟨α, β, hq⟩ := GlobalTheory.T.fockSecondAction_quadraticIdentity_mod_coinvariants P Q R S x
  obtain ⟨α', β', hqt⟩ := GlobalTheory.T.negTranspose_fockSecondAction_quadratic_mod_coinvariants P Q R S x
  refine ⟨⟨hLie, hWt, GlobalTheory.T.fockAction_isLocallyBlockUnitary P Q R S⟩, hStab, ⟨α, β, α', β', fun a b v _ => ⟨hq a b v, hqt a b v⟩⟩, hAdm, GlobalTheory.T.fockCoinvariants_highestWeightCyclic_multiplicityOne P Q R S x⟩
end GlobalTheory.HoweR
