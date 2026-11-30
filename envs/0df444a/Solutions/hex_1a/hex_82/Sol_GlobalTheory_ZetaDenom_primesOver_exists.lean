-- Prove2me | solution 1 for GlobalTheory.ZetaDenom.primesOver_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:53:55.726537+00:00
-- url     : https://prove2.me/submissions/5bff3388-91d9-4971-a986-842016267d72

import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_52.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesMinPadicValBoundStatement
import Definitions.hex_40.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmValuesExponentLogSumLeStatement
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionMulPrimeWideIndicatorStatement
import Definitions.hex_7d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNarrowRayClassLFunctionTopWideIndicatorIffStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquivStatement
import Definitions.hex_1c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRatInPadicIntegersOfTwistedDifferenceStatement
import Definitions.hex_96.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorExponentLeOfIntegralStatement
import Definitions.hex_f7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinPadicValPowSubOneCoprimeEqClosedFormulaStatement
import Definitions.hex_81.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBoundsStatement
import Definitions.hex_00.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenominatorsCMFieldOfSiegelKlingenDel
import Theorems.hex_67.hex_e5.Thm_GlobalTheory_T_exists_finite_primes_over_prime_coprimality_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.ZetaDenom
namespace GlobalTheory.ZetaDenom
theorem _root_.solution {F : Type} [Field F] [NumberField F] (l : ℕ) (hl : l.Prime) :
    ∃ P : Finset (Ideal (𝓞 F)), (∀ 𝔭 ∈ P, 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ l ∣ Ideal.absNorm 𝔭) ∧
      ∀ I : Ideal (𝓞 F), CoprimeTo F (∏ 𝔭 ∈ P, 𝔭) I ↔ CoprimeTo F (Ideal.span {(l : 𝓞 F)}) I :=
  GlobalTheory.T.exists_finite_primes_over_prime_coprimality_equiv l hl
end GlobalTheory.ZetaDenom
