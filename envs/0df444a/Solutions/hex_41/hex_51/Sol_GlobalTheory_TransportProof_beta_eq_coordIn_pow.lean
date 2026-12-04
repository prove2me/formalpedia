-- Prove2me | solution 1 for GlobalTheory.TransportProof.beta_eq_coordIn_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:18:38.820438+00:00
-- url     : https://prove2.me/submissions/307a8ca1-df22-40e8-8d0f-74c77e7f14a4

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_c2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCmCurveTorsionTransportSecondPeriod
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFMulPosPrincipal
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFieldExistsSqrtNegDiscrStatement
import Definitions.hex_14.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealNormEqFiniteIdeleModuleStatement
import Definitions.hex_f8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRatStatement
import Definitions.hex_f9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModFFiniteIdeleUpToExtensionStatement
import Definitions.hex_87.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCMTypeOfEmbeddingsCardEqFinrankStatement
import Definitions.hex_f6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormGaloisConjHeckeCharacterFinitePartEqOneStatement
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumCoordinateIsAlgebraicStatement
import Definitions.hex_fc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjToricPeriodCoordinateSumOverClassesStatement
import Definitions.hex_42.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquidistributedIdealClassesOfHilbertClassFieldJStatement
import Definitions.hex_51.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertClassFieldLatticeTransport
import Theorems.hex_08.hex_39.Thm_GlobalTheory_CMVal_beta_eq
import Theorems.hex_73.hex_d6.Thm_GlobalTheory_ToricTransport_coordIn_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn coordIn_div)
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.TransportProof
namespace GlobalTheory.TransportProof
theorem _root_.solution (E : Type) [Field E] [NumberField E] {I : Type} [Fintype I] (d s : ℕ) (κ : I → ℕ)
    (Ω T : ℂ) (Λ : PeriodPair) (h : Ω ^ 12 = latDisc Λ) : beta E d s κ Λ T = coordIn E d s κ Ω T ^ 12 := by
  rw [beta_eq, coordIn, div_pow, ← h, ← pow_mul, ← pow_mul, mul_comm 12]
end GlobalTheory.TransportProof
