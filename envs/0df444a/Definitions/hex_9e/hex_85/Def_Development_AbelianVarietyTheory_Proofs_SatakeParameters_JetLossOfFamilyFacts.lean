-- Prove2me | Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetLossOfFamilyFacts
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetLossOfFamilyFacts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:00:17.956487+00:00
-- url     : https://prove2.me/theorems/9e85b2ed-5d04-561f-bda0-a74a9fe4d50c
-- title:
--   Jet Loss Of Family Facts
-- statement:
--   Definitions and structural lemmas for Jet Loss Of Family Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/JetLossOfFamilyFacts.lean

import Mathlib
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypotheses
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJetsOfTranslateJets
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Definitions.hex_75.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShape
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotDivLatMulLatHomAt
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepsSupOfFiniteQuot
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexMapNsmulComapEqAbsNormDet
import Definitions.hex_fb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbeddingStatement
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypothesesProofStatement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_CharValCompare_intAt_sum
import Theorems.hex_b1.hex_26.Thm_GlobalTheory_LiftTypePrime_Jets_intAt_mul
import Theorems.hex_4c.hex_76.Thm_GlobalTheory_LiftTypePrime_Jets_intAt_of_isIntegral
import Theorems.hex_d0.hex_eb.Thm_GlobalTheory_LiftTypePrime_Jets_intAt_sum
import Theorems.hex_e6.hex_92.Thm_GlobalTheory_LiftTypePrime_Jets_isIntegral_exp
import Theorems.hex_c2.hex_95.Thm_PI_SqPairLocal_intAt_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.MomT
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recSeam HostTie AnTie badS)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.LiftTypePrime.Jets (intAt_mul intAt_sum intAt_of_isIntegral isIntegral_exp)
open GlobalTheory.MomT.CosetSum
noncomputable section
namespace GlobalTheory.DatumJets
section Int
variable {p : ℕ} [Fact p.Prime] {lam : TaylorLogMetric.Qbar →+* ℂ_[p]}
end Int
section Idx
variable {X : Fields} {a b : ℕ}
end Idx
end GlobalTheory.DatumJets


