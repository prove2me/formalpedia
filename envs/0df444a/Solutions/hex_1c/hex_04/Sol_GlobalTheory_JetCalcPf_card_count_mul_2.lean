-- Prove2me | solution 2 for GlobalTheory.JetCalcPf.card_count_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:00:57.55348+00:00
-- url     : https://prove2.me/submissions/e60ceecb-354b-48ac-b9a9-92496ddeb50a

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_96.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqFactorialSmulStatement
import Definitions.hex_4d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingProdEqZeroOfLongStatement
import Definitions.hex_ce.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardMultisetWordsMulFactorialStatement
import Definitions.hex_e7.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingReprMulPowerSeriesStatement
import Definitions.hex_e4.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCalculusStatement
import Theorems.hex_69.hex_35.Thm_GlobalTheory_T_card_multiset_words_mul_factorial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatJet.An
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical
open GlobalTheory GlobalTheory.JetCalcPf
namespace GlobalTheory.JetCalcPf
theorem _root_.solution {I : Type} [Fintype I] (k : ℕ) (ν : I → ℕ) (hν : ∑ i, ν i = k) :
    (Finset.univ.filter (fun s : Fin k → I => ∀ i, (List.ofFn s).count i = ν i)).card * ∏ i, (ν i).factorial
      = k.factorial :=
  GlobalTheory.T.card_multiset_words_mul_factorial k ν hν
end GlobalTheory.JetCalcPf
