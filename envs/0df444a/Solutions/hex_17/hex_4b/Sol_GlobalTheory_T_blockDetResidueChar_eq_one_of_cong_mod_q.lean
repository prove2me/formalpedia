-- Prove2me | solution 1 for GlobalTheory.T.blockDetResidueChar_eq_one_of_cong_mod_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T04:58:56.008486+00:00
-- url     : https://prove2.me/submissions/7f6f987b-2aa7-47ba-a07b-4f997103ad5d

import Mathlib
import Definitions.hex_31.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockDetResidueCharEqOneOfCongModQ
import Mathlib
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_12.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedK1BlockDecomposition
import Definitions.hex_37.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockDetResidueCharEqOneOfCongModQStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_2a.hex_42.Thm_GlobalTheory_LamQBCong_lamQB_eq_one_of_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (kj n N : ℕ) (g : HomE E N N), n ≤ N → (∀ x ∈ stdAt E N P, (qOf P : E)⁻¹ • (g x - x) ∈ stdAt E N P) → LocE.lamQB ξ kj n g = 1 := by
  first | exact @GlobalTheory.LamQBCong.lamQB_eq_one_of_cong | exact GlobalTheory.LamQBCong.lamQB_eq_one_of_cong | (intros; apply GlobalTheory.LamQBCong.lamQB_eq_one_of_cong <;> assumption)
end _root_.GlobalTheory.T
