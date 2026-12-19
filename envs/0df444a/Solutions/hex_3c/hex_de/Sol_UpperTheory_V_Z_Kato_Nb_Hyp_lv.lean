-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Nb.Hyp.lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T18:17:15.441494+00:00
-- url     : https://prove2.me/submissions/6907742b-0675-41ca-a06b-7585d5b45fcc

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_1c.hex_e0.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_right
import Theorems.hex_be.hex_39.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mul_right
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e9.hex_25.Thm_Formalism_IrreducibleCountingLemmas_Z_BN_Kills_mul_right
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_18.hex_d1.Thm_GlobalTheory_Mem_Th_AdmE_mul_right
import Theorems.hex_ef.hex_10.Thm_GlobalTheory_PerfectPairing_Val_mul_right
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Nb
namespace UpperTheory.V.Z.Kato.Nb
namespace Hyp
theorem _root_.solution {l N c d : ℕ} {g : SL(2, ℤ)} (H : Hyp l N c d g) (hl : l ≠ 0) (hN : N ≠ 0) {M L : ℕ} (hM : M = N * l ^ L) :
    Lv c d M := by
  subst hM
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero hN (pow_ne_zero _ hl)), ?_, ?_⟩
  · have h1 : c.Coprime l := Nat.Coprime.coprime_dvd_right (Dvd.intro (6 * N) (by ring)) H.cc
    have h2 : c.Coprime N := Nat.Coprime.coprime_dvd_right (Dvd.intro_left (6 * l) rfl) H.cc
    exact Nat.Coprime.mul_right h2 (Nat.Coprime.pow_right L h1)
  · have h1 : d.Coprime l := Nat.Coprime.coprime_dvd_right (Dvd.intro (6 * N) (by ring)) H.cd
    have h2 : d.Coprime N := Nat.Coprime.coprime_dvd_right (Dvd.intro_left (6 * l) rfl) H.cd
    exact Nat.Coprime.mul_right h2 (Nat.Coprime.pow_right L h1)
end Hyp
end UpperTheory.V.Z.Kato.Nb
