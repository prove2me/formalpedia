-- Prove2me | solution 1 for GlobalTheory.OddHalfProduct.iso_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:06:25.79294+00:00
-- url     : https://prove2.me/submissions/d3c5a16c-b0c2-40a8-b130-cb5505443a94

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_af.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProduct
import Theorems.hex_cb.hex_a2.Thm_GlobalTheory_OddHalfProduct_sg_zero
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_44.hex_70.Thm_Formalism_L2_Th1_F_isogenySigma
import Theorems.hex_8c.hex_2e.Thm_Formalism_L2_Th1_F_sgStarAdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.OddHalfProduct
open Formalism.L2.Th1.F
namespace GlobalTheory.OddHalfProduct
theorem _root_.solution (L : PeriodPair) (n : ℕ) (S : Finset ℂ) (hn : (n : ℂ) ≠ 0) (hst : MulStable L n)
    (hS : IsKerReps L n S) (hev : Even S.card) (w : ℂ) :
    (∏ P ∈ S, sgStar L P ^ 2) * sgStar L (n * w) ^ 2
      = (n : ℂ) ^ 2 * (sgStar L w ^ 2 * ∏ P ∈ S, (sgStar L (w + P) * sgStar L (w - P))) := by
  by_cases hw : w ∈ L.lattice
  · rw [sg_zero L (hst w hw), sg_zero L hw]; ring
  · have hI := isogenySigma L n S hn hst hS w hw
    have h2 : ∏ P ∈ S, (sgStar L (w + P) * sgStar L (w - P))
        = ∏ P ∈ S, ((-1) * (sgStar L w ^ 2 * sgStar L P ^ 2 * (L.weierstrassP w - L.weierstrassP P))) :=
      Finset.prod_congr rfl (fun P hP => by rw [sgStarAdd L w P hw (hS.1 P hP).2]; ring)
    rw [h2]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, hev.neg_one_pow]
    rw [hI]; ring
end GlobalTheory.OddHalfProduct
