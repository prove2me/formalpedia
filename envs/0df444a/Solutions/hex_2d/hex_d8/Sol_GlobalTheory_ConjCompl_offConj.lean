-- Prove2me | solution 1 for GlobalTheory.ConjCompl.offConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:39:39.29861+00:00
-- url     : https://prove2.me/submissions/da40bb91-adc4-4558-8800-a33c153695d6

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugatePlacesProductIdealProperOddCoprime
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NeZeroOfIsIdemAt
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_ba.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryIdempotentInIntegralClosure
import Theorems.hex_00.hex_30.Thm_GlobalTheory_ConjCompl_prod_mem_clos
import Theorems.hex_44.hex_ee.Thm_GlobalTheory_ConjCompl_prod_one_sub
import Theorems.hex_0b.hex_71.Thm_GlobalTheory_ConjCompl_finPart_one_sub_cA_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_dd.hex_aa.Thm_Formalism_FourierDecayAlt_P_Sz2_prod_one_sub
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_eb.hex_44.Thm_GlobalTheory_LiftIdeal_conjI_eq_map
import Theorems.hex_c8.hex_9d.Thm_GlobalTheory_LiftIdeal_map_ne
import Theorems.hex_ab.hex_4c.Thm_GlobalTheory_PlaceVec_idem_eq_zero_of_sum
import Theorems.hex_40.hex_d7.Thm_GlobalTheory_PlaceVec_isIdemAt_inj
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_PlaceVec_natCast_mul_eq_zero
import Theorems.hex_6b.hex_56.Thm_GlobalTheory_PlaceVec_splitIdem_eq_or


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.ConjCompl
variable {D : D7}
namespace GlobalTheory.ConjCompl
theorem _root_.solution : ∀ (D : D7) (Pg Q : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D), IsIdemSum e (Pg ∪ Q) →
    finPart D (1 - cA D e) ∈ AddSubgroup.closure {y | ∃ a ∈ intAf D.host.F, ∃ x : 𝓞 D.host.E,
      x ∈ GlobalTheory.LiftLevel.liftI Pg Q ∧ y = a ⊗ₜ[D.host.F] (x : D.host.E)} := by
  intro D Pg Q e he
  have he' := he
  obtain ⟨⟨es, hes, rfl⟩, h0⟩ := he
  have hz : ∀ i ∈ Pg ∪ Q, ∀ j ∈ Pg ∪ Q, es i * cA D (es j) = 0 := by
    have hsum : ∑ x ∈ (Pg ∪ Q) ×ˢ (Pg ∪ Q), es x.1 * cA D (es x.2) = 0 := by
      rw [Finset.sum_product, ← h0, map_sum, Finset.sum_mul_sum]
    have hall := GlobalTheory.PlaceVec.idem_eq_zero_of_sum (A := AE D) GlobalTheory.PlaceVec.natCast_mul_eq_zero
      (fun x : Formalism.L2.DIV.Pl D.host.E × Formalism.L2.DIV.Pl D.host.E => es x.1 * cA D (es x.2)) ((Pg ∪ Q) ×ˢ (Pg ∪ Q))
      (fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
        show es x.1 * cA D (es x.2) * (es x.1 * cA D (es x.2)) = es x.1 * cA D (es x.2)
        rw [mul_mul_mul_comm, ← map_mul, (hes _ h1).1.1, (hes _ h2).1.1]) hsum
    exact fun i hi j hj => hall (i, j) (Finset.mem_product.2 ⟨hi, hj⟩)
  have horth : ∀ i ∈ Pg ∪ Q, ∀ j ∈ Pg ∪ Q, i ≠ j → cA D (es i) * cA D (es j) = 0 := by
    intro i hi j hj hij
    rcases GlobalTheory.PlaceVec.splitIdem_eq_or (hes i hi).1 (hes j hj).1 (hz i hi j hj) (hz j hj i hi) with e | e
    · exact absurd (GlobalTheory.PlaceVec.isIdemAt_inj (hes i hi) (by rw [e]; exact hes j hj)) hij
    · rw [← map_mul, e, map_zero]
  show finPart D _ ∈ clos D (GlobalTheory.LiftLevel.liftI Pg Q)
  rw [map_sum, ← prod_one_sub _ _ horth, map_prod]
  exact prod_mem_clos (Pg ∪ Q) _ (fun PP => conjI PP.asIdeal) fun PP hP =>
    finPart_one_sub_cA_mem (hes PP hP) (by rw [GlobalTheory.LiftIdeal.conjI_eq_map D]; exact GlobalTheory.LiftIdeal.map_ne he' hP hP)
end GlobalTheory.ConjCompl
