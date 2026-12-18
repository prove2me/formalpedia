-- Prove2me | solution 1 for GlobalTheory.LevMuDet.exists_int_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:41:52.657482+00:00
-- url     : https://prove2.me/submissions/84c6fbe1-f124-448a-ab93-ad47f5f26a09

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_0f.hex_e2.Thm_Formalism_MainNotions_G_CmpJ_DetTie_Pinned_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevMuDet
open GlobalTheory.Mem.Col2 GlobalTheory.Mem.ReadEx GlobalTheory.Mem.LocTriv Formalism.L2.Host
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [Algebra F E] [Field F]
namespace GlobalTheory.LevMuDet
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {a : E} (ha : P.valuation E a = 1) :
    ∃ b : 𝓞 E, b ∉ P.asIdeal ∧ redP P a = Ideal.Quotient.mk P.asIdeal b ∧ P.valuation E (a - b) < 1 := by
  obtain ⟨r, s, hrs⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P a ha.le
  have hs : (s : 𝓞 E) ∉ P.asIdeal := s.2
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (redP P a)
  have h1 := reduction_spec P hs ((mul_comm _ _).trans hrs)
  rw [← hb, ← map_mul, Ideal.Quotient.eq] at h1
  have hlt : P.valuation E (a - b) < 1 := by
    have h2 : P.valuation E (((s : 𝓞 E) : E) * (a - b)) < 1 := by
      have e : ((s : 𝓞 E) : E) * (a - b) = -algebraMap (𝓞 E) E ((s : 𝓞 E) * b - r) := by
        rw [map_sub, map_mul, ← hrs]
        ring
      rw [e, Valuation.map_neg]
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 h1
    rwa [map_mul, GlobalTheory.NormOneUnit.val_eq_one hs, one_mul] at h2
  refine ⟨b, fun hm => ?_, hb.symm, hlt⟩
  have h3 := Valuation.map_add_lt _ hlt ((HeightOneSpectrum.valuation_lt_one_iff_mem (K := E) P b).2 hm)
  rw [sub_add_cancel, ha] at h3
  exact lt_irrefl _ h3
end GlobalTheory.LevMuDet
