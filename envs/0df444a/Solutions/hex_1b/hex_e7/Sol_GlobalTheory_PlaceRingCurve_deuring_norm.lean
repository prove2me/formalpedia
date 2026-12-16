-- Prove2me | solution 1 for GlobalTheory.PlaceRingCurve.deuring_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:29:19.290298+00:00
-- url     : https://prove2.me/submissions/8b25a88c-0ed4-4e4c-82ed-68e9b5478151

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_3f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPlaceRing
import Definitions.hex_83.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SzPeriodsOfTangent
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_c7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUnramifiedAlmostAll
import Definitions.hex_fe.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassModelGoodReduction
import Theorems.hex_cc.hex_6e.Thm_GlobalTheory_PlaceRingCurve_norm_natCast_eq_one
import Theorems.hex_bd.hex_c3.Thm_GlobalTheory_PlaceRingCurve_norm_natCast_le
import Theorems.hex_f4.hex_3b.Thm_GlobalTheory_PlaceRingCurve_norm_add_of_lt
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet GlobalTheory.LatModel
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals c_vp cE_vp a0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PlaceRingCurve
namespace GlobalTheory.PlaceRingCurve
theorem _root_.solution {l : ℕ} [Fact l.Prime] (hl : l ≠ 3) {a j : ℂ_[l]} (hj : ‖j‖ ≤ 1)
    (h : (a * (a ^ 3 - 24)) ^ 3 = j * (a ^ 3 - 27)) : ‖a‖ ≤ 1 ∧ 1 ≤ ‖a ^ 3 - 27‖ := by
  have h3 : ‖(3 : ℂ_[l])‖ = 1 := by
    exact_mod_cast norm_natCast_eq_one (l := l) (n := 3) ((Nat.coprime_primes Fact.out Nat.prime_three).2 hl)
  have h24 : ‖(-24 : ℂ_[l])‖ ≤ 1 := by rw [norm_neg]; exact_mod_cast norm_natCast_le (l := l) 24
  have h27 : ‖(27 : ℂ_[l])‖ = 1 := by rw [show (27 : ℂ_[l]) = 3 ^ 3 by norm_num, norm_pow, h3, one_pow]
  have hn := congrArg norm h
  rw [mul_pow, norm_mul, norm_mul, norm_pow (a ^ 3 - 24)] at hn
  constructor
  · by_contra ha
    have ht : 1 < ‖a ^ 3‖ := by rw [norm_pow]; exact one_lt_pow₀ (not_le.1 ha) (by norm_num)
    have e1 : ‖a ^ 3 - 24‖ = ‖a ^ 3‖ := by rw [sub_eq_add_neg]; exact norm_add_of_lt (h24.trans_lt ht)
    have e2 : ‖a ^ 3 - 27‖ = ‖a ^ 3‖ := by
      rw [sub_eq_add_neg]; exact norm_add_of_lt (by rw [norm_neg, h27]; exact ht)
    rw [e1, e2] at hn
    have h1 : 1 < ‖a ^ 3‖ ^ 3 := one_lt_pow₀ ht (by norm_num)
    nlinarith
  · by_contra hd
    have hd := not_le.1 hd
    have e1 : ‖a ^ 3 - 24‖ = 1 := by
      rw [show a ^ 3 - 24 = 3 + (a ^ 3 - 27) by ring, norm_add_of_lt (by rw [h3]; exact hd), h3]
    have e2 : ‖a ^ 3‖ = 1 := by
      rw [show a ^ 3 = 27 + (a ^ 3 - 27) by ring, norm_add_of_lt (by rw [h27]; exact hd), h27]
    rw [e1, e2] at hn
    nlinarith [norm_nonneg j, norm_nonneg (a ^ 3 - 27)]
end GlobalTheory.PlaceRingCurve
