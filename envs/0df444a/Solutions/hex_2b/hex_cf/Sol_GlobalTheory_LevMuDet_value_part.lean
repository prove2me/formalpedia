-- Prove2me | solution 1 for GlobalTheory.LevMuDet.value_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-17T23:21:40.3696+00:00
-- url     : https://prove2.me/submissions/0cba4bda-a701-479a-b172-4a89884f9cfe

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
import Definitions.hex_b4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DetIntOfLevel
import Definitions.hex_f9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MuCharacterDetLevelEqLocalTameProduct
import Theorems.hex_29.hex_00.Thm_GlobalTheory_LevMuDet_exists_int_congr
import Theorems.hex_a4.hex_c8.Thm_GlobalTheory_LevMuDet_map_part
import Theorems.hex_19.hex_fd.Thm_GlobalTheory_LevMuDet_g_notMem_of_goodPl
import Theorems.hex_4f.hex_3d.Thm_GlobalTheory_LevMuDet_g_mem_of_vGs
import Theorems.hex_c2.hex_d4.Thm_Formalism_ELL_EulerSeries_exists_inv
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_2b.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_mul
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_2a.hex_e2.Thm_Formalism_L2_Col_ciXiUnitG_unit
import Theorems.hex_af.hex_56.Thm_Formalism_L2_Col_mem_QE
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c7.hex_f3.Thm_Formalism_MainNotions_PairMembershipBlocks_val_mul
import Theorems.hex_6e.hex_78.Thm_Formalism_UG_P_levelaf_valued_algebraMap
import Theorems.hex_58.hex_23.Thm_GlobalTheory_HeckeProduct_locK_unr
import Theorems.hex_75.hex_59.Thm_GlobalTheory_LastSteps_exists_int_congr
import Theorems.hex_ae.hex_2b.Thm_GlobalTheory_Mem_Chr_CharModel_locK_unr
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_Mem_ReadEx_exists_reads
import Theorems.hex_9e.hex_cc.Thm_GlobalTheory_Mem_ReadEx_mem_intU_iff
import Theorems.hex_ae.hex_fe.Thm_GlobalTheory_Mem_ReadTwist_mem_qprime_iff
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_ReadTwist_tameAt
import Theorems.hex_9f.hex_fc.Thm_GlobalTheory_NormOneUnit_locK_unr
import Theorems.hex_7d.hex_ea.Thm_GlobalTheory_NormOneUnit_mem_QE
import Theorems.hex_fe.hex_11.Thm_GlobalTheory_NormOneUnit_resChar_eq
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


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
open GlobalTheory.NormOneUnit
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace GlobalTheory.LevMuDet
theorem _root_.solution (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : ∀ i, Pr.g i ∈ S) {σ₀ : X.K →+* ℂ} {ee : X.Tau → ℚ} {j : Fin R.m}
    {χ : HChar X.E} (hμ : Formalism.L2.Col.IsMu0 Ch σ₀ ee j χ) {y : (AfE X.F X.E)ˣ} (hy : y ∈ intU X.F X.E) (e : rowSG Pr sel mu → X.E)
    (he : ∀ P : rowSG Pr sel mu,
      Valued.v (evP X.F P.1 ((y⁻¹ : (AfE X.F X.E)ˣ) : AfE X.F X.E) * algebraMap X.E _ (e P) - 1) < 1) :
    ((χ.1 (part (toIdl X.F X.E y) (rowSG Pr sel mu)) : ℂˣ) : ℂ) *
        σ₀ (((mu : Chr X.F X.E X.K) (partAf X.F y (rowSG Pr sel mu)) : X.Kˣ) : X.K) = σ₀ (∏ P, rhoT Ch sel mu j.1 P (e P)) ∧
      ∀ P : rowSG Pr sel mu, IsUnit (redP P.1 (e P)) := by
  classical
  obtain ⟨ξ, hξ⟩ := exists_reads σ₀ (mu : Chr X.F X.E X.K) mu.2.1.1.1.1.1 mu.2.1.1.1.1.2
  have hξt := GlobalTheory.Mem.ReadTwist.tameAt hξ fun v => Subgroup.mem_iInf.1 mu.2.1.2 v
  have hyv : ∀ P, Valued.v (evP X.F P (y : AfE X.F X.E)) = 1 := (mem_intU_iff _).1 hy
  have h1 : ∀ P : rowSG Pr sel mu, Valued.v (evP X.F P.1 (y : AfE X.F X.E) - algebraMap X.E _ (e P)) < 1 := fun P => by
    have e1 : evP X.F P.1 (y : AfE X.F X.E) * evP X.F P.1 ((y⁻¹ : (AfE X.F X.E)ˣ) : AfE X.F X.E) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have e2 : evP X.F P.1 (y : AfE X.F X.E) - algebraMap X.E _ (e P) = -(evP X.F P.1 (y : AfE X.F X.E) *
        (evP X.F P.1 ((y⁻¹ : (AfE X.F X.E)ˣ) : AfE X.F X.E) * algebraMap X.E _ (e P) - 1)) := by
      linear_combination (algebraMap X.E (P.1.adicCompletion X.E) (e P)) * e1
    rw [e2, Valuation.map_neg, map_mul, hyv, one_mul]
    exact he P
  have h2 : ∀ P : rowSG Pr sel mu, P.1.valuation X.E (e P) = 1 := fun P => by
    have h3 := h1 P
    rw [← Formalism.UG.P.levelaf_valued_algebraMap, ← hyv P.1]
    rw [← hyv P.1, ← Valuation.map_neg, neg_sub] at h3
    exact Valuation.map_eq_of_sub_lt _ h3
  choose b hb hr hv using fun P : rowSG Pr sel mu => exists_int_congr (h2 P)
  have h0 : ∀ P, (b P : X.E) ≠ 0 := fun P e0 => hb P ((RingOfIntegers.coe_eq_zero_iff.1 e0) ▸ zero_mem _)
  have hun : ∀ P : rowSG Pr sel mu, IsUnit (redP P.1 (e P)) := fun P => by
    have := P.1.isMaximal
    obtain ⟨c, hc⟩ := Ideal.Quotient.exists_inv (I := P.1.asIdeal) (a := Ideal.Quotient.mk _ (b P))
      (fun h => hb P (Ideal.Quotient.eq_zero_iff_mem.1 h))
    rw [hr]
    exact IsUnit.of_mul_eq_one _ hc
  refine ⟨?_, hun⟩
  have hk : ∀ P : rowSG Pr sel mu, P.1.valuation X.E ((Units.mk0 _ (h0 P) : X.Eˣ) : X.E) = 1 := fun P => val_eq_one (hb P)
  have hx : ∀ P : rowSG Pr sel mu,
      Valued.v (evP X.F P.1 (y : AfE X.F X.E) - algebraMap X.E _ ((Units.mk0 _ (h0 P) : X.Eˣ) : X.E)) < 1 := fun P => by
    have h4 := hv P
    rw [← Formalism.UG.P.levelaf_valued_algebraMap, map_sub] at h4
    have h5 := Valuation.map_add_lt _ (h1 P) h4
    rwa [sub_add_sub_cancel] at h5
  rw [partAf, ← hξ, map_part hμ.tame y _ _ hk hx, map_part hξt y _ _ hk hx, ← Units.val_mul, ← Finset.prod_mul_distrib,
    Units.coe_prod, map_prod]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [rhoT, LocE.unitV, dif_pos (hun P), Units.val_mul]
  by_cases hP : P.1 ∈ Pr.vGs
  · have hu : ξ.UnrAt P.1 := by
      by_contra hn
      obtain ⟨i, hi⟩ := g_mem_of_vGs hPr hP
      refine g_notMem_of_goodPl hPr hS (by_contra fun hg => ?_) i hi
      exact (GlobalTheory.Mem.ReadTwist.mem_qprime_iff hξ _).2 ⟨P.1, rfl, hn⟩ (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 mu.2.2 _) hg)
    rw [if_pos hP, locK_unr hu (hk P), Units.val_one, mul_one, hμ.atg ⟨P.1, hP⟩ _ (b P) (hun P).unit rfl (hr P), chiP, dif_pos hP,
      chiAt, extChi, dif_pos j.2]
    rfl
  · have hQ := (Finset.mem_union.1 P.2).resolve_left hP
    rw [if_neg hP, locK_unr (hμ.unr P.1 (g_notMem_of_goodPl hPr hS (mem_QE mu hsel hQ).2)) (hk P), Units.val_one, one_mul,
      resChar_eq hξ hξt P.1 (hun P).unit (b P) (Units.mk0 _ (h0 P)) rfl (hr P).symm]
end GlobalTheory.LevMuDet
