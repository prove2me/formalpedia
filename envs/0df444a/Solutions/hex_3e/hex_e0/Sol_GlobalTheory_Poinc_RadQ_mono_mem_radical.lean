-- Prove2me | solution 1 for GlobalTheory.Poinc.RadQ.mono_mem_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:54.152763+00:00
-- url     : https://prove2.me/submissions/8732d4b2-f0fd-43e5-835c-f4ce8f733b35

import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_d1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastVectorUniqueInClassModStatement
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierMonomialMemRadicalExtendedMaximalIdeal
import Theorems.hex_4f.hex_af.Thm_GlobalTheory_Poinc_RadQ_exists_qW_pos
import Theorems.hex_ed.hex_67.Thm_GlobalTheory_Poinc_RadQ_mono_mem
import Theorems.hex_c2.hex_f8.Thm_GlobalTheory_Poinc_RadQ_map_mono_eq_zero
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_33.hex_2c.Thm_GlobalTheory_Poinc_Setup_posW
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_PolFan_IsPolFan_mono
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_PolFan_NoSelfInt_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_b9.hex_3c.Thm_GlobalTheory_exists_complete_discreteValuationRing_ker_eq
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.RadQ
open IsDiscreteValuationRing
namespace GlobalTheory.Poinc.RadQ
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (q s : ℕ) (W : Matrix (Fin s) (Fin s) ℤ) (A : Type)
    [CommRing A] [IsLocalRing A] (Φ : VPre bar q W A) (N₁ : ℕ), 3 ≤ N₁ → Φ.Exact N₁ → ∀ (y : Φ.Y)
    (nu : Fin s → Φ.X y), nu ≠ 0 → mono W (Φ.t y) (Φ.δ y) nu ∈ ((IsLocalRing.maximalIdeal A).map (Φ.ev y)).radical := by
  intro O _ bar q s W A _ _ Φ N₁ hN hE y nu hnu
  by_contra hno
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hno
  push_neg at hno
  obtain ⟨p, ⟨hJp, hp⟩, hmp⟩ := hno
  have hs : ∀ k a b, Φ.δ y k a b = Φ.δ y k b a := fun k => (Φ.bal y k).1
  by_cases hpm : p = IsLocalRing.maximalIdeal (Φ.V y)
  · subst hpm
    obtain ⟨k, hk⟩ := exists_qW_pos Φ.posW (Φ.δ y) hs (Φ.nonneg y) (Φ.pos y) hnu
    exact hmp (mono_mem _ _ _ _ k (Φ.t_mem y k).1 hk)
  · haveI : IsNoetherianRing (Φ.V y) := (Φ.cn y).1
    obtain ⟨R, _, _, _, _, φ, hker, hloc⟩ := GlobalTheory.exists_complete_discreteValuationRing_ker_eq p hpm
    apply hmp
    rw [← hker, RingHom.mem_ker]
    exact map_mono_eq_zero Φ N₁ hN hE y nu hnu R φ fun a ha => by
      rw [← RingHom.mem_ker, hker]
      exact hJp (Ideal.mem_map_of_mem _ ha)
end GlobalTheory.Poinc.RadQ
