-- Prove2me | solution 1 for UpperTheory.V.SmallClassNumbers.onePoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T03:46:10.655582+00:00
-- url     : https://prove2.me/submissions/1107fa9f-f7e7-452c-b179-2d5b4bb456cd

import Definitions.hex_ac.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_WeightInfinitesimalCharacters_OneCharU
import Definitions.hex_ba.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_OnePoint
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_63.hex_d4.Thm_Formalism_HermitianLattices_Ext_L3_RankOne_exists_model
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_35.hex_3e.Thm_GlobalTheory_CompRat_Weber_exists_model
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_GtDescent_exists_model
import Theorems.hex_3e.hex_20.Thm_GlobalTheory_GtDescent_exists_ring
import Theorems.hex_2f.hex_ce.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockJumpCount_blockJumps_at_mult
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_7c.hex_f1.Thm_GlobalTheory_LowestKTypeDetermines_exists_model
import Theorems.hex_07.hex_6c.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_exists_model
import Theorems.hex_02.hex_03.Thm_GlobalTheory_ProjModel_exists_model
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_c3.hex_25.Thm_GlobalTheory_SS_CompatCrit_exists_model
import Theorems.hex_75.hex_3d.Thm_GlobalTheory_SatInd_exists_model
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_SeriesTie_ExportTie_exists_dat
import Theorems.hex_f3.hex_09.Thm_GlobalTheory_SnMass_Inhab_exists_model
import Theorems.hex_a0.hex_96.Thm_GlobalTheory_SplitDivisors_exists_model
import Theorems.hex_83.hex_b2.Thm_GlobalTheory_SqZeroPow_exists_ring
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_b9.hex_ba.Thm_GlobalTheory_ThetaCrit_exists_model
import Theorems.hex_d7.hex_08.Thm_GlobalTheory_TorusModel_exists_model
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_8e.hex_49.Thm_UpperTheory_V_U3_admissible_of_typeII
import Theorems.hex_1b.hex_83.Thm_UpperTheory_V_U3_exists_dat
import Theorems.hex_98.hex_9d.Thm_UpperTheory_V_U3_exists_model
import Theorems.hex_04.hex_ff.Thm_UpperTheory_V_U3_exists_ring
import Theorems.hex_46.hex_4a.Thm_UpperTheory_V_U3_exists_uLoc
import Theorems.hex_9e.hex_5d.Thm_UpperTheory_V_U3_isPt_push
import Theorems.hex_a5.hex_76.Thm_UpperTheory_V_U3_model_upper
import Theorems.hex_91.hex_c3.Thm_UpperTheory_V_U3_twoPt_shape
import Theorems.hex_5f.hex_28.Thm_UpperTheory_V_U3_typeII_facts
import Theorems.hex_73.hex_d5.Thm_UpperTheory_V_U3_vlen_le
import Theorems.hex_46.hex_1d.Thm_UpperTheory_V_Z_J_ptHyp_ofU
import Theorems.hex_29.hex_41.Thm_ZetaZeros_D_EllReg_WD_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3

attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing

section Transfer

variable {O O' : Type} [CommRing O] [CommRing O'] {N : ℕ} (f : O →+* O')

end Transfer

private theorem isPush_push {O Γ R κ : Type} [CommRing O] [Group Γ] [CommRing R] [Algebra O R] [CommRing κ] [Algebra O κ]
    (f : R →ₐ[O] κ) (r : Γ →* GG 3 R) : IsPush (f.comp (entAlg O r).val) r (push f r) :=
  fun g => ⟨rfl, fun a b => ⟨Algebra.subset_adjoin ⟨g, a, b, rfl⟩, rfl⟩⟩
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.GalOfCusp Matrix IsLocalRing
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Z.J
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
namespace UpperTheory.V.SmallClassNumbers
theorem _root_.solution (hC : U3.CohInp) (hLM : LemmaM) (hLM' : LemmaM') (hLP : LemmaP) (hK : Z.Kato.KatoTwo)
    (hRI : Th.RigI) (hRII : Th.RigII) (hAd : AdmI) (hA : Aut.AutomorphyUnramifiedCoefficients) : UpperTheory.V.SmallClassNumbers.OnePoint := by
  intro Ω _ _ _ K _ _ _ _ _ l _ c N _ e ψ he hG ι h0
  classical
  obtain ⟨D⟩ := exists_dat hG
  obtain ⟨g₁, hM, hFin, hB, hW⟩ := hA Ω K l c N e ψ D he ι
  obtain ⟨U⟩ := exists_uLoc hC D
  obtain ⟨S⟩ := exists_ring hC D U g₁ hM
  obtain ⟨M⟩ := exists_model hC hLP D hM S
  have hex : ∃ f : S.R →ₐ[c.O] PadicAlgCl l, TwoPt D.η S.r.hom f := by
    by_contra hn
    obtain ⟨hlen, T, hT, -, hle⟩ := model_upper S M hG.l_odd hM hLM (hFin U S)
      (Z.J.ptHyp_ofU hC hK hRI hRII D hM S ι hB hW M.x₀ M.base) 1 (map_one _) fun f hf => absurd ⟨f, hf⟩ hn
    have hT0 : T = ∅ := Finset.eq_empty_of_forall_notMem fun f hf => hn ⟨f, hT.1 f hf⟩
    rw [hT0, Finset.sum_empty, mul_zero, Chr.nrm, he, ENat.toNat_one, Nat.cast_one, div_one] at hle
    have h1 : M.len.toNat = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
    have h2 : M.len = 0 := (ENat.toNat_eq_zero.1 h1).resolve_right hlen
    exact h0 (le_antisymm (h2 ▸ vlen_le hC hLM' D hM S M) zero_le')
  obtain ⟨f, hf⟩ := hex
  have hp := isPt_push D hM S f hf.1
  refine ⟨D, U, g₁, _, hp, hM, hf.2.1, hf.2.2, ?_⟩
  rcases (twoPt_shape S hG.l_odd hM f hf).1 with h | h
  · exact Or.inl (hAd D hM S f hf.1 hp.mult ι h (hB U S _ _ _ (isPush_push f _) h))
  · exact Or.inr (admissible_of_typeII hC D hM hp ι h (hW U S _ _ (isPush_push f _) h (typeII_facts hC D hM hp h).1))
end UpperTheory.V.SmallClassNumbers
