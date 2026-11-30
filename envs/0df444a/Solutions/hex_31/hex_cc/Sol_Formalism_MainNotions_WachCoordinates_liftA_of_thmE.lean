-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.liftA_of_thmE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:53:17.453858+00:00
-- url     : https://prove2.me/submissions/18c56e78-891f-4e89-972b-9f40ffacf9d2

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability
import Theorems.hex_09.hex_fa.Thm_Formalism_MainNotions_WachCoordinates_winA_subset
import Theorems.hex_71.hex_d9.Thm_Formalism_MainNotions_WachCoordinates_tyA_win_subset
import Theorems.hex_be.hex_2e.Thm_Formalism_MainNotions_WachCoordinates_bdA_le
import Theorems.hex_0f.hex_34.Thm_Formalism_MainNotions_WachCoordinates_bdA_thin
import Theorems.hex_bf.hex_33.Thm_Formalism_MainNotions_WachCoordinates_eA_le
import Theorems.hex_90.hex_fb.Thm_Formalism_MainNotions_WachCoordinates_JumpsAtE_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
variable [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (C : ℝ) (hcfg : AprimeConfig C) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hE : ThmEBound C₁) :
    ∀ (n : ℕ) [NeZero n] (emb : ZMod n → (K₀ →ₐ[Qp] LL)) (v : AddValuation LL (WithTop ℚ)),
    ThmELiftAt PD (O := O) n emb v → Letters PD LL v emb → 11 ≤ PD.p →
    ∀ (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L),
      GoodCoeffs (K := K) (Qp := Qp) (LL := LL) (O := O) (V := T₁.V) →
      CrysLat PD T₁ → CrysLat PD T₂ → F.Onto →
      (∀ (i : ZMod n) (A : Set ℤ), JumpsAtE PD T₁ emb i A → JumpsAtE PD T₂ emb i A) →
      ∀ (b w S η j : ℕ) (typ : ZMod n → Bool) (sz : ZMod n → ℕ),
        1 ≤ j → j + 1 ≤ n →
        (∀ i, JumpsAtE PD T₁ emb i (if typ i then (LT.up (sz i)).win 0 S η
          else (LT.down (sz i)).win 0 S η)) →
        (∀ i, Thick b η sz i ∨ sz i ≤ w) →
        C * ((j : ℝ) + 1) * (((w + S + η : ℕ) : ℝ) + 1) ≤ b →
        Clusters j (Thick b η sz) →
        ∃ e : ℕ, F.LiftF PD e ∧ (e : ℝ) ≤ 4 * C₁ *
          ((hCor b w S η sz : ℝ) / ((PD.p : ℝ) - 1) ^ (j + 1) +
            (((w + S + η : ℕ) : ℝ) + 1) * ((j : ℝ) + 1) + Real.logb PD.p (hCor b w S η sz : ℝ)) := by
  intro n _ emb v hLift hLet hp T₁ T₂ F hGood hT₁ hT₂ hOn hsub b w S η j typ sz hj hn hwin
    hthick hCb hclus
  obtain ⟨cuts, arcLen, hg, hsz, hcuts, hle2, hell, hword⟩ :=
    hcfg PD.p hp n j b w S η typ sz hj hn hthick hCb hclus
  have hGh : w + S + η ≤ hA b w S η sz :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hg
  have hkind : KindJumps PD T₁ emb (w + S + η) S η (tyA b η typ sz) := fun i =>
    (hwin i).mono PD (winA_subset b w S η typ sz i (hthick i))
  have hbd₁ : ∀ i, JumpsAtE PD T₁ emb i
      (Set.Icc (-(bdA b w S η sz i : ℤ)) (bdA b w S η sz i)) := fun i =>
    (hkind i).mono PD (tyA_win_subset b w S η typ sz i)
  have hall : ∀ τ : K →ₐ[Qp] LL, JumpsInV PD T₁.ρ τ
      (Set.Icc (-(hA b w S η sz : ℤ)) (hA b w S η sz)) := by
    intro τ a ha
    obtain ⟨i, hi⟩ := hLet.2.2.2.1.2 (τ.comp (IsScalarTower.toAlgHom Qp K₀ K))
    have h1 := hbd₁ i τ hi.symm a ha
    have h2 : bdA b w S η sz i ≤ hA b w S η sz := bdA_le hGh i
    rw [Set.mem_Icc] at h1 ⊢
    omega
  have hH : ∀ i, (bdA b w S η sz + bdA b w S η sz) i ≤ 2 * hA b w S η sz ∧
      (bdA b w S η sz + bdA b w S η sz) i ≤ 2 * hA b w S η sz := by
    intro i
    have h2 : bdA b w S η sz i ≤ hA b w S η sz := bdA_le hGh i
    simp only [Pi.add_apply]
    omega
  have hHG : ∀ i, ¬ Thick b η sz i → (bdA b w S η sz + bdA b w S η sz) i ≤ 2 * (w + S + η) ∧
      (bdA b w S η sz + bdA b w S η sz) i ≤ 2 * (w + S + η) := by
    intro i ht
    simp only [Pi.add_apply, bdA_thin ht]
    omega
  refine ⟨_, hLift hLet (by omega) T₁ T₂ F hGood hT₁ hT₂ hOn j (w + S + η) S η (hA b w S η sz)
    (tyA b η typ sz) cuts arcLen (bdA b w S η sz) (bdA b w S η sz) (bdA b w S η sz)
    (bdA b w S η sz) hkind hall hg hsz hcuts hle2 hbd₁ (fun i => hsub i _ (hbd₁ i))
    (hword _ _ hH hHG), ?_⟩
  exact eA_le C₁ hC₁ hE PD.p PD.hp hp n j b w S η typ sz cuts arcLen _ _ hg hcuts hell hH hHG
end Formalism.MainNotions.WachCoordinates
