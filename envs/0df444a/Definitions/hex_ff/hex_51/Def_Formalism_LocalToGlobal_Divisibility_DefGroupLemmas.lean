-- Prove2me | Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
-- name    : Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T05:49:45.80685+00:00
-- url     : https://prove2.me/theorems/ff510758-d069-442c-8cc4-0585028aae6c
-- title:
--   Def Group Lemmas
-- statement:
--   Definitions and structural lemmas for Def Group Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DefGroupLemmas.lean

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_82.hex_bd.Thm_Formalism_L2_DIV_conjIn_apply
import Theorems.hex_b9.hex_f2.Thm_Formalism_L2_DIV_diag_block_det_val
import Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_44.hex_e7.Thm_Formalism_UG_Final_RatPtsLe
import Theorems.hex_71.hex_cf.Thm_Formalism_UG_P_afsplit_eps_int
import Theorems.hex_67.hex_d8.Thm_Formalism_UG_P_csScale_sigR_mem
import Theorems.hex_35.hex_09.Thm_Formalism_UG_P_levelaf_int_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
def IsConjPl {E : Type} [Field E] [NumberField E] [StarRing E] (PP PP' : Pl E) : Prop :=
  ∀ a b : 𝓞 E, (b : E) = star (a : E) → (a ∈ PP.asIdeal ↔ b ∈ PP'.asIdeal)
def IsSplitSet {E : Type} [Field E] [NumberField E] [StarRing E] (T : Finset (Pl E)) : Prop :=
  ∀ PP ∈ T, ∀ PP' ∈ T, ¬ IsConjPl PP PP'
def FrameExists : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)), Submodule.IsLattice E L →
    ∃ β : GL (Fin n) (E ⊗[F] Af F), IsFrame β L
def FrameStd : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ),
    IsFrame (1 : GL (Fin n) (E ⊗[F] Af F)) (stdLat (n := Fin n) (A := E) (𝓞 E))
def StdSpaceLat : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (n : ℕ) (neg : Bool),
    crdLat (stdSpace (E := E) n neg) (stdSpace (E := E) n neg).L0 = stdLat (n := Fin n) (A := E) (𝓞 E)
def StEqStab : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (β : GL (Fin n) (E ⊗[F] Af F)), IsFrame β L →
    St β = stabGL (hatL (F := F) L)
def BaseEqLevelAfL : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) (β : GL (Fin n) (E ⊗[F] Af F)),
    IsFrame β L → UA hc J ⊓ St β = levelAfL hc.sig J L
def FrameChange : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (L : Submodule (𝓞 E) (Fin n → E)) (β β' : GL (Fin n) (E ⊗[F] Af F)), IsFrame β L → IsFrame β' L →
    ∃ u : GL (Fin n) (intAf F E), β' = β * intGL F E n u ∧ St β' = St β ∧
      ∀ (PP : Pl E), ∀ x ∈ St β, redFn β' PP x = (bc (resS F PP) u)⁻¹ * redFn β PP x * bc (resS F PP) u
def RedLocal : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (β : GL (Fin n) (E ⊗[F] Af F)) (PP : Pl E) (v : HeightOneSpectrum (𝓞 F)),
    v.asIdeal = PP.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) →
    ∀ x ∈ St β, bc (prV (E := E) v) x = 1 → redFn β PP x = 1
def RedSurj : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) (β : GL (Fin n) (E ⊗[F] Af F))
    (T : Finset (Pl E)), IsDefUnimod hc J L → IsFrame β L → IsSplitSet T →
    ∀ y : ∀ PP : ↥T, GL (Fin n) (kP PP.1), ∃ x ∈ UA hc J ⊓ St β, ∀ PP : ↥T, redFn β PP.1 x = y PP
def RHomSurj : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (LL : Type) [CommRing LL] (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (β : GL (Fin n) (E ⊗[F] Af F)) (D : LevDat E LL n) (T : Finset (Pl E)),
    IsDefUnimod hc J L → IsFrame β L → D.Pg ⊆ T → D.Q ⊆ T → IsSplitSet T → Disjoint D.Pg D.Q →
    Function.Surjective (rHom hc J β D)
def KgConj : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) (β : GL (Fin n) (E ⊗[F] Af F))
    (PP PP' : Pl E), IsDefUnimod hc J L → IsFrame β L → IsConjPl PP PP' →
    ∀ x ∈ UA hc J, x ∈ princAt β PP → x ∈ princAt β PP'
def KgInPrinc : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (S : HSpace E) (L : Submodule (𝓞 E) (Fin S.rank → E)) (β : GL (Fin S.rank) (E ⊗[F] Af F))
    (gp : Fin 2 → ℕ) (pb : Fin 2 → 𝓞 E), IsDefUnimod hc S.gram L → IsFrame β L → IsTypeDatum gp pb →
    ∀ x : GL (Fin S.rank) (E ⊗[F] Af F), x ∈ Kg hc S.gram β (primesOf (pb 0 * pb 1)) ↔
      x ∈ levelAfL hc.sig S.gram L ∧ ∀ (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)), (gp i : 𝓞 F) ∈ v.asIdeal →
        InPrinc hc S v (gp i) L (bc (prV (E := E) v) x)
def KgFiniteIndex : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (β : GL (Fin n) (E ⊗[F] Af F)) (T : Finset (Pl E)),
    (Kg hc J β T).relIndex (UA hc J ⊓ St β) ≠ 0
def LevFiniteIndex : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (LL : Type) [CommRing LL] (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (β : GL (Fin n) (E ⊗[F] Af F)) (D : LevDat E LL n), IsFrame β L →
    lev hc J β D ≤ levelAfL hc.sig J L ∧ (lev hc J β D).relIndex (levelAfL hc.sig J L) ≠ 0
def ClassSetFiniteOfIndex : Prop :=
  ∀ (G : Type) [Group G] (Γ K K' : Subgroup G), K' ≤ K → K'.relIndex K ≠ 0 →
    Finite (ClassSet Γ K) → Finite (ClassSet Γ K')
def ClFinite : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (LL : Type) [CommRing LL] (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (β : GL (Fin n) (E ⊗[F] Af F)) (D : LevDat E LL n), IsDefUnimod hc J L → IsFrame β L →
    Finite (Cl hc J (lev hc J β D))
def GamFinite : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (LL : Type) [CommRing LL] (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (β : GL (Fin n) (E ⊗[F] Af F)) (D : LevDat E LL n), IsDefUnimod hc J L → IsFrame β L →
    ∀ c : Cl hc J (lev hc J β D), Finite (Gam c)
def GamMinkowski : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (LL : Type) [CommRing LL] (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (β : GL (Fin n) (E ⊗[F] Af F)) (D : LevDat E LL n), IsDefUnimod hc J L → IsFrame β L →
    ∀ c : Cl hc J (lev hc J β D), Nat.card (Gam c) ∣ minkNum (Module.finrank ℚ E * n)
def GamCardStabAt : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (K : Subgroup (GL (Fin n) (E ⊗[F] Af F))) (c : Cl hc J K),
    Nat.card (Gam c) = Nat.card (stabAt (UQ hc J) (K.subgroupOf (UA hc J)) (rep c))
def LatAtUnimod : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (K : Subgroup (GL (Fin n) (E ⊗[F] Af F))), IsDefUnimod hc J L → ∀ c : Cl hc J K, IsDefUnimod hc J (latAt L c)
def LatAtHat : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (K : Subgroup (GL (Fin n) (E ⊗[F] Af F))), Submodule.IsLattice E L → ∀ c : Cl hc J K,
    Carries ((rep c : UA hc J) : GL (Fin n) (E ⊗[F] Af F)) L (latAt L c)
def GamStabLat : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E))
    (K : Subgroup (GL (Fin n) (E ⊗[F] Af F))), K ≤ stabGL (hatL (F := F) L) → ∀ c : Cl hc J K,
    ∀ γ ∈ Gam c, (γ : GL (Fin n) E) ∈ stabGL (latAt L c)
def StdIsDefUnimod : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (hc : CMData F E)
    (n : ℕ) (neg : Bool),
    IsDefUnimod hc (stdSpace (E := E) n neg).gram (stdLat (n := Fin n) (A := E) (𝓞 E))
section Proved
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
  {LL : Type} [CommRing LL]
instance (PP : Pl E) : Finite (kP PP) := Ideal.finiteQuotientOfFreeOfNeBot PP.asIdeal PP.ne_bot
end Proved
def redT {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : CMData F E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (β : GL (Fin n) (E ⊗[F] Af F)) (T : Finset (Pl E)) :
    ↥(UA hc J ⊓ St β) →* (∀ PP : ↥T, GL (Fin n) (kP PP.1)) :=
  MonoidHom.pi fun PP => (redAt β PP.1).comp (Subgroup.inclusion inf_le_right)
section GamMap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {K : Subgroup (GL (Fin n) (E ⊗[F] Af F))}
theorem rat_mem (γ : UR hc J) : bc (inclE (F := F) (Af F)) (γ : GL (Fin n) E) ∈ ratPts hc.sig J (Af F) :=
  ⟨γ.1, γ.2, rfl⟩
def ratEl (γ : UR hc J) : UQ hc J :=
  ⟨⟨bc (inclE (F := F) (Af F)) (γ : GL (Fin n) E), Formalism.UG.Final.RatPtsLe F E (Fin n) hc.sig J (Af F) (rat_mem γ)⟩,
    Subgroup.mem_subgroupOf.2 (rat_mem γ)⟩
theorem ratEl_mem_stabAt (y : UA hc J) (γ : UR hc J) :
    ratEl γ ∈ stabAt (UQ hc J) (K.subgroupOf (UA hc J)) y ↔ conjIn hc J (y : GL (Fin n) (E ⊗[F] Af F)) γ ∈ K := by
  rw [conjIn_apply]
  exact Subgroup.mem_subgroupOf
def gamMap (c : Cl hc J K) (γ : Gam c) : stabAt (UQ hc J) (K.subgroupOf (UA hc J)) (rep c) :=
  ⟨ratEl γ.1, (ratEl_mem_stabAt (rep c) γ.1).2 γ.2⟩
end GamMap
section HatDual
open Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
end HatDual
section ToolA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def adS (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] : intAd F →+* intAf F E :=
  (((Algebra.TensorProduct.includeRight : Af F →ₐ[F] E ⊗[F] Af F) : Af F →+* E ⊗[F] Af F).comp
    (intAd F).subtype).codRestrict (intAf F E) (fun a => Subring.subset_closure (Or.inr ⟨a, rfl⟩))
def oToAd (F : Type) [Field F] [NumberField F] : 𝓞 F →+* intAd F :=
  (algebraMap (𝓞 F) (Af F)).codRestrict (intAd F) (fun r => Formalism.UG.P.levelaf_int_mem r)
def mkAd (f : ∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletion F)
    (h : ∀ v, f v ∈ v.adicCompletionIntegers F) : intAd F :=
  ⟨⟨f, Filter.Eventually.of_forall h⟩, h⟩
open Classical in

def idemAd (P : HeightOneSpectrum (𝓞 F) → Prop) : intAd F :=
  mkAd (fun v => if P v then 1 else 0) (fun v => by
    by_cases h : P v
    · simp only [h, if_true]; exact one_mem _
    · simp only [h, if_false]; exact zero_mem _)
def underPl (F : Type) [Field F] [NumberField F] [Algebra F E] (PP : Pl E) : HeightOneSpectrum (𝓞 F) where
  asIdeal := PP.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    have hN : ((Ideal.absNorm PP.asIdeal : ℕ) : 𝓞 F) ∈ PP.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) := by
      rw [Ideal.mem_comap, map_natCast]; exact Ideal.absNorm_mem _
    rw [h, Ideal.mem_bot] at hN
    have : Ideal.absNorm PP.asIdeal = 0 := by exact_mod_cast hN
    exact PP.ne_bot (Ideal.absNorm_eq_zero_iff.1 this)
end ToolA
section ToolB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def sigS (hc : CMData F E) : intAf F E →+* intAf F E :=
  ((sigR hc.sig (Af F)).comp (intAf F E).subtype).codRestrict (intAf F E)
    (fun s => Formalism.UG.P.csScale_sigR_mem hc.sig s.2)
def starO (a : 𝓞 E) : 𝓞 E := ⟨star (a : E), Formalism.BasicNotions.Examples₂.star_isIntegral _ a.2⟩
theorem starO_coe (a : 𝓞 E) : ((starO a : 𝓞 E) : E) = star (a : E) := rfl
theorem starO_starO (a : 𝓞 E) : starO (starO a) = a := by
  apply RingOfIntegers.ext
  rw [starO_coe, starO_coe, star_star]
theorem IsConjPl.symm {PP PP' : Pl E} (h : IsConjPl PP PP') : IsConjPl PP' PP := by
  intro a b hab
  have : (a : E) = star (b : E) := by rw [hab, star_star]
  exact (h b a this).symm
def starOHom : 𝓞 E →+* 𝓞 E where
  toFun := starO
  map_one' := by apply RingOfIntegers.ext; rw [starO_coe]; simp
  map_mul' a b := by apply RingOfIntegers.ext; rw [starO_coe]; simp [starO_coe]
  map_zero' := by apply RingOfIntegers.ext; rw [starO_coe]; simp
  map_add' a b := by apply RingOfIntegers.ext; rw [starO_coe]; simp [starO_coe]
def conjPl (PP : Pl E) : Pl E where
  asIdeal := PP.asIdeal.comap starOHom
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot PP.ne_bot
    intro h
    have h1 : starO a ∈ PP.asIdeal.comap starOHom := by
      show starO (starO a) ∈ PP.asIdeal
      rw [starO_starO]; exact ha
    rw [h, Ideal.mem_bot] at h1
    apply ha0
    rw [← starO_starO a, h1]
    exact map_zero starOHom
end ToolB
section CT
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end CT
section Gram
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
def gramA (hc : CMData F E) (J : Matrix (Fin n) (Fin n) E) (β : GL (Fin n) (E ⊗[F] Af F)) :
    Matrix (Fin n) (Fin n) (E ⊗[F] Af F) :=
  cT (sigR hc.sig (Af F)) (β : Matrix (Fin n) (Fin n) (E ⊗[F] Af F)) * J.map (inclE (F := F) (Af F)) *
    (β : Matrix (Fin n) (Fin n) (E ⊗[F] Af F))
end Gram
section Cayley
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end Cayley
section Surj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end Surj
section Emb
variable {κ : Type} [CommRing κ] {r n : ℕ}
def rh_mat (A : Matrix (Fin r) (Fin r) κ) : Matrix (Fin n) (Fin n) κ :=
  fun i j => if h : i.val < r ∧ j.val < r then A ⟨i.val, h.1⟩ ⟨j.val, h.2⟩ else if i = j then 1 else 0
theorem rh_mat_lt (A : Matrix (Fin r) (Fin r) κ) {i j : Fin n} (hi : i.val < r) (hj : j.val < r) :
    rh_mat A i j = A ⟨i.val, hi⟩ ⟨j.val, hj⟩ := dif_pos ⟨hi, hj⟩
theorem rh_mat_ge_left (A : Matrix (Fin r) (Fin r) κ) {i j : Fin n} (hi : ¬ i.val < r) :
    rh_mat A i j = if i = j then 1 else 0 := dif_neg (fun h => hi h.1)
theorem rh_mat_ge_right (A : Matrix (Fin r) (Fin r) κ) {i j : Fin n} (hj : ¬ j.val < r) :
    rh_mat A i j = if i = j then 1 else 0 := dif_neg (fun h => hj h.2)
theorem rh_mat_one : (rh_mat (1 : Matrix (Fin r) (Fin r) κ) : Matrix (Fin n) (Fin n) κ) = 1 := by
  ext i j
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [rh_mat_lt _ hi hj, Matrix.one_apply, Matrix.one_apply]
      simp [Fin.ext_iff]
    · rw [rh_mat_ge_right _ hj, Matrix.one_apply]
  · rw [rh_mat_ge_left _ hi, Matrix.one_apply]
theorem rh_mat_mul (hr : r ≤ n) (A B : Matrix (Fin r) (Fin r) κ) :
    (rh_mat A : Matrix (Fin n) (Fin n) κ) * rh_mat B = rh_mat (A * B) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i.val < r
  · by_cases hj : j.val < r
    · rw [rh_mat_lt _ hi hj, Matrix.mul_apply]
      symm
      refine Fintype.sum_of_injective (Fin.castLE hr) (Fin.castLE_injective hr) _ _ (fun l hl => ?_) (fun l => ?_)
      · have hl' : ¬ l.val < r := fun h => hl ⟨⟨l.val, h⟩, by ext; rfl⟩
        have hil : i ≠ l := fun e => hl' (by rw [← e]; exact hi)
        rw [rh_mat_ge_right A hl', if_neg hil, zero_mul]
      · have hl : (Fin.castLE hr l).val < r := l.2
        exact (congrArg₂ (· * ·) (rh_mat_lt A hi hl) (rh_mat_lt B hl hj)).symm
    · have hij : i ≠ j := fun e => hj (by rw [← e]; exact hi)
      rw [rh_mat_ge_right _ hj, if_neg hij]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < r
      · have hlj : l ≠ j := fun e => hj (by rw [← e]; exact hl)
        rw [rh_mat_ge_right B hj, if_neg hlj, mul_zero]
      · have hil : i ≠ l := fun e => hl (by rw [← e]; exact hi)
        rw [rh_mat_ge_right A hl, if_neg hil, zero_mul]
  · rw [rh_mat_ge_left _ hi, Finset.sum_eq_single i]
    · rw [rh_mat_ge_left A hi, if_pos rfl, one_mul, rh_mat_ge_left B hi]
    · intro l _ hl
      rw [rh_mat_ge_left A hi, if_neg (Ne.symm hl), zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
def rh_emb (hr : r ≤ n) : GL (Fin r) κ →* GL (Fin n) κ :=
  Units.map
    { toFun := fun A => (rh_mat A : Matrix (Fin n) (Fin n) κ)
      map_one' := rh_mat_one
      map_mul' := fun A B => (rh_mat_mul hr A B).symm }
end Emb
section FrAlg
variable {R K : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
end FrAlg
section FrNF
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end FrNF
section FrAd
variable {F : Type} [Field F] [NumberField F]
end FrAd
section FrGlue
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
local notation "𝒜" => E ⊗[F] Af F
local notation "ιA" => inclE (F := F) (E := E) (Af F)
end FrGlue
section Lat
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
def mkAct (Λ : Submodule (𝓞 E) (Fin n → E)) :
    stabGL Λ →* Module.End ℤ (Λ.restrictScalars ℤ : Submodule ℤ (Fin n → E)) where
  toFun g := ((Matrix.mulVecLin ((g : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)).restrictScalars ℤ).restrict
    (fun x hx => (g.2 x).1 hx)
  map_one' := by
    ext x
    simp
  map_mul' a b := by
    ext x
    show ((((a * b : stabGL Λ) : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ (x : Fin n → E)) _ =
      (((a : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ
        (((b : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ (x : Fin n → E))) _
    rw [Matrix.mulVec_mulVec]
    rfl
end Lat
section LocalA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
def lc_eps (E : Type) [Field E] [NumberField E] [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) : intAf F E :=
  ⟨Formalism.UG.P.afsplitEps E v, Formalism.UG.P.afsplit_eps_int v⟩
end LocalA
section LocalB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
def lc_starO (E : Type) [Field E] [NumberField E] [StarRing E] : 𝓞 E ≃+* 𝓞 E :=
  RingOfIntegers.mapRingEquiv (starRingAut : E ≃+* E)
theorem lc_starO_coe (a : 𝓞 E) : ((lc_starO E a : 𝓞 E) : E) = star (a : E) := rfl
theorem lc_starO_starO (a : 𝓞 E) : lc_starO E (lc_starO E a) = a := by
  apply RingOfIntegers.ext
  rw [lc_starO_coe, lc_starO_coe, star_star]
def lc_conjPl (PP : Pl E) : Pl E where
  asIdeal := PP.asIdeal.comap (lc_starO E : 𝓞 E →+* 𝓞 E)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot PP.ne_bot
    have h1 : lc_starO E a ∈ PP.asIdeal.comap (lc_starO E : 𝓞 E →+* 𝓞 E) := by
      rw [Ideal.mem_comap]
      show lc_starO E (lc_starO E a) ∈ PP.asIdeal
      rw [lc_starO_starO]; exact ha
    rw [h, Ideal.mem_bot] at h1
    apply ha0
    rw [← lc_starO_starO a, h1, map_zero]
variable {gp : Fin 2 → ℕ} {pb : Fin 2 → 𝓞 E}
end LocalB
section LocalC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end LocalC
section LocalD
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
end LocalD
section TypeD
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end TypeD
section TypeE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
end TypeE
section Tests
example : List.ofFn (blkOf (n := 7) 3 2) = [0, 0, 0, 1, 1, 2, 2] := by decide
example : List.ofFn (blk2 (n := 7) 3) = [0, 0, 0, 1, 1, 1, 1] := by decide
example : ∀ i j : Fin 5, symEdge 1 2 i j ↔ (i, j) ∈ [((1 : Fin 5), (2 : Fin 5)), (0, 3), (3, 4)] := by decide
example : ∀ i j : Fin 7, symEdge 2 2 i j ↔
    (i, j) ∈ [((0 : Fin 7), (1 : Fin 7)), (1, 4), (2, 3), (4, 5), (5, 6)] := by decide
example : minkNum 1 = 2 ∧ minkNum 2 = 24 ∧ minkNum 3 = 48 ∧ minkNum 4 = 5760 := by decide
def gT : GL (Fin 3) (ZMod 5) :=
  ⟨!![1, 2, 4; 0, 1, 1; 0, 0, 1], !![1, 3, 3; 0, 1, 4; 0, 0, 1], by decide, by decide⟩
example : gT ∈ unip (ZMod 5) 3 :=
  ⟨mem_blockTri.2 (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)), by decide⟩
example : edgeSum supEdge gT = 3 := by decide
def gB : GL (Fin 3) (ZMod 5) :=
  ⟨!![2, 1, 1; 0, 3, 0; 0, 0, 4], !![3, 4, 3; 0, 2, 0; 0, 0, 4], by decide, by decide⟩
theorem gB_mem : gB ∈ blockTri (blkOf 1 1) :=
  mem_blockTri.2 (by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide))
example : ((dBlk (blkOf 1 1) 1 gB : (ZMod 5)ˣ) : ZMod 5) = 3 := by rw [diag_block_det_val 1 gB_mem]; decide
example : ((dBlk (blkOf 1 1) 2 gB : (ZMod 5)ˣ) : ZMod 5) = 4 := by rw [diag_block_det_val 2 gB_mem]; decide
example : ((upperLeftBlock (show 1 ≤ 3 by decide) gB : GL (Fin 1) (ZMod 5)) : Matrix (Fin 1) (Fin 1) (ZMod 5)) = !![2] := by
  rw [upper_block_val_submatrix _ (blockTri_blkOf_le 1 1 gB_mem)]; decide
end Tests
end Formalism.L2.DIV
end


