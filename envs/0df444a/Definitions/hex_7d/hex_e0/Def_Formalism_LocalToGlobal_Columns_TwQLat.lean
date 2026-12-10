-- Prove2me | Definitions.hex_7d.hex_e0.Def_Formalism_LocalToGlobal_Columns_TwQLat
-- name    : Formalism_LocalToGlobal_Columns_TwQLat
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T12:06:10.496595+00:00
-- url     : https://prove2.me/theorems/7de03383-4042-518b-9148-705a8421b4a9
-- title:
--   Tw QLat
-- statement:
--   Definitions and structural lemmas for Tw QLat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLat.lean

import Definitions.hex_37.hex_2e.Def_Formalism_LocalToGlobal_Columns_TwQTop
import Definitions.hex_c8.hex_c6.Def_Formalism_LocalToGlobal_Columns_MemLocPOfSmul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_3c.hex_5a.Thm_Formalism_L2_Col_CoordAt_zero
import Theorems.hex_bf.hex_7e.Thm_Formalism_L2_Col_DetChrL_frame_exists
import Theorems.hex_78.hex_e0.Thm_Formalism_L2_Col_FunAt_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_14.Thm_Formalism_L2_Col_LinOn_zero
import Theorems.hex_b2.hex_03.Thm_Formalism_L2_Col_qdf_at_inv
import Theorems.hex_aa.hex_74.Thm_Formalism_L2_Col_toGLm_mulVec
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG Formalism.HermitianLatticesTheory
section QLat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
theorem qdf_frExists : FrExists (n := n) ST SG Q := fun d P => DetChrL.frame_exists P.1 d.2.lat
abbrev qPi (q : QLoc hc n Q Θ) (P : Q) : E ⊗[F] Formalism.L2.Herm.Af F →+* (qv F P.1).adicCompletion F :=
  ((RingHom.fst _ _).comp (q.sp P).toRingHom).comp (prV (E := E) (qv F P.1))
theorem qdf_at_val (q : QLoc hc n Q Θ) (P : Q) (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) :
    ((q.at P x : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) = (x : Matrix (Fin n) (Fin n) _).map (qPi q P) := rfl
theorem qdf_phi_int (q : QLoc hc n Q Θ) (P : Q) (r : 𝓞 E) : q.phi P (r : E) ∈ (qv F P.1).adicCompletionIntegers F := by
  have h : Formalism.UG.inclE (F := F) ((qv F P.1).adicCompletion F) (r : E) ∈ Formalism.BasicNotions.intV E (qv F P.1) :=
    Subring.subset_closure (Or.inl ⟨⟨(r : E), r, rfl⟩, rfl⟩)
  exact ((q.sp_int P _).1 h).1
theorem qdf_pi_int (q : QLoc hc n Q Θ) (P : Q) {a : E ⊗[F] Formalism.L2.Herm.Af F} (ha : a ∈ Formalism.L2.Herm.intAf F E) :
    qPi q P a ∈ (qv F P.1).adicCompletionIntegers F := by
  have hle : Formalism.L2.Herm.intAf F E ≤
      (Formalism.BasicNotions.intV E (qv F P.1)).comap (Formalism.UG.prV (E := E) (qv F P.1)) := by
    refine Subring.closure_le.2 ?_
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · refine Subring.mem_comap.2 (Subring.subset_closure (Or.inl ⟨x, ?_⟩))
      simp [Formalism.UG.prV]
    · have hy : ∀ v, (y : Formalism.L2.Herm.Af F) v ∈ v.adicCompletionIntegers F := y.2
      refine Subring.mem_comap.2 (Subring.subset_closure (Or.inr ⟨⟨(y : Formalism.L2.Herm.Af F) (qv F P.1), hy _⟩, ?_⟩))
      simp [Formalism.UG.prV] <;> rfl
  exact ((q.sp_int P _).1 (hle ha)).1
theorem qdf_phi_unit (q : QLoc hc n Q Θ) (P : Q) {s : 𝓞 E} (hs : s ∉ P.1.asIdeal) :
    q.phi P (s : E) ≠ 0 ∧ (q.phi P (s : E))⁻¹ ∈ (qv F P.1).adicCompletionIntegers F := by
  have h1 : Valued.v (q.phi P (s : E)) ≤ 1 := qdf_phi_int q P s
  have h2 : ¬ Valued.v (q.phi P (s : E)) < 1 := fun h => hs ((q.sp_P P s).1 h)
  have hv : Valued.v (q.phi P (s : E)) = 1 := le_antisymm h1 (not_lt.1 h2)
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, map_zero] at hv
    exact zero_ne_one hv
  · show Valued.v (q.phi P (s : E))⁻¹ ≤ 1
    rw [map_inv₀, hv, inv_one]
theorem qdf_phi_intAt (q : QLoc hc n Q Θ) (P : Q) {a : E} (h : IntAt P.1 a) : q.phi P a ∈ (qv F P.1).adicCompletionIntegers F := by
  obtain ⟨r, s, hs, h⟩ := h
  have hu := qdf_phi_unit q P hs
  have hm : q.phi P (s : E) * q.phi P a = q.phi P (r : E) := by
    rw [← map_mul]
    exact congrArg (q.phi P) h
  have ha : q.phi P a = q.phi P (r : E) * (q.phi P (s : E))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hu.1, mul_comm]
    exact hm
  rw [ha]
  exact mul_mem (qdf_phi_int q P r) hu.2
theorem qdf_frLat (q : QLoc hc n Q Θ) : FrLat ST SG q := by
  intro x p hx P
  have hN : p.deco.1.N = Formalism.UG.CS.globLat (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (stdLat E n) := by
    rw [← hx, rlc_decoOf_val hc n ST SG x.2]; rfl
  set fr := p.fr P with hfr

  have hfrN : ∀ w ∈ p.deco.1.N, ∀ i, q.phi P ((fr.symm w) i) ∈ (qv F P.1).adicCompletionIntegers F := by
    intro w hw i
    have h1 : fr (fr.symm w) ∈ p.deco.1.at P.1 := by
      rw [LinearEquiv.apply_symm_apply]
      exact (mem_locP P.1 _ w).2 ⟨1, P.1.isPrime.one_notMem, by rw [one_smul]; exact hw⟩
    have h2 : fr.symm w ∈ stdAt E n P.1 := (p.2 P (fr.symm w)).1 h1
    exact qdf_phi_intAt q P ((mem_localization_standardLattice P.1 _).1 h2 i)
  have hFinv : ((bc (q.phi P) (qGL n fr))⁻¹ : GL (Fin n) _) = bc (q.phi P) (qGL n fr.symm) := by
    rw [← map_inv]; congr 1
  constructor
  ·
    set xm : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F) := x.1 with hxm
    have key : ∀ z ∈ Formalism.L2.Herm.hatL (F := F) (Formalism.UG.CS.globLat (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (stdLat E n)), ∀ i,
        ((((bc (q.phi P) (qGL n fr))⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ (fun k => qPi q P (z k))) i ∈
          (qv F P.1).adicCompletionIntegers F := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, rfl⟩ := hz
        intro i
        rw [hFinv]
        have e1 : ((bc (q.phi P) (qGL n fr.symm) : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ (fun k => qPi q P (iA F E (w k))) =
            fun k => q.phi P ((fr.symm w) k) := by
          funext k
          rw [← toGLm_mulVec fr.symm w]
          exact (RingHom.map_mulVec (q.phi P) _ w k).symm
        rw [e1]
        exact hfrN w (by rw [hN]; exact hw) i
      | zero =>
        intro i
        have e0 : (fun k => qPi q P ((0 : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) k)) = 0 := by funext k; simp
        rw [e0, Matrix.mulVec_zero]
        exact zero_mem _
      | add z1 z2 _ _ h1 h2 =>
        intro i
        have e2 : (fun k => qPi q P ((z1 + z2) k)) = (fun k => qPi q P (z1 k)) + (fun k => qPi q P (z2 k)) := by
          funext k; simp
        rw [e2, Matrix.mulVec_add]
        exact add_mem (h1 i) (h2 i)
      | smul a z1 _ h1 =>
        intro i
        have e2 : (fun k => qPi q P ((a • z1) k)) = qPi q P (a : E ⊗[F] Formalism.L2.Herm.Af F) • (fun k => qPi q P (z1 k)) := by
          funext k
          show qPi q P ((a : E ⊗[F] Formalism.L2.Herm.Af F) * z1 k) = _
          rw [map_mul]; rfl
        rw [e2, Matrix.mulVec_smul]
        exact mul_mem (qdf_pi_int q P a.2) (h1 i)
    intro i j
    have hz : (fun k => (xm : Matrix (Fin n) (Fin n) _) k j) ∈ Formalism.L2.Herm.hatL (F := F)
        (Formalism.UG.CS.globLat (x : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (stdLat E n)) := by
      refine (Formalism.UG.P.span_recovery_of_integral_adelic_approx Formalism.UG.P.integral_adele_approximation_holds F E (Fin n) (stdLat E n)
        (Module.Finite.iff_fg.2 (stdLat_lattice (E := E) (n := n)).fg) (stdLat_lattice (E := E) (n := n)).span_eq_top xm _).2 ?_
      have e3 : (((xm⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
          fun k => (xm : Matrix (Fin n) (Fin n) _) k j) = fun k => iA F E ((Pi.single j (1 : E) : Sp E n) k) := by
        have : (fun k => (xm : Matrix (Fin n) (Fin n) _) k j) =
            (xm : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) *ᵥ Pi.single j (1 : E ⊗[F] Formalism.L2.Herm.Af F) := by
          funext k; rw [Matrix.mulVec_single_one]; rfl
        rw [this, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
        funext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [Pi.single_apply, hk]
      rw [e3]
      exact Submodule.subset_span ⟨Pi.single j 1, by
        have := single_mem_stdLat (E := E) (n := n) j 1
        simpa using this, rfl⟩
    have := key _ hz i
    have e7 : ((((bc (q.phi P) (qGL n fr))⁻¹ * q.at P xm : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) i j) =
        ((((bc (q.phi P) (qGL n fr))⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
          fun k => qPi q P ((xm : Matrix (Fin n) (Fin n) _) k j)) i := by
      rw [Units.val_mul, qdf_at_val]; rfl
    rw [e7]
    exact this
  ·
    intro i j
    have e0 : (((bc (q.phi P) (qGL n fr))⁻¹ * q.at P x)⁻¹ : GL (Fin n) _) = (q.at P x)⁻¹ * bc (q.phi P) (qGL n fr) := by
      rw [_root_.mul_inv_rev, inv_inv]
    rw [e0]
    have hcol : fr (Pi.single j 1) ∈ p.deco.1.at P.1 :=
      (p.2 P (Pi.single j 1)).2 ((mem_localization_standardLattice P.1 _).2 fun k => ⟨if k = j then 1 else 0, 1, P.1.isPrime.one_notMem, by
        by_cases hk : k = j <;> simp [Pi.single_apply, hk]⟩)
    obtain ⟨s, hs, hsN⟩ := (mem_locP P.1 _ _).1 hcol
    rw [hN] at hsN
    have hpull := (mem_globLat x.1 (s • fr (Pi.single j 1))).1 hsN
    obtain ⟨hne, hinv⟩ := qdf_phi_unit q P hs
    have e4 : ((((q.at P x)⁻¹ * bc (q.phi P) (qGL n fr) : GL (Fin n) _)) : Matrix (Fin n) (Fin n) _) i j =
        (q.phi P (s : E))⁻¹ * qPi q P (pullV x.1 (s • fr (Pi.single j 1)) i) := by
      have e5 : qPi q P (pullV x.1 (s • fr (Pi.single j 1)) i) =
          ((((q.at P x)⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ fun k => q.phi P ((s • fr (Pi.single j 1)) k)) i := by
        unfold pullV
        rw [RingHom.map_mulVec, ← qdf_at_inv, qdf_at_val]
        rfl
      rw [e5]
      have e6 : (fun k => q.phi P ((s • fr (Pi.single j 1)) k)) = q.phi P (s : E) • fun k => q.phi P ((fr (Pi.single j 1)) k) := by
        funext k
        simp [Submodule.smul_def, Algebra.smul_def]
      rw [e6, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, Units.val_mul,
        Matrix.mul_apply]
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
    rw [e4]
    exact mul_mem hinv (qdf_pi_int q P (hpull i))
variable {H : Subgroup (GLG E n SG)}
def recClsFOf' (hS : DecoPtSurj hc n ST SG) (hQ : QOff (F := F) ST SG Q) (q : QLoc hc n Q Θ)
    (s : DecoFCl (K := K) n ST SG Q H Θ → DecoF E n ST SG Q)
    (hs : ∀ c, (Quotient.mk'' (s c) : DecoFCl (K := K) n ST SG Q H Θ) = c) : RecClsF hc n ST SG Q H q s :=
  recClsFOf hS hQ q (qdf_frLat q) qdf_frExists s hs
end QLat
end Formalism.L2.Col


