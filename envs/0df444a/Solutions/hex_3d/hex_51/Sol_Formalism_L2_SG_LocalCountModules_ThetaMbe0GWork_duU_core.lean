-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.duU_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:38:15.071852+00:00
-- url     : https://prove2.me/submissions/5a433f55-4e57-4325-a177-6357ba110f16

import Definitions.hex_be.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_SecondProjConjEqFirstProj
import Definitions.hex_cb.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitaryGramLifts_FirstProjConjApply
import Theorems.hex_53.hex_52.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_conj_apply
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4e.hex_c5.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_dgR_coe
import Theorems.hex_d7.hex_df.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_duU_c_int
import Theorems.hex_0a.hex_61.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_duU_formG_sub
import Theorems.hex_8f.hex_dd.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_duU_sum_cor
import Theorems.hex_31.hex_81.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_eq_iff_ph
import Theorems.hex_11.hex_dc.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_algebraMap
import Theorems.hex_a9.hex_c7.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_apply
import Theorems.hex_ad.hex_77.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_conj_iotaTwo
import Theorems.hex_12.hex_0c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_corner
import Theorems.hex_6e.hex_05.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_iotaOne_inl
import Theorems.hex_69.hex_33.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_iotaOne_inr
import Theorems.hex_e5.hex_68.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_firstProj_zzPlus_conj
import Theorems.hex_4c.hex_42.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_ph2_algebraMap_eq
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne
import Theorems.hex_52.hex_14.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_secondProj_apply
import Theorems.hex_5c.hex_de.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_secondProj_zzPlus_conj
import Theorems.hex_ec.hex_9f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_trO_coe
import Theorems.hex_3e.hex_79.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_mem_R_of
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hs : M.split = some g) {T T' : F} {TT : M.R} {Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
    {Z Zσ : M.Mat (r + 1)} (hG : GHyp M g T T' TT Zh Z Zσ)
    (hdet : IsUnit (gramG (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T)
      (algebraMap F E T')).det)
    (w w' : Fin (r + 1) → M.R)
    (h : ∀ l : Fin (r + 1) → M.R,
      formG M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T) (algebraMap F E T')
          (iota1 hs l) (iota2 hs w) -
        formG M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T) (algebraMap F E T')
          (iota1 hs l) (iota2 hs w') ∈ M.L.O) :
    w - w' ∈ LL hs Zσ TT := by
  obtain ⟨G, hGd⟩ : ∃ G, gramG (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T)
      (algebraMap F E T') = G := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Ix r → E, (fun j => (M.L.cj : E →+* E) ((iota2 hs w j : M.L.O) : E) -
      (M.L.cj : E →+* E) ((iota2 hs w' j : M.L.O) : E)) = v := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Ix r → E, Matrix.mulVec G⁻¹ v = c := ⟨_, rfl⟩
  have hsum : ∀ l, ∑ i, ((iota1 hs l i : M.L.O) : E) * c i ∈ M.L.O := by
    intro l
    have := h l
    rw [duU_formG_sub, hGd, hv, hc] at this
    exact this
  have hint := duU_c_int hs c hsum
  have hGc : Matrix.mulVec G c = v := by
    rw [← hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hGd ▸ hdet), Matrix.one_mulVec]
  have hrow : ∀ i, ∑ j, ph1 g (G i j) * ph1 g (c j) = ph1 g (v i) := by
    intro i
    have := congrArg (ph1 g) (congrFun hGc i)
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul] at this
    exact this
  have hG11 : ∀ a b, ph1 g (G (Sum.inl a) (Sum.inl b)) = cor r a b (-T) := by
    intro a b; rw [← hGd]; simp [gramG, firstProj_corner, firstProj_algebraMap]
  have hG12 : ∀ a b, ph1 g (G (Sum.inl a) (Sum.inr b)) = (g.q : F)⁻¹ * (ph2 g (Zh a b) + cor r a b T) := by
    intro a b; rw [← hGd]; simp [gramG, firstProj_corner, firstProj_algebraMap, firstProj_conj_apply]
  have hG21 : ∀ a b, ph1 g (G (Sum.inr a) (Sum.inl b)) = (g.q : F)⁻¹ * (ph1 g (Zh b a) + cor r a b T) := by
    intro a b; rw [← hGd]; simp [gramG, firstProj_corner, firstProj_algebraMap]
  have hG22 : ∀ a b, ph1 g (G (Sum.inr a) (Sum.inr b)) =
      (g.q : F)⁻¹ * (g.q : F)⁻¹ * (-(ph1 g (Zh b a)) - ph2 g (Zh a b) - cor r a b (T + T')) := by
    intro a b; rw [← hGd]; simp [gramG, firstProj_corner, firstProj_algebraMap, firstProj_conj_apply]
  have hv1 : ∀ a, ph1 g (v (Sum.inl a)) = ph1 g (((w - w') a : M.R) : E) := by
    intro a; rw [← hv]; simp only [map_sub, firstProj_conj_iotaTwo, firstProj_iotaOne_inl, Pi.sub_apply]; push_cast
    rw [map_sub]
  have hv2 : ∀ a, ph1 g (v (Sum.inr a)) =
      (ph2 g (((w - w') a : M.R) : E) - ph1 g (((w - w') a : M.R) : E)) / (g.q : F) := by
    intro a; rw [← hv]; simp only [map_sub, firstProj_conj_iotaTwo, firstProj_iotaOne_inr, Pi.sub_apply]; push_cast
    simp only [map_sub]; ring
  have E1 : ∀ a, ∑ b, cor r a b (-T) * ph1 g (c (Sum.inl b)) +
      ∑ b, (g.q : F)⁻¹ * (ph2 g (Zh a b) + cor r a b T) * ph1 g (c (Sum.inr b)) =
        ph1 g (((w - w') a : M.R) : E) := by
    intro a; rw [← hv1, ← hrow, Fintype.sum_sum_type]; simp only [hG11, hG12]
  have E2 : ∀ a, ∑ b, (g.q : F)⁻¹ * (ph1 g (Zh b a) + cor r a b T) * ph1 g (c (Sum.inl b)) +
      ∑ b, (g.q : F)⁻¹ * (g.q : F)⁻¹ * (-(ph1 g (Zh b a)) - ph2 g (Zh a b) - cor r a b (T + T')) *
        ph1 g (c (Sum.inr b)) =
        (ph2 g (((w - w') a : M.R) : E) - ph1 g (((w - w') a : M.R) : E)) / (g.q : F) := by
    intro a; rw [← hv2, ← hrow, Fintype.sum_sum_type]; simp only [hG21, hG22]
  have hc1 : ∀ b, ph1 g (c (Sum.inl b)) ∈ 𝒪[F] := fun b => hint (Sum.inl b)
  have hc2 : ∀ b, ph1 g (c (Sum.inr b)) ∈ 𝒪[F] := fun b => hint (Sum.inr b)
  let m : Fin (r + 1) → M.R := fun b =>
    ⟨g.e.symm (ph1 g (c (Sum.inr b)), ph1 g (c (Sum.inr b)) - (g.q : F) * ph1 g (c (Sum.inl b))),
      mem_R_of hs _ ⟨_, hc2 b⟩ ⟨_, sub_mem (hc2 b) (mul_mem g.q.2 (hc1 b))⟩ ⟨_, hc1 b⟩ (by simp)
        (by show ph1 g (c (Sum.inr b)) - (ph1 g (c (Sum.inr b)) - (g.q : F) * ph1 g (c (Sum.inl b))) =
              (g.q : F) * ph1 g (c (Sum.inl b)); ring)⟩
  have hm1 : ∀ b, ph1 g ((m b : M.R) : E) = ph1 g (c (Sum.inr b)) := by intro b; simp [m, firstProj_apply]
  have hm2 : ∀ b, ph2 g ((m b : M.R) : E) = ph1 g (c (Sum.inr b)) - (g.q : F) * ph1 g (c (Sum.inl b)) := by
    intro b; simp [m, secondProj_apply]
  have htr : ((trO hs (m (Fin.last r)) : 𝒪[F]) : F) = ph1 g (c (Sum.inl (Fin.last r))) := by
    rw [trO_coe, ← firstProj_apply, ← secondProj_apply, hm1, hm2, div_eq_iff (q_ne g)]; ring
  have hZσ : ∀ a b, ((Zσ.Z a b : M.R) : E) = HermSp.ZZplusOf M (Zh.map M.L.cj) T T' a b := by
    intro a b; have := congrFun (congrFun hG.2.2.2.2.1 a) b; simpa using this
  have hTT1 : ph1 g (TT : E) = T := by rw [firstProj_apply, hG.2.2.1]
  have hTT2 : ph2 g (TT : E) = T' := by rw [secondProj_apply, hG.2.2.1]
  have hcoe : ∀ a, ((llMap hs Zσ TT m a : M.R) : E) =
      ∑ b, ((Zσ.Z a b : M.R) : E) * ((m b : M.R) : E) -
        (TT : E) * algebraMap F E (ph1 g (c (Sum.inl (Fin.last r)))) * (((eV (M := M) r) a : M.R) : E) := by
    intro a
    simp only [llMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    push_cast
    rw [dgR_coe, htr]
  have heV1 : ∀ a, ph1 g (((eV (M := M) r) a : M.R) : E) = if a = Fin.last r then 1 else 0 := by
    intro a; by_cases ha : a = Fin.last r
    · subst ha; simp [eV]
    · simp [eV, ha]
  have heV2 : ∀ a, ph2 g (((eV (M := M) r) a : M.R) : E) = if a = Fin.last r then 1 else 0 := by
    intro a; by_cases ha : a = Fin.last r
    · subst ha; simp [eV]
    · simp [eV, ha]
  refine AddMonoidHom.mem_range.2 ⟨m, ?_⟩
  funext a
  apply Subtype.ext
  apply (eq_iff_ph (g := g) _ _).2
  constructor
  · rw [hcoe a]
    simp only [map_sub, map_sum, map_mul, hZσ, firstProj_zzPlus_conj hs, hm1, hTT1, firstProj_algebraMap, heV1]
    rw [← E1 a]
    have hk : T * ph1 g (c (Sum.inl (Fin.last r))) * (if a = Fin.last r then (1 : F) else 0) =
        ∑ b, cor r a b T * ph1 g (c (Sum.inl b)) := by
      rw [duU_sum_cor]; split_ifs <;> simp
    rw [hk]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold cor; split_ifs <;> ring
  · rw [hcoe a]
    simp only [map_sub, map_sum, map_mul, hZσ, secondProj_zzPlus_conj hs, hm2, hTT2, ph2_algebraMap_eq, heV2]
    have hD2 : ph2 g (((w - w') a : M.R) : E) = ph1 g (((w - w') a : M.R) : E) +
        (g.q : F) * ((ph2 g (((w - w') a : M.R) : E) - ph1 g (((w - w') a : M.R) : E)) / (g.q : F)) := by
      rw [mul_div_cancel₀ _ (q_ne g)]; ring
    rw [hD2, ← E2 a, ← E1 a]
    have hk : T' * ph1 g (c (Sum.inl (Fin.last r))) * (if a = Fin.last r then (1 : F) else 0) =
        ∑ b, cor r a b T' * ph1 g (c (Sum.inl b)) := by
      rw [duU_sum_cor]; split_ifs <;> simp
    rw [hk]
    simp only [mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hq := q_ne g
    unfold cor; split_ifs <;> field_simp <;> ring
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
