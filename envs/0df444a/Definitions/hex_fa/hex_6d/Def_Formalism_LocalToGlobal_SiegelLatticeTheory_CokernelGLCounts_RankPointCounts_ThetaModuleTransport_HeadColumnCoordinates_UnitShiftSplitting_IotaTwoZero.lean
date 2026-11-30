-- Prove2me | Definitions.hex_fa.hex_6d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_IotaTwoZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_IotaTwoZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:45:28.241137+00:00
-- url     : https://prove2.me/theorems/fa6db502-d099-5fc7-b369-cb5fe1472ecc
-- title:
--   Iota Two Zero
-- statement:
--   Definitions and structural lemmas for Iota Two Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/UnitShiftSplitting/IotaTwoZero.lean

import Definitions.hex_93.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_EmbeddingSecondCoefficient
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_84.hex_ff.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_embedding_firstCoefficient
import Theorems.hex_61.hex_04.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_embedding_secondCoefficient
import Theorems.hex_75.hex_98.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_firstComponent_gram_rows
import Theorems.hex_4c.hex_88.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_gram_rows_firstEmbedding
import Theorems.hex_d7.hex_f7.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_gram_rows_secondEmbedding
import Theorems.hex_a2.hex_7f.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_iotaOne_add
import Theorems.hex_3a.hex_92.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_iotaTwo_add
import Theorems.hex_b0.hex_5b.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_secondComponent_gram_rows
import Theorems.hex_2a.hex_9b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_comp_of_mem_R
import Theorems.hex_3e.hex_b6.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mem_O_of_comp
import Theorems.hex_09.hex_56.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_q_ne
import Theorems.hex_ec.hex_9f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_trO_coe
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ} (hs : M.split = some g)
abbrev RelG (g : SplitG M.L) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F) : Submodule M.L.O (Ix r → M.L.O) :=
  relG M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T) (algebraMap F E T')
abbrev DG (g : SplitG M.L) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F) : Type :=
  DDg M.L.O (M.L.cj : E →+* E) (algebraMap F E ((g.q : F)⁻¹)) Zh (algebraMap F E T) (algebraMap F E T')
def cOf (m m' : Fin (r + 1) → M.R) : Ix r → M.L.O
  | Sum.inl a => ⟨g.e.symm ((trO hs (m a) : F), (trO hs (m' a) : F)),
      mem_O_of_comp g _ (by simpa using (trO hs (m a)).2) (by simpa using (trO hs (m' a)).2)⟩
  | Sum.inr a => ⟨g.e.symm ((g.e (m a : E)).1, (g.e (m' a : E)).1),
      mem_O_of_comp g _ (by simpa using (comp_of_mem_R hs (m a).2).1)
        (by simpa using (comp_of_mem_R hs (m' a).2).1)⟩
theorem mOf1_cOf (m m' : Fin (r + 1) → M.R) : mOf1 hs (cOf hs m m') = m := by
  funext a; apply Subtype.ext; apply g.e.injective
  rw [embedding_firstCoefficient]
  simp only [cOf, AlgEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  simp only [trO_coe]
  field_simp [q_ne g]
  ring
theorem mOf2_cOf (m m' : Fin (r + 1) → M.R) : mOf2 hs (cOf hs m m') = m' := by
  funext a; apply Subtype.ext; apply g.e.injective
  rw [embedding_secondCoefficient]
  simp only [cOf, AlgEquiv.apply_symm_apply]
  refine Prod.ext rfl ?_
  simp only [trO_coe]
  field_simp [q_ne g]
  ring
variable {Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E} {T T' : F} {TT : M.R} {Z Zσ : M.Mat (r + 1)}
variable (hTT : g.e (TT : E) = (T, T')) (hZ : Z.Z.map M.R.subtype = HermSp.ZZplusOf M Zh T T')
  (hZσ : Zσ.Z.map M.R.subtype = HermSp.ZZplusOf M (Zh.map M.L.cj) T T')
include hTT hZ hZσ in
theorem rel_iff (Y : Ix r → M.L.O) :
    Y ∈ RelG g Zh T T' ↔ cmp1 hs Y ∈ LL hs Z TT ∧ cmp2 hs Y ∈ LL hs Zσ TT := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨AddMonoidHom.mem_range.2 ⟨_, (firstComponent_gram_rows hs hTT hZ c Y hc).symm⟩,
      AddMonoidHom.mem_range.2 ⟨_, (secondComponent_gram_rows hs hTT hZσ c Y hc).symm⟩⟩
  · rintro ⟨hm, hm'⟩
    obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 hm
    obtain ⟨m', hm'⟩ := AddMonoidHom.mem_range.1 hm'
    have hq := q_ne g
    have hmc : llMap hs Z TT (mOf1 hs (cOf hs m m')) = cmp1 hs Y := by rw [mOf1_cOf]; exact hm
    have hmc' : llMap hs Zσ TT (mOf2 hs (cOf hs m m')) = cmp2 hs Y := by rw [mOf2_cOf]; exact hm'
    refine ⟨cOf hs m m', fun j => ?_⟩
    have h1 : ∀ b, g.e ((cmp1 hs Y b : M.R) : E) = ((g.e (∑ i, (cOf hs m m' i : E) * GG (g := g) Zh T T' i (Sum.inl b))).1, (g.e (∑ i, (cOf hs m m' i : E) * GG (g := g) Zh T T' i (Sum.inl b))).1 + (g.q : F) * (g.e (∑ i, (cOf hs m m' i : E) * GG (g := g) Zh T T' i (Sum.inr b))).1) :=
      fun b => by rw [← hmc]; exact (gram_rows_firstEmbedding hs hTT hZ (cOf hs m m') b).symm
    have h2 : ∀ b, g.e ((cmp2 hs Y b : M.R) : E) = ((g.e (∑ i, (cOf hs m m' i : E) * GG (g := g) Zh T T' i (Sum.inl b))).2, (g.e (∑ i, (cOf hs m m' i : E) * GG (g := g) Zh T T' i (Sum.inl b))).2 + (g.q : F) * (g.e (∑ i, (cOf hs m m' i : E) * GG (g := g) Zh T T' i (Sum.inr b))).2) :=
      fun b => by rw [← hmc']; exact (gram_rows_secondEmbedding hs hTT hZσ (cOf hs m m') b).symm
    apply g.e.injective
    rcases j with b | b
    · have a1 := congrArg Prod.fst (h1 b)
      have a2 := congrArg Prod.fst (h2 b)
      rw [embedding_firstComponent] at a1; rw [embedding_secondComponent] at a2
      exact Prod.ext a1 a2
    · have a1 := congrArg Prod.fst (h1 b)
      have a2 := congrArg Prod.fst (h2 b)
      have b1 := congrArg Prod.snd (h1 b)
      have b2 := congrArg Prod.snd (h2 b)
      rw [embedding_firstComponent] at a1 b1; rw [embedding_secondComponent] at a2 b2
      simp only at a1 a2 b1 b2
      refine Prod.ext ?_ ?_
      · apply mul_left_cancel₀ hq; linear_combination b1 - a1
      · apply mul_left_cancel₀ hq; linear_combination b2 - a2
theorem iotaOne_zero : iota1 hs (0 : Fin (r + 1) → M.R) = 0 := by
  have h := iotaOne_add hs (0 : Fin (r + 1) → M.R) 0
  rw [add_zero] at h
  exact (add_eq_left.1 h.symm)
theorem iotaTwo_zero : iota2 hs (0 : Fin (r + 1) → M.R) = 0 := by
  have h := iotaTwo_add hs (0 : Fin (r + 1) → M.R) 0
  rw [add_zero] at h
  exact (add_eq_left.1 h.symm)
def iota1H : (Fin (r + 1) → M.R) →+ (Ix r → M.L.O) where
  toFun := iota1 hs
  map_zero' := iotaOne_zero hs
  map_add' := iotaOne_add hs
def iota2H : (Fin (r + 1) → M.R) →+ (Ix r → M.L.O) where
  toFun := iota2 hs
  map_zero' := iotaTwo_zero hs
  map_add' := iotaTwo_add hs
include hTT hZ hZσ in

def toP : DG g Zh T T' →+ DD1 hs Z TT × DD1 hs Zσ TT :=
  QuotientAddGroup.lift (RelG g Zh T T').toAddSubgroup
    (((QuotientAddGroup.mk' (LL hs Z TT)).comp (cmp1 hs)).prod ((QuotientAddGroup.mk' (LL hs Zσ TT)).comp (cmp2 hs)))
    (fun Y hY => by
      obtain ⟨h1, h2⟩ := (rel_iff hs hTT hZ hZσ Y).1 hY
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.prod_apply, AddMonoidHom.coe_comp, Function.comp_apply,
        QuotientAddGroup.mk'_apply]
      exact Prod.ext ((QuotientAddGroup.eq_zero_iff _).2 h1) ((QuotientAddGroup.eq_zero_iff _).2 h2))
include hTT hZ hZσ in

def ofP : DD1 hs Z TT × DD1 hs Zσ TT →+ DG g Zh T T' :=
  AddMonoidHom.coprod
    (QuotientAddGroup.lift (LL hs Z TT) ((RelG g Zh T T').mkQ.toAddMonoidHom.comp (iota1H hs))
      (fun l hl => by
        show Submodule.Quotient.mk (iota1 hs l) = (0 : DG g Zh T T')
        refine (Submodule.Quotient.mk_eq_zero _).2 ((rel_iff hs hTT hZ hZσ _).2 ⟨?_, ?_⟩)
        · rw [firstComponent_iotaOne]; exact hl
        · rw [secondComponent_iotaOne]; exact zero_mem _))
    (QuotientAddGroup.lift (LL hs Zσ TT) ((RelG g Zh T T').mkQ.toAddMonoidHom.comp (iota2H hs))
      (fun l hl => by
        show Submodule.Quotient.mk (iota2 hs l) = (0 : DG g Zh T T')
        refine (Submodule.Quotient.mk_eq_zero _).2 ((rel_iff hs hTT hZ hZσ _).2 ⟨?_, ?_⟩)
        · rw [firstComponent_iotaTwo]; exact zero_mem _
        · rw [secondComponent_iotaTwo]; exact hl))
theorem toP_mk (Y : Ix r → M.L.O) :
    toP hs hTT hZ hZσ (Submodule.Quotient.mk Y : DG g Zh T T') =
      ((QuotientAddGroup.mk (cmp1 hs Y) : DD1 hs Z TT), (QuotientAddGroup.mk (cmp2 hs Y) : DD1 hs Zσ TT)) :=
  rfl
theorem ofP_mk (l w : Fin (r + 1) → M.R) :
    ofP hs hTT hZ hZσ ((QuotientAddGroup.mk l : DD1 hs Z TT), (QuotientAddGroup.mk w : DD1 hs Zσ TT)) =
      (Submodule.Quotient.mk (iota1 hs l + iota2 hs w) : DG g Zh T T') :=
  rfl
def splitQ : DG g Zh T T' ≃+ DD1 hs Z TT × DD1 hs Zσ TT where
  toFun := toP hs hTT hZ hZσ
  invFun := ofP hs hTT hZ hZσ
  left_inv x := by
    obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [toP_mk, ofP_mk, iota_cmp]
  right_inv p := by
    obtain ⟨x, y⟩ := p
    obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [ofP_mk, toP_mk, map_add, map_add, firstComponent_iotaOne, secondComponent_iotaOne, firstComponent_iotaTwo, secondComponent_iotaTwo, add_zero, zero_add]
  map_add' := (toP hs hTT hZ hZσ).map_add
end Formalism.L2.SG.LocalCountModules.AlgGSplit


