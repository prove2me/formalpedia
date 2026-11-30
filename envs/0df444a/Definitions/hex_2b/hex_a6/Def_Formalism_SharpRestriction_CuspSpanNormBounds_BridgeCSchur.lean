-- Prove2me | Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:44.430799+00:00
-- url     : https://prove2.me/theorems/2ba61893-3b37-4094-8c7a-8e69f34bf68d
-- title:
--   Bridge CSchur
-- statement:
--   Definitions and structural lemmas for Bridge CSchur, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSchur.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_26.hex_62.Thm_Formalism_REAL_indefinite_unitary_unimodular
import Theorems.hex_f4.hex_3c.Thm_Formalism_REAL_invInvariant_of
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
import Theorems.hex_ce.hex_8b.Thm_UpperTheory_Reformulated_B_InvolutionInvariants_invInvariant_of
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
section Schur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Schur
section Orth
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
structure SqRep (μ : Measure G) (ρ : G → (H →L[ℂ] H)) : Prop where
  one : ρ 1 = 1
  mul : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)
  iso : ∀ g v, ‖ρ g v‖ = ‖v‖
  cont : ∀ v, Continuous fun g => ρ g v
  sq : ∀ v w, MemLp (fun g => ⟪w, ρ g v⟫_ℂ) 2 μ
variable {μ : Measure G} {ρ : G → (H →L[ℂ] H)}
theorem star_inner_lemma_2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := by
  first
  | exact inner_conj_symm y x
  | exact inner_conj_symm x y
  | simp
theorem SqRep.memLp' (h : SqRep μ ρ) (v w : H) : MemLp (fun g => ⟪ρ g v, w⟫_ℂ) 2 μ := by
  have e : (fun g => ⟪ρ g v, w⟫_ℂ) = fun g => star ⟪w, ρ g v⟫_ℂ := by
    funext g
    exact (star_inner_lemma_2 w (ρ g v)).symm
  rw [e]
  first
  | exact (h.sq v w).congr_norm (h.sq v w).1.star (ae_of_all _ fun g => (norm_star _).symm)
  | exact (h.sq v w).star
  | exact (h.sq v w).congr_norm (continuous_star.comp_aestronglyMeasurable (h.sq v w).1)
      (ae_of_all _ fun g => (norm_star _).symm)
def Tlin (h : SqRep μ ρ) (v : H) : H →ₗ[ℂ] Lp ℂ 2 μ where
  toFun w := (h.memLp' v w).toLp _
  map_add' w w' := by
    rw [← MemLp.toLp_add]
    congr 1
    funext g
    simp [inner_add_right]
  map_smul' c w := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    funext g
    simp [inner_smul_right]
theorem Tlin_coe (h : SqRep μ ρ) (v w : H) : (Tlin h v w : G → ℂ) =ᵐ[μ] fun g => ⟪ρ g v, w⟫_ℂ := by
  first
  | exact (h.memLp' v w).coeFn_toLp
  | exact MemLp.coeFn_toLp _
variable [CompleteSpace H]
theorem Tlin_cont (h : SqRep μ ρ) (v : H) : Continuous (Tlin h v) := by
  refine LinearMap.continuous_of_seq_closed_graph (Tlin h v) ?_
  intro u x y hu hy
  have h2 : Filter.Tendsto (fun n => eLpNorm (⇑(Tlin h v (u n)) - ⇑y) 2 μ) Filter.atTop (nhds 0) := by
    first
    | exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => Tlin h v (u n)) y).1 hy
    | exact Lp.tendsto_Lp_iff_tendsto_eLpNorm'.1 hy
  have hm : TendstoInMeasure μ (fun n => ⇑(Tlin h v (u n))) Filter.atTop ⇑y :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun n => Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable _) h2
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have hall : ∀ᵐ g ∂μ, ∀ n, (Tlin h v (u n) : G → ℂ) g = ⟪ρ g v, u n⟫_ℂ :=
    ae_all_iff.2 fun n => Tlin_coe h v (u n)
  refine Lp.ext ?_
  filter_upwards [hae, hall, Tlin_coe h v x] with g hg hg' hx
  rw [hx]
  have ht : Filter.Tendsto (fun i => ⟪ρ g v, u (ns i)⟫_ℂ) Filter.atTop (nhds ⟪ρ g v, x⟫_ℂ) :=
    (tendsto_const_nhds (x := ρ g v)).inner (hu.comp hns.tendsto_atTop)
  have hg2 : Filter.Tendsto (fun i => ⟪ρ g v, u (ns i)⟫_ℂ) Filter.atTop (nhds (y g)) := by
    simpa only [hg'] using hg
  exact tendsto_nhds_unique hg2 ht
def Tcl (h : SqRep μ ρ) (v : H) : H →L[ℂ] Lp ℂ 2 μ := ⟨Tlin h v, Tlin_cont h v⟩
end Orth
section Orth
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)}
def Iint (μ : Measure G) (ρ : G → (H →L[ℂ] H)) (v w v' w' : H) : ℂ := ∫ g, ⟪w, ρ g v⟫_ℂ * star ⟪w', ρ g v'⟫_ℂ ∂μ
variable [CompleteSpace H]
def Aop (h : SqRep μ ρ) (v v' : H) : H →L[ℂ] H := (ContinuousLinearMap.adjoint (Tcl h v)).comp (Tcl h v')
end Orth
section Orth2
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableMul G] [MeasurableInv G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {μ : Measure G} {ρ : G → (H →L[ℂ] H)} {ρ' : G → (H' →L[ℂ] H')}
def Bop (h : SqRep μ ρ) (h' : SqRep μ ρ') (v : H) (v' : H') : H' →L[ℂ] H :=
  (ContinuousLinearMap.adjoint (Tcl h v)).comp (Tcl h' v')
end Orth2
section UJ
variable {n : ℕ} {ε : Fin n → Bool}
instance instInvInvMuG : (Formalism.REAL.muG ε).IsInvInvariant :=
  ⟨Formalism.REAL.invInvariant_of Formalism.REAL.indefinite_unitary_unimodular n ε⟩
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end UJ
end Formalism.MainNotions.BridgeCSchur
end


