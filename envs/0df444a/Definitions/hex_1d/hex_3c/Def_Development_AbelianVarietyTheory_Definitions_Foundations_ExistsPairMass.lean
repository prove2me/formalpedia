-- Prove2me | Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsPairMass
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_ExistsPairMass
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T05:16:11.46798+00:00
-- url     : https://prove2.me/theorems/1d3c2c9b-c771-52f2-b93a-246a8180224e
-- title:
--   Exists Pair Mass
-- statement:
--   Definitions and structural lemmas for Exists Pair Mass, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsPairMass.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_20.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfIdem
import Definitions.hex_08.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Hilbert90IntegralIdelesOfMovedPrimes
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmFiniteAdeleIntegralSeparatedComplete
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_2c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTermsNormsIndependentRepresenta
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f2.hex_a9.Thm_GlobalTheory_IntAdeleComplete_integral_separated_complete
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_NormSum_VacMove_exists_half_idem
import Theorems.hex_44.hex_e1.Thm_GlobalTheory_NormSum_VacMove_exists_nat_denom
import Theorems.hex_c3.hex_e3.Thm_GlobalTheory_NormSum_VacMove_zeroAt_mul
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_48.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_last
import Theorems.hex_38.hex_bd.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_mid
import Theorems.hex_d6.hex_2e.Thm_ReciprocityTheory_MultiplicativeHeights_waExt_zero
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_last
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_mid
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.waExt_zero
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
namespace GlobalTheory.NormSum.Model
theorem wd_zero (D : D7) (T : Tor D) {a d : ℕ} (G : VC D a d → ℂ) : Wd D T 0 G = G := by
  funext z
  simp [Wd, wdPh, ee, qH, U, Hf]
theorem pres_vac (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {a d : ℕ} (e0 : VC D a d → ℂ) :
    Pres D cc δ 1 e0 e0 := by
  have h0 : pt D (tor0 D cc δ) δ (0 : Matrix (Fin d) (Fin a) D.host.E) = 0 := by
    funext τ i j
    simp [pt, embV, tor0]
  refine ⟨1, fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_⟩
  · intro i; rw [h0]; simp
  · intro i; simpa using isIntegral_one
  · intro ρ; simp
  · funext y; simp [h0, wd_zero]
def spherical {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} (crv : Crv D cc δ)
    (pt0 : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) {a d : ℕ} (had : a ≤ d) (hd : Even d)
    (e0 : VC D a d → ℂ) (vac : oddE0 D cc δ t0 a d e0) (W : WeilO D cc δ a d e0)
    (n : D.what₂.Tau → ℕ) (wt : ∀ τ, 2 * (n τ : ℤ) = W.ep' * W.chV'.n τ - (d : ℤ))
    (hfix : ∀ k ∈ intG D a, W.Om k 1 e0 = e0)
    (heig : ∀ j ∈ intG D d, ∃ c : ℂ, ‖c‖ = 1 ∧ W.Om 1 j e0 = c • e0) : Pair D cc δ t0 1 where
  crv := crv
  pt0 := pt0
  a := a
  d := d
  a_le := had
  d_even := hd
  e0 := e0
  vac := vac
  W := W
  n := n
  wt := wt
  F := e0
  pres := pres_vac D cc δ e0
  fix := hfix
  J := intG D d
  J_le := le_rfl
  idx_ne := by simp
  idx_le := by simp
  eig := heig
instance vcUnique (D : D7) : Unique (VC D 0 0) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
instance gaSub (D : D7) : Subsingleton (GA D 0) :=
  ⟨fun x y => Subtype.ext (Units.ext (Subsingleton.elim _ _))⟩
theorem hf0 (D : D7) (T : Tor D) (z w : VC D 0 0) : Hf D T z w = 0 := by simp [Hf]
theorem iop0 (D : D7) (T : Tor D) (A B : AddSubgroup (VC D 0 0)) (G : VC D 0 0 → ℂ) : Iop D T A B G = G := by
  funext z
  have hi : (A.addSubgroupOf B).index = 1 := by
    rw [AddSubgroup.index_eq_one]; exact Subsingleton.elim _ _
  haveI : Subsingleton (B ⧸ A.addSubgroupOf B) := by
    refine ⟨fun x y => ?_⟩
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    congr 1
    exact Subsingleton.elim _ _
  haveI : Unique (B ⧸ A.addSubgroupOf B) := ⟨⟨((0 : B) : B ⧸ A.addSubgroupOf B)⟩, fun _ => Subsingleton.elim _ _⟩
  unfold Iop
  rw [hi, finsum_unique]
  simp only [al, U, hf0]
  simp
  congr 1
  exact Subsingleton.elim _ _
def triv (D : D7) : HeckeU D 0 where
  f := 1
  n := 0
  unitary := by simp
  cont := ⟨1, one_pos, by simp⟩
  aut := by simp
  norm := by simp
  par := by simp
  unr := by simp
def weil0 (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) : WeilO D cc δ 0 0 (fun _ => 1) where
  nz := fun h => by simpa using congrFun h 0
  chV := triv D
  chV' := triv D
  ep := 1
  ep' := 1
  ep_pm := ⟨Or.inl rfl, Or.inl rfl⟩
  Om := fun _ _ F => F
  maps := fun _ _ _ h => h
  add := fun _ _ _ _ _ _ => rfl
  smul := fun _ _ _ _ _ => rfl
  one := fun _ _ => rfl
  mul := fun _ _ _ _ _ _ => rfl
  lift := fun _ _ z _ _ => ⟨1, one_pos, fun z' _ => by rw [Subsingleton.elim z z']⟩
  inert := fun _ _ _ _ _ _ => rfl
  split := by
    intros
    rw [iop0]; simp [triv]
theorem taylor0 (D : D7) (α : Mono D 0 0) (c : ℂ) : taylor D (fun _ => c) α = c := by
  have : α = 0 := by ext k; exact k.2.1.elim0
  subst this
  have h : ∀ (k : ℕ) (v : Fin k → VC D 0 0), k = 0 → iteratedFDeriv ℂ k (fun _ : VC D 0 0 => c) 0 v = c := by
    intro k v hk; subst hk; simp
  unfold taylor
  rw [h _ _ (by simp)]
  simp
theorem normSq0 (D : D7) (T : Tor D) (A : AddSubgroup (VC D 0 0)) : normSq D T A (fun _ => 1) = 1 := by
  have hex : ∃ Fd : Set (VC D 0 0), MeasureTheory.IsAddFundamentalDomain A Fd MeasureTheory.volume := by
    refine ⟨Set.univ, MeasureTheory.IsAddFundamentalDomain.mk' (by simp) fun x => ⟨0, by simp, fun y _ => Subsingleton.elim _ _⟩⟩
  have hs := Classical.epsilon_spec hex
  unfold normSq
  simp only [hf0]
  set Fd := Classical.epsilon (fun Fd : Set (VC D 0 0) => MeasureTheory.IsAddFundamentalDomain A Fd MeasureTheory.volume)
  have hv : (MeasureTheory.volume : MeasureTheory.Measure (VC D 0 0)) Set.univ = 1 := by
    simp [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_univ]
  have hF : Fd = Set.univ := by
    have hc := hs.ae_covers
    by_contra hne
    have he : Fd = ∅ := by
      rcases Set.eq_empty_or_nonempty Fd with h | ⟨x, hx⟩
      · exact h
      · exact absurd (Set.eq_univ_of_forall fun y => by rw [Subsingleton.elim y x]; exact hx) hne
    rw [he] at hc
    simp only [Set.mem_empty_iff_false, exists_false, Filter.eventually_false_iff_eq_bot,
      MeasureTheory.ae_eq_bot] at hc
    rw [hc] at hv; simp at hv
  rw [hF]
  simp [MeasureTheory.average_eq, MeasureTheory.Measure.real, hv]
theorem vac0 (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ t0 : ℂ) : oddE0 D cc δ t0 0 0 (fun _ => 1) := by
  haveI : IsEmpty (Fin (fF D * 0 * 0)) := by simp only [mul_zero]; infer_instance
  have hon : OnB D (fun _ : Fin (fF D * 0 * 0) => (0 : Matrix (Fin 0) (Fin 0) D.host.E)) :=
    ⟨fun i => isEmptyElim i, Subsingleton.elim _ _⟩
  refine ⟨⟨differentiable_const _, fun x _ z => ?_⟩, fun α => ?_, ?_, ⟨fun _ => 0, 1, hon, ⟨one_mem _, fun σ => ?_⟩, ?_⟩, ?_⟩
  · simp [al, U, hf0]
  · rw [taylor0]; exact one_mem _
  · rw [La0, normSq0]; simp
  · have : (⟨1, one_mem _⟩ : Qbar) = 1 := rfl
    rw [this]; simp
  · rw [iop0]; funext z; simp [pullB]
  · intro p _ lam _
    refine ⟨fun _ => 0, 1, hon, ⟨linearIndependent_empty_type, fun i => isEmptyElim i,
      fun y _ => ⟨1, by simp, fun i => isEmptyElim i, Subsingleton.elim _ _⟩⟩, one_mem _, ?_, ?_, ?_⟩
    · have : (⟨1, one_mem _⟩ : Qbar) = 1 := rfl
      simp [lamC, this]
    · have hi : ((LaB D (tor0 D cc δ) (fun _ : Fin (fF D * 0 * 0) => (0 : Matrix (Fin 0) (Fin 0) D.host.E))).addSubgroupOf
          (La0 D (tor0 D cc δ) 0 0)).index = 1 := by
        rw [AddSubgroup.index_eq_one]; exact Subsingleton.elim _ _
      rw [hi]; simp
    · rw [iop0]; funext z; simp [pullB]
def pair0 (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ t0 : ℂ) (crv : Crv D cc δ)
    (pt0 : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) : Pair D cc δ t0 1 :=
  spherical crv pt0 le_rfl (by simp) (fun _ => 1) (vac0 D cc δ t0) (weil0 D cc δ) 0
    (by simp [weil0, triv]) (fun _ _ => rfl) (fun _ _ => ⟨1, by simp, by simp [weil0]⟩)
instance cls0 (D : D7) (J : Subgroup (GA D 0)) : Unique (Cls D 0 J) :=
  ⟨⟨Quotient.mk'' 1⟩, fun x => by
    induction x using Quotient.inductionOn'
    congr 1
    exact Subsingleton.elim _ _⟩
def raise {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} (P : Pair D cc δ t0 Q) (Q' : ℕ) (hQ' : 0 < Q')
    (J : Subgroup (GA D P.d)) (hJ : J ≤ P.J) (h1 : J.relIndex (intG D P.d) ≠ 0)
    (h2 : J.relIndex (intG D P.d) ≤ (Q * Q') ^ (P.d ^ 2 + 4)) : Pair D cc δ t0 (Q * Q') :=
  { P with
    pres := by
      obtain ⟨k, r, z, hz, hi, hn, hF⟩ := P.pres
      refine ⟨k, r, z, fun i => ?_, fun i => ?_, fun ρ => (hn ρ).trans ?_, hF⟩
      · rw [mul_comm, mul_smul]; exact AddSubgroup.nsmul_mem _ (hz i) _
      · have : (((Q * Q' : ℕ) : Qbar)) ^ (P.a * P.d) * r i =
            (Q' : Qbar) ^ (P.a * P.d) * ((Q : Qbar) ^ (P.a * P.d) * r i) := by push_cast; ring
        rw [this]
        exact ((isIntegral_natCast Q').pow _).mul (hi i)
      · have : (Q : ℝ) ≤ ((Q * Q' : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right Q hQ'
        gcongr
    J := J
    J_le := hJ.trans P.J_le
    idx_ne := h1
    idx_le := h2
    eig := fun j hj => P.eig j (hJ hj) }
theorem eq_zero_of_zeroAt (D : D7) {z : AE D} (h : ∀ q : ℕ, q.Prime → ZeroAt D q z) : z = 0 := by
  obtain ⟨n, hn, hw⟩ := VacMove.exists_nat_denom D z
  have hw0 : (n : AE D) * z = 0 := by
    refine (GlobalTheory.IntAdeleComplete.integral_separated_complete D).1 _ fun N hN => ?_
    let I : Ideal ℤ :=
      { carrier := {m | ∃ s ∈ OhE D, (m : AE D) * ((n : AE D) * z) = (N : AE D) * s}
        add_mem' := by
          rintro a b ⟨s, hs, e⟩ ⟨t, ht, e'⟩
          exact ⟨s + t, add_mem hs ht, by push_cast; rw [add_mul, e, e', mul_add]⟩
        zero_mem' := ⟨0, zero_mem _, by simp⟩
        smul_mem' := by
          rintro c a ⟨s, hs, e⟩
          exact ⟨c * s, mul_mem (intCast_mem _ c) hs, by
            rw [smul_eq_mul]; push_cast; rw [mul_assoc, e]; ring⟩ }
    have hI : I = ⊤ := by
      by_contra hne
      obtain ⟨Mx, hM, hle⟩ := Ideal.exists_le_maximal I hne
      have hNI : (N : ℤ) ∈ I := ⟨_, hw, by simp⟩
      obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal Mx).principal
      have hg0 : g ≠ 0 := by
        rintro rfl
        have := hle hNI
        rw [hg] at this
        simp at this
        omega
      have hp : Prime g := by
        have := hM.isPrime
        rw [hg] at this
        exact (Ideal.span_singleton_prime hg0).1 this
      have hq : g.natAbs.Prime := Int.prime_iff_natAbs_prime.1 hp
      obtain ⟨k, N', hN', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' g.natAbs hq.ne_one
      obtain ⟨m, -, hm, s, hs, e⟩ := h _ hq k
      have hmI : ((m * N' : ℕ) : ℤ) ∈ I := ⟨n * s, mul_mem (natCast_mem _ n) hs, by
        push_cast; linear_combination (N' : AE D) * (n : AE D) * e⟩
      have := hle hmI
      rw [hg] at this
      have hd : g.natAbs ∣ m * N' := by
        have := Ideal.mem_span_singleton.1 this
        exact Int.natAbs_dvd_natAbs.2 this
      rcases (Nat.Prime.dvd_mul hq).1 hd with h1 | h1
      · exact (Nat.Prime.coprime_iff_not_dvd hq).1 hm.symm h1
      · exact hN' h1
    have h1 : (1 : ℤ) ∈ I := hI ▸ Submodule.mem_top
    obtain ⟨s, hs, e⟩ := h1
    exact ⟨s, hs, by simpa using e⟩
  have hu : IsUnit (n : AE D) := by
    have : (n : AE D) = inc D n := by simp
    rw [this]
    exact (IsUnit.mk0 _ (by exact_mod_cast hn.ne')).map _
  exact (hu.mul_right_eq_zero).1 hw0
theorem hecke_eq_one {D : D7} {N : ℕ} (χ : HeckeU D N) (x : (AE D)ˣ) (hx : x = sgU D x)
    (hi : ∀ q : ℕ, q.Prime → InertQ D q → ZeroAt D q ((x : AE D) - 1)) : χ.f x = 1 := by
  obtain ⟨ε, -, h1, h2, h3⟩ := VacMove.exists_half_idem D
  have h1' : sgA D ε * sgA D ε = sgA D ε := by rw [← map_mul, h1]
  have hx' : sgA D x = x := (congrArg Units.val hx).symm
  have hz : (1 - (ε + sgA D ε)) * ((x : AE D) - 1) = 0 := by
    refine eq_zero_of_zeroAt D fun q hq => ?_
    by_cases h : InertQ D q
    · rw [mul_comm]; exact VacMove.zeroAt_mul D hq (hi q hq h) _
    · exact VacMove.zeroAt_mul D hq ((h3 q hq).2 h) _
  have hu : (x : AE D) * (x⁻¹ : (AE D)ˣ) = 1 := x.mul_inv
  have hy : ((1 - ε) + ε * x) * ((1 - ε) + ε * (x⁻¹ : (AE D)ˣ)) = 1 := by
    linear_combination (1 - x - (x⁻¹ : (AE D)ˣ) + x * (x⁻¹ : (AE D)ˣ)) * h1 + ε * hu
  let y : (AE D)ˣ := ⟨_, _, hy, by rw [mul_comm, hy]⟩
  have e : x = y * sgU D y := by
    ext
    change (x : AE D) = ((1 - ε) + ε * x) * sgA D ((1 - ε) + ε * x)
    rw [map_add, map_mul, map_sub, map_one, hx']
    linear_combination hz - (1 - x) ^ 2 * h2
  rw [e, χ.norm]
instance vcUniqueD (D : D7) (d : ℕ) : Unique (VC D 0 d) := ⟨⟨0⟩, fun _ => Subsingleton.elim _ _⟩
theorem hfD (D : D7) (T : Tor D) {d : ℕ} (z w : VC D 0 d) : Hf D T z w = 0 := by simp [Hf]
theorem iopD (D : D7) (T : Tor D) {d : ℕ} (A B : AddSubgroup (VC D 0 d)) (G : VC D 0 d → ℂ) : Iop D T A B G = G := by
  funext z
  have hi : (A.addSubgroupOf B).index = 1 := by
    rw [AddSubgroup.index_eq_one]; exact Subsingleton.elim _ _
  haveI : Subsingleton (B ⧸ A.addSubgroupOf B) := by
    refine ⟨fun x y => ?_⟩
    induction x using QuotientAddGroup.induction_on
    induction y using QuotientAddGroup.induction_on
    congr 1
    exact Subsingleton.elim _ _
  haveI : Unique (B ⧸ A.addSubgroupOf B) := ⟨⟨((0 : B) : B ⧸ A.addSubgroupOf B)⟩, fun _ => Subsingleton.elim _ _⟩
  unfold Iop
  rw [hi, finsum_unique]
  simp only [al, U, hfD]
  simp
  congr 1
  exact Subsingleton.elim _ _
def weilD (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) {d : ℕ} (χ : HeckeU D d) :
    WeilO D cc δ 0 d (fun _ => 1) where
  nz := fun h => by simpa using congrFun h 0
  chV := triv D
  chV' := χ
  ep := 1
  ep' := 1
  ep_pm := ⟨Or.inl rfl, Or.inl rfl⟩
  Om := fun _ _ F => F
  maps := fun _ _ _ h => h
  add := fun _ _ _ _ _ _ => rfl
  smul := fun _ _ _ _ _ => rfl
  one := fun _ _ => rfl
  mul := fun _ _ _ _ _ _ => rfl
  lift := fun _ _ z _ _ => ⟨1, one_pos, fun z' _ => by rw [Subsingleton.elim z z']⟩
  inert := fun _ _ _ _ _ _ => rfl
  split := by
    intro g g' x x' L₁ L₁' _ _ hi hx _ _ _
    have hd : Matrix.GeneralLinearGroup.det (g : GL (Fin 0) (AE D)) = 1 := by
      ext; simp [Matrix.det_isEmpty]
    rw [hd, one_mul] at hx
    rw [iopD, hecke_eq_one χ x hx fun q hq h => (hi q hq h).1]; simp [triv]
example (D : D7) (T : Tup D 2 2 (fun _ => 1)) :
    minorPol D T = ∏ τ, (MvPolynomial.X (τ, (T τ 0).1 0, 0) * MvPolynomial.X (τ, (T τ 0).1 1, 1) -
      MvPolynomial.X (τ, (T τ 0).1 0, 1) * MvPolynomial.X (τ, (T τ 0).1 1, 0)) := by
  simp [minorPol, Matrix.det_fin_two]
end GlobalTheory.NormSum.Model


