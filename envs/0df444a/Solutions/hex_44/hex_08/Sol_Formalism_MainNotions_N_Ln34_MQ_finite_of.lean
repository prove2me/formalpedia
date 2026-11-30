-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MQ.finite_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:30:51.536064+00:00
-- url     : https://prove2.me/submissions/340b7507-28f5-4d76-8993-e1c2987645dc

import Definitions.hex_3d.hex_92.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpansionFormAll
import Definitions.hex_1e.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelQPfA
import Theorems.hex_7a.hex_94.Thm_Formalism_MainNotions_N_Ln34_MQ_smulLA_eq
import Theorems.hex_c4.hex_63.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_mul
import Theorems.hex_eb.hex_87.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_unit
import Theorems.hex_e2.hex_1b.Thm_P2M_Formalism_MainNotions_N_Ln34_MQ_smulE_unit__8a726fbb5e93
import Theorems.hex_31.hex_70.Thm_Formalism_MainNotions_N_Ln34_MQ_toLA_tmul
import Theorems.hex_16.hex_02.Thm_Formalism_MainNotions_N_Ln34_MQ_smulE_tmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_02.hex_af.Thm_Formalism_ResultantValuation_ParabolicCounting_smul_def
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MQ
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable {W T}
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34.MQ
theorem _root_.solution (Pt : ZMod n → LL → (K →ₐ[Qp] LL) → Prop) (π' Eπ : LetA O n) (h' : ℕ) (c : ZMod n)
    (hEu : IsUnit (algebraMap (LetA O n) W.EE Eπ))
    (h4 : (LinearMap.range (toLA W T π' c ⊤)).map (smulLA W T π' c (Eπ ^ h')) ≤ NL W T Pt π' Eπ h' c)
    (hLfin : Module.Finite O (LcQ W T π' c))
    (D : ℕ) (S : Fin D → ↥W.AΔ)
    (hdiv : ∀ a : ↥W.AΔ, ∃ (co : Fin D → O) (s : ↥W.AΔ),
      (letE c : LetA O n) * a = (letE c : LetA O n) * (∑ r, algebraMap O (LetA O n) (co r) * (S r : LetA O n)) +
        (letE c : LetA O n) * (π' * Eπ ^ (2 * h') * s)) :
    Module.Finite O (QL W T Pt π' Eπ h' c) := by
  classical
  haveI := hLfin
  obtain ⟨m, gL, hgL⟩ := Module.Finite.exists_fin (R := O) (M := LcQ W T π' c)
  set u : W.EEˣ := hEu.unit with hu
  set Ei : W.EE := ((u⁻¹ ^ h' : W.EEˣ) : W.EE) with hEi
  have hEpow : (algebraMap (LetA O n) W.EE (Eπ ^ h')) = ((u ^ h' : W.EEˣ) : W.EE) := by
    rw [map_pow, Units.val_pow_eq_pow_val, hu, hEu.unit_spec]
  have hEinv : ∀ z, smulLA W T π' c (Eπ ^ h') (smulE W T π' c Ei z) = z := by
    intro z
    rw [smulLA_eq, hEpow, hEi, inv_pow, smulE_unit]
  have hEinv' : ∀ z, smulE W T π' c Ei (smulLA W T π' c (Eπ ^ h') z) = z := by
    intro z
    rw [smulLA_eq, hEpow, hEi, inv_pow, smulE_unit']

  let gens : Fin D × Fin m → LA W T π' c := fun p =>
    toLA W T π' c ⊤ (S p.1 ⊗ₜ (⟨gL p.2, trivial⟩ : ↥(⊤ : Submodule O (LcQ W T π' c))))
  let Sp : Submodule O (LA W T π' c) := Submodule.span O (Set.range gens)
  let Rm : Submodule O (LA W T π' c) :=
    (LinearMap.range (toLA W T π' c ⊤)).map (smulLA W T π' c (π' * Eπ ^ (2 * h')))
  have key : ∀ τ, toLA W T π' c ⊤ τ ∈ Sp ⊔ Rm := by
    intro τ
    induction τ using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a l =>
      obtain ⟨co, s, hs⟩ := hdiv a
      rw [toLA_tmul, hs]
      rw [map_add, TensorProduct.add_tmul]
      refine add_mem ?_ ?_
      · refine Submodule.mem_sup_left ?_
        have hl : (l : LcQ W T π' c) ∈ Submodule.span O (Set.range gL) := by rw [hgL]; trivial
        obtain ⟨o, ho⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hl
        rw [← ho, Finset.mul_sum, map_sum, TensorProduct.tmul_sum]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [TensorProduct.tmul_smul, TensorProduct.sum_tmul]
        refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
        have e1 : algebraMap (LetA O n) W.EE ((letE c : LetA O n) * (algebraMap O (LetA O n) (co r) * (S r : LetA O n))) =
            co r • algebraMap (LetA O n) W.EE ((letE c : LetA O n) * (S r : LetA O n)) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O (LetA O n) W.EE, ← map_mul]
          congr 1
          ring
        rw [e1, ← TensorProduct.smul_tmul']
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(r, j), ?_⟩)
        simp only [gens, toLA_tmul]
      · refine Submodule.mem_sup_right ⟨toLA W T π' c ⊤ (s ⊗ₜ l), LinearMap.mem_range_self _ _, ?_⟩
        rw [toLA_tmul, smulLA_eq, smulE_tmul, ← map_mul]
        congr 2
        ring

  let mkQ := (Submodule.mkQ ((piNL W T Pt π' Eπ h' c 1).comap (LamLA W T π' Eπ h' c ⊤).subtype))
  have hmem : ∀ p, smulE W T π' c Ei (gens p) ∈ LamLA W T π' Eπ h' c ⊤ := by
    intro p
    show smulLA W T π' c (Eπ ^ h') (smulE W T π' c Ei (gens p)) ∈ LinearMap.range (toLA W T π' c ⊤)
    rw [hEinv]
    exact LinearMap.mem_range_self _ _
  refine ⟨⟨Finset.univ.image fun p => mkQ ⟨_, hmem p⟩, ?_⟩⟩
  rw [eq_top_iff]
  rintro q -
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
  have hx0 := hx
  obtain ⟨τ, hτ⟩ := hx
  have hk := key τ
  rw [hτ] at hk
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hk

  obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun O).1 hy
  have hyL1 : smulE W T π' c Ei y ∈ LamLA W T π' Eπ h' c ⊤ := by
    rw [← hcf, map_sum]
    exact Submodule.sum_mem _ fun p _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hmem p)
  have hyeq : (⟨_, hyL1⟩ : ↥(LamLA W T π' Eπ h' c ⊤)) = ∑ p, cf p • ⟨_, hmem p⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    rw [← hcf, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_smul _ _ _
  have hyL2 : mkQ ⟨_, hyL1⟩ ∈ Submodule.span O ((Finset.univ.image fun p => mkQ ⟨_, hmem p⟩ : Finset _) :
      Set (QL W T Pt π' Eπ h' c)) := by
    rw [hyeq, map_sum]
    exact Submodule.sum_mem _ fun p _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, Finset.mem_univ _, rfl⟩)))

  have hxe : x = smulE W T π' c Ei y + smulE W T π' c Ei z := by
    rw [← map_add, hyz, hEinv']
  have hsc : Ei * algebraMap (LetA O n) W.EE (π' * Eπ ^ (2 * h')) =
      algebraMap (LetA O n) W.EE (π' ^ 1) * algebraMap (LetA O n) W.EE (Eπ ^ h') := by
    have hvv : (((u ^ h')⁻¹ : W.EEˣ) : W.EE) * ((u ^ h' : W.EEˣ) : W.EE) = 1 := Units.inv_mul _
    rw [pow_one, map_mul, show 2 * h' = h' + h' by ring, pow_add, map_mul, hEpow, hEi, inv_pow]
    linear_combination (algebraMap (LetA O n) W.EE π' * ((u ^ h' : W.EEˣ) : W.EE)) * hvv
  have hzN : smulE W T π' c Ei z ∈ piNL W T Pt π' Eπ h' c 1 := by
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    refine ⟨smulLA W T π' c (Eπ ^ h') z₀, h4 ⟨z₀, hz₀, rfl⟩, ?_⟩
    simp only [smulLA_eq]
    rw [← smulE_mul, ← smulE_mul, hsc]
  have hzL : smulE W T π' c Ei z ∈ LamLA W T π' Eπ h' c ⊤ := by
    have h := sub_mem hx0 hyL1
    rwa [hxe, add_sub_cancel_left] at h
  have hsplit : (⟨x, hx0⟩ : ↥(LamLA W T π' Eπ h' c ⊤)) = ⟨_, hyL1⟩ + ⟨_, hzL⟩ :=
    Subtype.ext (by rw [Submodule.coe_add]; exact hxe)
  have hz0 : mkQ ⟨_, hzL⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).2 hzN
  show mkQ ⟨x, hx0⟩ ∈ _
  rw [hsplit, map_add, hz0, add_zero]
  exact hyL2
end Formalism.MainNotions.N.Ln34.MQ
