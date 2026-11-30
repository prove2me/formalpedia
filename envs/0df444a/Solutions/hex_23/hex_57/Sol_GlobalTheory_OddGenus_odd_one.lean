-- Prove2me | solution 1 for GlobalTheory.OddGenus.odd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:19:11.91814+00:00
-- url     : https://prove2.me/submissions/c4db5fb2-f502-4177-9353-3dbf63c4dc08

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_e3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitNormOfSelfDualHermitianLatticeStatement
import Definitions.hex_1b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelfDualHermitianLatticeExistsNormOneModStatement
import Definitions.hex_d4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianLatticeNormOneOfNormOneModPrimeStatement
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalHermitianOfDiagPosIsSquareStatement
import Definitions.hex_a4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOneStatement
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
import Theorems.hex_00.hex_0c.Thm_GlobalTheory_OddGenus_exists_local_ring
import Theorems.hex_19.hex_e4.Thm_GlobalTheory_OddGenus_host_quadratic
import Theorems.hex_16.hex_14.Thm_GlobalTheory_OddGenus_mem_iff_entries
import Theorems.hex_5c.hex_a8.Thm_GlobalTheory_OddGenus_local_dual
import Theorems.hex_ad.hex_47.Thm_GlobalTheory_OddGenus_local_frame
import Theorems.hex_b4.hex_ec.Thm_GlobalTheory_OddGenus_smul_eq
import Theorems.hex_1a.hex_27.Thm_GlobalTheory_OddGenus_exists_form
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_OddGenus_hYY_herm
import Theorems.hex_fb.hex_96.Thm_GlobalTheory_OddGenus_hYY_pos
import Theorems.hex_b8.hex_c7.Thm_GlobalTheory_OddGenus_hYY_single
import Theorems.hex_b4.hex_79.Thm_GlobalTheory_OddGenus_exists_orthonormal
import Theorems.hex_22.hex_c4.Thm_GlobalTheory_OddGenus_integral_mul_mem
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_OddGenus_mem_locLat_of_entries
import Theorems.hex_17.hex_8f.Thm_GlobalTheory_OddGenus_trace_integral
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.OddGenus
namespace GlobalTheory.OddGenus
theorem _root_.solution : ∀ D : D7, odd1 D := by
  intro D N N' hev p hp
  obtain ⟨e, he⟩ := exists_orthonormal D N N' hev
  obtain ⟨hf, σ, θ, hσ, hθ, hσθ, hK, hω, hc, ht, hpos⟩ := host_quadratic D
  obtain ⟨h, hh⟩ := exists_form D σ hσ N N'
  obtain ⟨O, hO, hQ⟩ := exists_local_ring D.host.K p hp
  have hLL : ∀ x ∈ locLat D N N' p, ∀ y ∈ locLat D N N' p, h x y ∈ O := by
    rintro x ⟨s, hs, hx⟩ y ⟨t, ht', hy⟩
    refine (hO _).2 ⟨s * t, Nat.Coprime.mul_left hs ht', ?_⟩
    have e1 : ((s * t : ℕ) : D.host.K) * h x y = ∑ i, ∑ j, Algebra.trace D.host.K D.host.E
        ((s : D.host.E) * x i j * D.host.conj ((t : D.host.E) * y i j)) := by
      rw [hh, hYY, ← smul_eq_mul, ← map_smul]
      simp only [← map_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq, map_mul, map_natCast]; push_cast; ring
    rw [e1]
    exact IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ => trace_integral D (hx i j) (hy i j)
  obtain ⟨b, hb, hbb⟩ := local_frame D.host.K _ σ h p D.host.d θ O (locLat D N N' p) hp D.host.hyp.2.1
    hθ hσθ hK
    (by
      intro x hx
      obtain ⟨s, hs, hx⟩ := (hO x).1 hx
      refine (hO _).2 ⟨s, hs, ?_⟩
      have := hx.map σ.toIntAlgHom
      simpa using this)
    ((hO _).2 ⟨1, by simp, by simpa using hω⟩) hQ
    (fun x y => by rw [hh, hh, hYY_herm D σ hc ht])
    (fun x hx => by
      by_contra h0
      obtain ⟨a, ha, h1⟩ := hYY_pos D hpos x h0
      rw [hh, h1] at hx
      exact ha.ne' (by exact_mod_cast hx))
    (by
      rintro a ha x ⟨t, ht', hx⟩
      obtain ⟨s, hs, ha⟩ := (hO a).1 ha
      refine ⟨s * t, Nat.Coprime.mul_left hs ht', fun i j => ?_⟩
      have h1 : IsIntegral ℤ (((s : D.host.K) * a : D.host.K) : D.host.E) :=
        ha.map (algebraMap D.host.K D.host.E).toIntAlgHom
      convert integral_mul_mem D h1 (hx i j) using 1
      rw [Matrix.smul_apply, smul_eq]; push_cast; ring)
    hLL
    (by
      intro x
      have h1 : ∀ i j, ∃ m : ℕ, ∃ s : ℕ, Nat.Coprime s p ∧
          IsIntegral ℤ ((s : D.host.E) * (p : D.host.E) ^ m * x i j) := by
        intro i j
        obtain ⟨n, y, hn, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ D.host.E).2
          (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x i j))).exists_nsmul_eq
          (integralClosure ℤ D.host.E)
        obtain ⟨m, s, hs, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
        refine ⟨m, s, ((Nat.Prime.coprime_iff_not_dvd hp).2 hs).symm, ?_⟩
        have h2 : IsIntegral ℤ ((p ^ m * s) • x i j) := hy ▸ y.2
        convert h2 using 1
        rw [nsmul_eq_mul]; push_cast; ring
      choose m hm using h1
      refine ⟨∑ t : Fin N' × Fin N, m t.1 t.2, mem_locLat_of_entries D N N' p _ fun i j => ?_⟩
      obtain ⟨s, hs, hx⟩ := hm i j
      obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum
        (f := fun t : Fin N' × Fin N => m t.1 t.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j)))
      refine ⟨s, hs, ?_⟩
      convert natCast_mul_mem D (p ^ c) (integral_mul_mem D hx (Formalism.L2.Pj.one_mem_inverse_halfDifferent D)) using 1
      rw [hc', Matrix.smul_apply, smul_eq]; push_cast; ring)
    _ ⊤ e
    (by
      intro x _ hx
      refine mem_locLat_of_entries D N N' p x fun i j => local_dual D p _ fun y hy => ?_
      rw [← hYY_single, ← hh]
      refine (hO _).1 (hx _ ⟨1, by simp, fun a c => ?_⟩ trivial)
      rw [Matrix.single_apply]
      split_ifs
      · simpa using hy
      · rw [mul_zero]; exact D.host.AA0.zero_mem)
    (fun _ => trivial) (fun i j => by rw [hh]; exact he i j)
  have hcoef : ∀ (c : Fin (fF D * N * N') → D.host.K) j, h (∑ i, c i • b i) (b j) = c j := by
    intro c j
    simp [hbb]
  have hli : LinearIndependent D.host.K b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 j
    rw [← hcoef c j, hc0]; simp
  have hsp : Submodule.span D.host.K (Set.range b) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by
      rw [Module.finrank_matrix, hf]; simp; ring)
  refine ⟨b, ⟨fun i j => by rw [← hh]; exact hbb i j, hsp⟩, hli, fun i => ?_, fun y hy => ?_⟩
  · obtain ⟨s, hs, hx⟩ := (hb i).2
    exact ⟨s, hs, (mem_iff_entries D N N' _).2 hx⟩
  · have hyL : y ∈ locLat D N N' p :=
      ⟨1, by simp, fun i j => by simpa using (mem_iff_entries D N N' y).1 hy i j⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun D.host.K).1
      (hsp ▸ Submodule.mem_top : y ∈ Submodule.span D.host.K (Set.range b))
    have h1 : ∀ j, c j ∈ O := fun j => hcoef c j ▸ hLL _ hyL _ (hb j).2
    choose s hs hsc using fun j => (hO _).1 (h1 j)
    have h2 : ∀ j, IsIntegral ℤ (((∏ i, s i : ℕ) : D.host.K) * c j) := by
      intro j
      obtain ⟨t, ht'⟩ := Finset.dvd_prod_of_mem s (Finset.mem_univ j)
      rw [ht']
      rw [Nat.cast_mul, mul_comm (s j : D.host.K), mul_assoc]
      exact (isIntegral_natCast (R := ℤ) t).mul (hsc j)
    refine ⟨∏ i, s i, Nat.Coprime.prod_left fun i _ => hs i, fun j => ⟨_, h2 j⟩, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Matrix.ext fun a c' => ?_
    simp only [Matrix.smul_apply, smul_eq, smul_eq_mul]
    change _ = ((((∏ i, s i : ℕ) : D.host.K) * c j : D.host.K) : D.host.E) * _
    push_cast; ring
end GlobalTheory.OddGenus
