-- Prove2me | solution 1 for GlobalTheory.T.vacuum_entire_and_normalizedJets_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:01:50.075142+00:00
-- url     : https://prove2.me/submissions/1a7b4e62-2080-462d-96ed-fa05741771e0

import Mathlib
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_90.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraicStatement
import Theorems.hex_09.hex_78.Thm_Formalism_L2_Ker_indSmooth_of
import Theorems.hex_8b.hex_78.Thm_GlobalTheory_AlgTranslate_coefIn_translate
import Theorems.hex_3b.hex_fd.Thm_GlobalTheory_AlgTranslate_taylor_sum
import Theorems.hex_4b.hex_f8.Thm_GlobalTheory_ColNorms_IndPres_pres_thInd
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_4e.hex_61.Thm_GlobalTheory_DerivReindex_derivAt0_reindex
import Theorems.hex_af.hex_6d.Thm_GlobalTheory_EvenThetaTorsion_algebraicTaylor_torsionTranslate_evenTheta_alt
import Theorems.hex_6f.hex_b1.Thm_GlobalTheory_FourthRootStd_mem_iff
import Theorems.hex_b6.hex_cc.Thm_GlobalTheory_FourthRootStd_span_range_emb4_eq_top
import Theorems.hex_7b.hex_ce.Thm_GlobalTheory_FourthRootStd_stdOK
import Theorems.hex_b7.hex_3d.Thm_GlobalTheory_FourthRootStd_up
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_8e.hex_0e.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Cl_iterated_mem
import Theorems.hex_6c.hex_9e.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Cl_prod
import Theorems.hex_52.hex_96.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Root4_deriv
import Theorems.hex_13.hex_0b.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_Root4_val_mem
import Theorems.hex_a2.hex_65.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_TA_iop
import Theorems.hex_a6.hex_1b.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_alg_of_span
import Theorems.hex_28.hex_6d.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_derivAt0_mul
import Theorems.hex_b2.hex_f6.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_differentiable_U
import Theorems.hex_9b.hex_6b.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_heisenbergOp_standardVacuum_prod
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_kappa_mem
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_la_le_sat
import Theorems.hex_ba.hex_f4.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_sd_std
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_Mem_Col2_ThetaVec_mem_stdLat
import Theorems.hex_b1.hex_4b.Thm_GlobalTheory_Mem_Col2_WeilVac_thMM_spec
import Theorems.hex_23.hex_7c.Thm_GlobalTheory_Mem_Col2_WeilVac_thZero_mem
import Theorems.hex_aa.hex_ba.Thm_GlobalTheory_OddTheta_sgStar_laws
import Theorems.hex_ad.hex_4a.Thm_GlobalTheory_SCV_analyticOnNhd_of_differentiable
import Theorems.hex_a5.hex_94.Thm_GlobalTheory_SeamSelfDual_seam_selfDual
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_ThetaAlgebraic_differentiable_U1
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ThetaAlgebraic_hom_mem
import Theorems.hex_01.hex_6f.Thm_GlobalTheory_ThetaAlgebraic_iteratedDeriv_mem
import Theorems.hex_7a.hex_ad.Thm_GlobalTheory_ThetaAlgebraic_sat_of_nsmul
import Theorems.hex_b5.hex_9a.Thm_GlobalTheory_ThetaAlgebraic_sqrt_nat_mem
import Theorems.hex_2d.hex_cf.Thm_GlobalTheory_ThetaConj_cmTheta_taylorCoeff_algebraic_and_conjugate
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
section Vacuum
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
theorem thetaVector_fourthPower_algebraicGerm (hC : Crv D cc δ) : Root4 B.thMM := by
  have hS := GlobalTheory.FourthRootStd.stdOK B hC.1 hC.2
  obtain ⟨⟨h1, h2⟩, -⟩ := WeilVac.thMM_spec B hS
  refine ⟨h1.1.contDiff, ?_⟩
  have hG : admG1 D := (GlobalTheory.InducedType.induced_type D).1
  have hlat := (GlobalTheory.CurveLattice.lattice_of_curve D hG cc δ hC).1
  have hσ : Differentiable ℂ (sgStar (lamOf D cc δ)) := (GlobalTheory.OddTheta.sgStar_laws _ hlat).1.1
  have hth := GlobalTheory.EvenThetaTorsion.algebraicTaylor_torsionTranslate_evenTheta_alt (lamOf D cc δ) hlat
    (fun x hx => ⟨differentiable_U1 _ _ hσ, (GlobalTheory.ThetaConj.cmTheta_taylorCoeff_algebraic_and_conjugate D cc δ hC).1 x hx⟩) (B.ω₀ / 2)
    (fun h => hS.half ((GlobalTheory.FourthRootStd.mem_iff B _).2 h)) B.t0.1
  obtain ⟨N, hN, hup⟩ := GlobalTheory.FourthRootStd.up B
  change Gen _ (H.tens4 B.thMM)
  rw [h2]
  have hfin : Finite _ := Nat.finite_of_card_ne_zero hS.idx₁
  have := Fintype.ofFinite (↥(H.imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (H.pow4 B.lamM)) ⧸
    (H.stdLat B.L (Fin 4 × D.what₂.Tau)).addSubgroupOf (H.imgLat (B.gC : (Fin 4 × D.what₂.Tau → ℂ) →ₗ[ℂ] (Fin 4 × D.what₂.Tau → ℂ)) (H.pow4 B.lamM)))
  refine Gen.mul _ _ (Gen.const _ (kappa_mem B)) ?_
  unfold H.kernel4 H.inter
  simp only [finsum_eq_sum_of_fintype, heisenbergOp_standardVacuum_prod]
  refine Gen.mul _ _ (Gen.const _ (inv_mem (sqrt_nat_mem _))) (Gen.sum _ _ fun q _ => Gen.mul _ _ (Gen.const _ ?_) (Gen.prod _ _ fun k _ => ?_))
  · rcases hS.betaSemi.1 _ (Quotient.out q).2 with h | h
    · exact h ▸ one_mem _
    · exact h ▸ neg_mem (one_mem _)
  · have hx := hth (((Quotient.out q).1 : Fin 4 × D.what₂.Tau → ℂ) k) ⟨N, hN, by
      have := (ThetaVec.mem_stdLat B.L).1 (hup _ (Quotient.out q).2) k
      rw [← GlobalTheory.FourthRootStd.mem_iff B]
      simpa using this⟩
    refine Gen.lin _ hx.1.1 (iteratedDeriv_mem hx.1.2)
      (LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp B.gC.toLinearMap)) fun w => ?_
    refine alg_of_span (GlobalTheory.FourthRootStd.emb4 D) (fun y i => hom_mem _ _) (GlobalTheory.FourthRootStd.span_range_emb4_eq_top D)
      ((LinearMap.proj k).comp B.gC.toLinearMap) (fun y => ?_) w
    change B.gC (fun w => embT D w.2 (y w.1)) k ∈ Qbar
    rw [B.gC_spec]
    exact hom_mem _ _
end Vacuum
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
section Vacuum
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
theorem thZero_coefIn (hC : Crv D cc δ) (N N' : ℕ) : CoefIn D (B.thZero N N') Qbar := by
  let S : Set (VC D N N' → ℂ) := {G | ∃ i j f, Root4 f ∧ G = fun z => f (col D i j z)}
  have hcl : Cl S (B.thZero N N') := by
    change Cl S fun z => ∏ i, ∏ j, B.thMM (col D i j z)
    refine Cl.prod _ (fun i z => ∏ j, B.thMM (col D i j z)) fun i _ => ?_
    refine Cl.prod _ (fun j z => B.thMM (col D i j z)) fun j _ => Cl.base _ ?_
    exact ⟨i, j, _, thetaVector_fourthPower_algebraicGerm B hC, rfl⟩
  intro α
  refine div_mem (Cl.iterated_mem (v := coordV D) ?_ ?_ ?_ _ hcl _) (prod_mem fun k _ => natCast_mem _ _)
  · rintro _ ⟨i, j, f, hf, rfl⟩
    exact hf.1.comp (col D i j).contDiff
  · rintro _ ⟨i, j, f, hf, rfl⟩
    simpa using hf.val_mem
  · rintro _ ⟨i, j, f, hf, rfl⟩ k
    refine ⟨i, j, _, hf.deriv ⟨col D i j (coordV D k), fun τ => ?_⟩, ?_⟩
    · change coordV D k τ i j ∈ Qbar
      unfold coordV
      split_ifs
      exacts [one_mem _, zero_mem _]
    · funext y
      have := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp y (col D i j).hasFDerivAt).fderiv
      rw [show (fun z => f (col D i j z)) = f ∘ col D i j from rfl, this]
      rfl
end Vacuum
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
section Vacuum
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.ThetaAlgebraic Formalism.L2.Th1 GlobalTheory.Mem.Col2 Classical
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
variable {N N' : ℕ}
theorem ta_thMoved (hC : Crv D cc δ) {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (hL : SD D L) (hL' : SD D L') : TA cc δ (B.thMoved N N' L L') := by
  have hm := WeilVac.thZero_mem B (GlobalTheory.FourthRootStd.stdOK B hC.1 hC.2) N N'
  have h0 : TA cc δ (B.thZero N N') := ⟨hm.1, fun x hx =>
    GlobalTheory.AlgTranslate.coefIn_translate D cc δ hC N N' _ _ (sd_std D N) (sd_std D N') _ hm (thZero_coefIn B hC N N') x hx⟩
  exact (h0.iop hC _ _ (la_le_sat hC hL (sd_std D N'))).iop hC _ _ (la_le_sat hC hL hL')
end Vacuum
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
section
noncomputable section
namespace GlobalTheory.Mem.Col2.JetAlgebraic
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
theorem esmooth_jetAlg : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → TaylorLogMetric.IsChi D χ → Even a → Even b → (ambOf s B χ cD).ESmooth a b ∧ ∀ (S : Finset (HeightOneSpectrum (𝓞 X.E))) (M : ℕ), JetAlg (ambOf s B χ cD) a b S M := by
  intro D X s cc δ B χ cD a b hX hs hcc hδ _ _ _
  have hC : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hsa := (GlobalTheory.SeamSelfDual.seam_selfDual D X s hs a).2
  have hsb := (GlobalTheory.SeamSelfDual.seam_selfDual D X s hs b).2
  have hsm : (ambOf s B χ cD).ESmooth a b := by
    intro N N' hN hN' k
    let T : VCx X.Tau a b →L[ℂ] TaylorLogMetric.VC D a b := ContinuousLinearMap.pi fun τ => ContinuousLinearMap.proj (s.iT.symm τ)
    have h1 : ContDiff ℂ k (B.thMoved a b (s.lat N) (s.lat N')) :=
      (GlobalTheory.SCV.analyticOnNhd_of_differentiable (ta_thMoved B hC (hsa N hN) (hsb N' hN')).1 Set.univ).contDiff
    exact contDiff_const.mul (h1.comp T.contDiff)
  refine ⟨hsm, fun S M N N' c x hR e => ?_⟩
  have hT := ta_thMoved B hC (hsa N hR.1) (hsb N' hR.2.1)
  have hI := indSmooth_of (ambOf s B χ cD) a b S M hsm N N' c x hR
  obtain ⟨k, r, y, hr, hy, -, hF⟩ :=
    GlobalTheory.ColNorms.IndPres.pres_thInd D X s cc δ B χ cD hX hs hC a b S N N' c x hR.1 hR.2.1 hR.2.2.1
  have hU := fun i => differentiable_U B.tor (y i) hT.1
  set F : TaylorLogMetric.VC D a b → ℂ := fun w => ∑ i, r i * TaylorLogMetric.U D B.tor (y i) (B.thMoved a b (s.lat N) (s.lat N')) w with hFdef
  have hdiff : Differentiable ℂ F := by fun_prop
  have hfun : (fun z => ((ambOf s B χ cD).chiF a b N N')⁻¹ * (ambOf s B χ cD).thInd S N N' c x z) =
      fun z : VCx X.Tau a b => F fun τ => z (s.iT.symm τ) := by
    funext z
    have h1 := congrFun hF fun τ => z (s.iT.symm τ)
    simp only [GlobalTheory.ColNorms.toHost, Equiv.symm_apply_apply] at h1
    exact h1
  rw [← derivAt0_mul _ _ hI, hfun, GlobalTheory.DerivReindex.derivAt0_reindex D X.Tau s.iT a b F hdiff e, hFdef,
    GlobalTheory.AlgTranslate.taylor_sum D _ _ _ hU, ← mem_algebraicClosure_iff]
  refine mul_mem (prod_mem fun _ _ => natCast_mem _ _) (sum_mem fun i _ => mul_mem (hr i) (hT.2 (y i) ?_ _))
  obtain ⟨m, hm, hmy⟩ := hy i
  exact GlobalTheory.ThetaAlgebraic.sat_of_nsmul hm (la_le_sat hC (hsa N hR.1) (hsb N' hR.2.1) hmy)
end GlobalTheory.Mem.Col2.JetAlgebraic
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → TaylorLogMetric.IsChi D χ → Even a → Even b → (ambOf s B χ cD).ESmooth a b ∧ ∀ (S : Finset (HeightOneSpectrum (𝓞 X.E))) (M : ℕ), JetAlg (ambOf s B χ cD) a b S M := by
  first | exact @GlobalTheory.Mem.Col2.JetAlgebraic.esmooth_jetAlg | exact GlobalTheory.Mem.Col2.JetAlgebraic.esmooth_jetAlg | (intros; apply GlobalTheory.Mem.Col2.JetAlgebraic.esmooth_jetAlg <;> assumption)
