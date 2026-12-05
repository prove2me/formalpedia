-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.afc_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:04:37.979383+00:00
-- url     : https://prove2.me/submissions/86e91bb1-c40f-45f9-9ade-3b641a0321ce

import Definitions.hex_4e.hex_b7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_GramExtendZeroEmbedded
import Definitions.hex_85.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ProjectedBlockUpperSum
import Definitions.hex_75.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_CongUnip
import Definitions.hex_f5.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_JointT
import Theorems.hex_83.hex_ca.Thm_GlobalTheory_EisBL_DoubledUnipotentRadical_cA_cA
import Theorems.hex_32.hex_60.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_incM_one__4c442e9f21d9
import Theorems.hex_93.hex_0d.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__map__bf3f5f6f0260
import Theorems.hex_3c.hex_2d.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul_7990a369e275
import Theorems.hex_a4.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul__45120b7e2ed3
import Theorems.hex_27.hex_f5.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__one_ffaa2a3af339
import Theorems.hex_31.hex_63.Thm_P2M_PositivityTheory_SiegelWeilFormula_kfour_incM_mul__8fe447301b7c
import Theorems.hex_93.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_Afc_blk_form_one
import Theorems.hex_79.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Afc_blk_rel
import Theorems.hex_3d.hex_92.Thm_PositivityTheory_SiegelWeilFormula_Afc_cNA_pres
import Theorems.hex_13.hex_9d.Thm_PositivityTheory_SiegelWeilFormula_Afc_cong_nCond
import Theorems.hex_96.hex_41.Thm_PositivityTheory_SiegelWeilFormula_Afc_cong_unip
import Theorems.hex_73.hex_b2.Thm_PositivityTheory_SiegelWeilFormula_Afc_eps_eq
import Theorems.hex_7c.hex_09.Thm_PositivityTheory_SiegelWeilFormula_Afc_exists_gl_col
import Theorems.hex_77.hex_e9.Thm_PositivityTheory_SiegelWeilFormula_Afc_inFrame_ptOf
import Theorems.hex_87.hex_5a.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_fromBlocks
import Theorems.hex_1e.hex_eb.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_map_cA
import Theorems.hex_63.hex_55.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_mapc
import Theorems.hex_a3.hex_34.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_tr
import Theorems.hex_50.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_Afc_incM_transpose
import Theorems.hex_e3.hex_ed.Thm_PositivityTheory_SiegelWeilFormula_Afc_mem_ratV_iff
import Theorems.hex_55.hex_6c.Thm_PositivityTheory_SiegelWeilFormula_Afc_nCond_rat
import Theorems.hex_18.hex_a8.Thm_PositivityTheory_SiegelWeilFormula_Afc_orbRes
import Theorems.hex_27.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_Afc_psi_rat_trace
import Theorems.hex_d8.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_Afc_ptOf_mem
import Theorems.hex_8b.hex_68.Thm_PositivityTheory_SiegelWeilFormula_Afc_rat_blocks
import Theorems.hex_49.hex_6b.Thm_PositivityTheory_SiegelWeilFormula_Afc_rat_of
import Theorems.hex_c4.hex_30.Thm_PositivityTheory_SiegelWeilFormula_Afc_sub_nCond
import Theorems.hex_8a.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Afc_uEx
import Theorems.hex_d1.hex_cc.Thm_PositivityTheory_SiegelWeilFormula_kfour_inFrame_injective
import Theorems.hex_74.hex_df.Thm_PositivityTheory_SiegelWeilFormula_kfour_inclR_injective
import Theorems.hex_37.hex_06.Thm_PositivityTheory_SiegelWeilFormula_kfour_nA_top
import Theorems.hex_b5.hex_82.Thm_PositivityTheory_SiegelWeilFormula_kfour_nb_add
import Theorems.hex_35.hex_9d.Thm_PositivityTheory_SiegelWeilFormula_kfour_nb_rat
import Theorems.hex_9a.hex_c1.Thm_PositivityTheory_SiegelWeilFormula_kfour_sigma_sigma_of_good
import Theorems.hex_3d.hex_a9.Thm_SiegelEisensteinSeries_Grp_frame_adelic
import Theorems.hex_b0.hex_99.Thm_SiegelEisensteinSeries_Grp_map_cA_mul
import Theorems.hex_02.hex_b0.Thm_SiegelEisensteinSeries_Grp_matrix_eq_frame_conjugate
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
end SiegelEisensteinSeries.Grp
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
end SiegelEisensteinSeries.Grp
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
end SiegelEisensteinSeries.Grp
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace SiegelEisensteinSeries.Grp
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
end SiegelEisensteinSeries.Grp
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
namespace PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
theorem fc_levi (hσ : ∀ a, σ (σ a) = a) {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) {ψ : AddChar (AF F) ℂ}
    (hψ : ∀ x : F, ψ (algebraMap F (AF F) x) = 1) {nb : nA σ Y b → G2 σ Y} {lam : Measure (nA σ Y b)}
    {𝓖 : Set (nA σ Y b)} (hc : CoefData (σ := σ) (Y := Y) b nb lam 𝓖) (g : G2 σ Y) (hg : g ∈ rat2 σ Y)
    {A D : Matrix (Fin n) (Fin n) (AE F E)} (hAD : inFrame b g = Matrix.fromBlocks A 0 0 D) (T T₁ : nF σ Y b)
    (hT : (A.map (cA σ))ᵀ * T.1.1 * A = T₁.1.1) (φ : G2 σ Y → ℂ) (hφ : ∀ γ ∈ rat2 σ Y, ∀ x, φ (γ * x) = φ x)
    (x : G2 σ Y) : fc ψ b nb lam 𝓖 φ T (g * x) = fc ψ b nb lam 𝓖 φ T₁ x := by
  have hn := hc.1
  obtain ⟨r1, r2⟩ := blk_rel hb g hAD
  have s1 : (D.map (cA σ))ᵀ * A = 1 := by
    have := congrArg Matrix.transpose r1
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have s2 : A * (D.map (cA σ))ᵀ = 1 := mul_eq_one_comm.1 s1
  have s3 : (A.map (cA σ))ᵀ * D = 1 := by
    have := congrArg Matrix.transpose r2
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
  have s4 : D * (A.map (cA σ))ᵀ = 1 := mul_eq_one_comm.1 s3
  set Dc := (D.map (cA σ))ᵀ with hDc
  set Ac := (A.map (cA σ))ᵀ with hAc
  have hinv : inFrame b g⁻¹ = Matrix.fromBlocks Dc 0 0 Ac := by
    have e : inFrame b g⁻¹ * inFrame b g = 1 := by rw [← inFrame_mul, inv_mul_cancel, inFrame_one]
    have e'' : Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks Dc 0 0 Ac = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, s2, s4, Matrix.fromBlocks_one]
    calc inFrame b g⁻¹ = inFrame b g⁻¹ * (Matrix.fromBlocks A 0 0 D * Matrix.fromBlocks Dc 0 0 Ac) := by
          rw [e'', Matrix.mul_one]
      _ = (inFrame b g⁻¹ * inFrame b g) * Matrix.fromBlocks Dc 0 0 Ac := by rw [hAD, Matrix.mul_assoc]
      _ = _ := by rw [e, Matrix.one_mul]
  have hmem : ∀ β : nA σ Y b, Dc * β.1 * D ∈ nA σ Y b := fun β => AddSubgroup.subset_closure ⟨g⁻¹ * nb β * g, by
    rw [inFrame_mul, inFrame_mul, hinv, hn β, hAD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, s1, s3]⟩
  have hmem' : ∀ β : nA σ Y b, A * β.1 * Ac ∈ nA σ Y b := fun β => AddSubgroup.subset_closure ⟨g * nb β * g⁻¹, by
    rw [inFrame_mul, inFrame_mul, hinv, hn β, hAD, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, s2, s4]⟩
  let τ := cNA σ Y b Dc D A Ac hmem hmem' s2 s4 s1 s3
  have hτv : ∀ β : nA σ Y b, (τ β).1 = Dc * β.1 * D := fun β => rfl
  have hτv' : ∀ β : nA σ Y b, (τ.symm β).1 = A * β.1 * Ac := fun β => rfl
  have key : ∀ β, nb β * g = g * nb (τ β) := fun β => inFrame_injective b (by
    rw [inFrame_mul, inFrame_mul, hn, hn (τ β), hAD, hτv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, s2, Matrix.one_mul])
  obtain ⟨A0, D0, hA0, hD0⟩ := rat_blocks g hg hAD
  have hτF : ∀ γ : nA σ Y b, γ ∈ nF σ Y b → τ γ ∈ nF σ Y b := fun γ h => by
    obtain ⟨S, hS⟩ := (mem_nF_iff γ).1 h
    refine (mem_nF_iff _).2 ⟨(D0.map σ)ᵀ * S * D0, ?_⟩
    rw [hτv, hS, hDc, hD0, incM_map_cA, incM_transpose, kfour.incM_mul', kfour.incM_mul']
  have hτF' : ∀ γ : nA σ Y b, γ ∈ nF σ Y b → τ.symm γ ∈ nF σ Y b := fun γ h => by
    obtain ⟨S, hS⟩ := (mem_nF_iff γ).1 h
    refine (mem_nF_iff _).2 ⟨A0 * S * (A0.map σ)ᵀ, ?_⟩
    rw [hτv', hS, hAc, hA0, incM_map_cA, incM_transpose, kfour.incM_mul', kfour.incM_mul']
  obtain ⟨hpres, hfd⟩ := cNA_pres hσ hb hc.2.1 hc.2.2.1 hc.2.2.2 τ hτF hτF'
  obtain ⟨hlc, hsc, ht2, hbo⟩ := nA_top hσ hb
  have := hbo
  let H : nA σ Y b → ℂ := fun β =>
    φ (nb β * x) * ψ (-(Algebra.trace (AF F) (AE F E) (Matrix.trace (T₁.1.1 * β.1))))
  have hint : ∀ β : nA σ Y b, φ (nb β * (g * x)) * ψ (-(Algebra.trace (AF F) (AE F E) (Matrix.trace (T.1.1 * β.1)))) =
      H (τ β) := fun β => by
    show _ = φ (nb (τ β) * x) * ψ (-(Algebra.trace (AF F) (AE F E) (Matrix.trace (T₁.1.1 * (τ β).1))))
    rw [← mul_assoc, key, mul_assoc, hφ g hg, hτv, ← hT]
    congr 4
    calc Matrix.trace (T.1.1 * β.1) = Matrix.trace (Ac * (T.1.1 * (β.1 * D))) := by
          rw [Matrix.trace_mul_comm Ac, Matrix.mul_assoc, Matrix.mul_assoc, s4, Matrix.mul_one]
      _ = Matrix.trace (Ac * T.1.1 * A * (Dc * β.1 * D)) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc A Dc, s2, Matrix.one_mul]
  have hH : ∀ (γ : nF σ Y b) (β : nA σ Y b), H (γ +ᵥ β) = H β := fun γ β => by
    show φ (nb (γ.1 + β) * x) * ψ (-(Algebra.trace (AF F) (AE F E) (Matrix.trace (T₁.1.1 * (γ.1.1 + β.1))))) = H β
    rw [nb_add hn, mul_assoc, hφ _ (nb_rat hn γ.1 γ.2)]
    congr 1
    obtain ⟨S, hS⟩ := (mem_nF_iff γ.1).1 γ.2
    obtain ⟨T1', hT1'⟩ := (mem_nF_iff T₁.1).1 T₁.2
    rw [Matrix.mul_add, Matrix.trace_add, map_add, neg_add, AddChar.map_add_eq_mul, hT1', hS, ← kfour.incM_mul',
      psi_rat_trace hψ, one_mul]
  have := hc.2.1
  unfold fc
  simp only [hint]
  rw [← hpres.setIntegral_image_emb τ.toHomeomorph.toMeasurableEquiv.measurableEmbedding H 𝓖]
  exact hfd.setIntegral_eq hc.2.2.1 hH
end PositivityTheory.SiegelWeilFormula.Afc
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
namespace PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}
theorem levi_ex (hσ : ∀ a, σ (σ a) = a) {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) (a : GL (Fin n) E) :
    ∃ g : G2 σ Y, g ∈ rat2 σ Y ∧ inFrame b g = Matrix.fromBlocks (incM F a.1) 0 0 (incM F (((a⁻¹).1)ᵀ.map σ)) := by
  obtain ⟨⟨ε, hε⟩, -⟩ := hb
  set M0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks a.1 0 0 (((a⁻¹).1)ᵀ.map σ) with hM0
  set M1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E := Matrix.fromBlocks (a⁻¹).1 0 0 ((a.1)ᵀ.map σ) with hM1
  have hd : ((a⁻¹).1)ᵀ.map σ * (a.1)ᵀ.map σ = 1 := by
    rw [← mapσ_mul, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, mapσ_one]
  have hd' : (a.1)ᵀ.map σ * ((a⁻¹).1)ᵀ.map σ = 1 := by
    rw [← mapσ_mul, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, mapσ_one]
  have h01 : M0 * M1 = 1 := by
    rw [hM0, hM1, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.mul_inv, hd, Matrix.fromBlocks_one]
  have h10 : M1 * M0 = 1 := by
    rw [hM0, hM1, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.inv_mul, hd', Matrix.fromBlocks_one]
  have i01 : incM F M0 * incM F M1 = 1 := by rw [← kfour.incM_mul', h01, incM_one']
  have i10 : incM F M1 * incM F M0 = 1 := by rw [← kfour.incM_mul', h10, incM_one']
  have r1 : (incM F a.1)ᵀ * (incM F (((a⁻¹).1)ᵀ.map σ)).map (cA σ) = 1 := by
    rw [incM_map_cA, mapσ_mapσ hσ, incM_transpose, ← kfour.incM_mul', ← Matrix.transpose_mul, Units.inv_mul,
      Matrix.transpose_one, incM_one']
  have r2 : (incM F (((a⁻¹).1)ᵀ.map σ))ᵀ * (incM F a.1).map (cA σ) = 1 := by
    rw [incM_map_cA, incM_transpose, ← kfour.incM_mul', Matrix.transpose_map, Matrix.transpose_transpose, ← mapσ_mul,
      Units.inv_mul, mapσ_one, incM_one']
  have hM : incM F M0 = Matrix.fromBlocks (incM F a.1) 0 0 (incM F (((a⁻¹).1)ᵀ.map σ)) := by
    rw [hM0, incM_fromBlocks, show incM F (0 : Matrix (Fin n) (Fin n) E) = 0 from kfour.incM_zero]
  have hmem := ptOf_mem (F := F) (Y := Y) hε i01 i10 (by rw [hM]; exact blk_form_one r1 r2)
  set g : G2 σ Y := ⟨ptOf b _ _ i01 i10, hmem⟩
  have hg : inFrame b g = incM F M0 := inFrame_ptOf i01 i10 hmem
  have hg' : inFrame b g⁻¹ = incM F M1 := by
    have e : inFrame b g⁻¹ * inFrame b g = 1 := by rw [← inFrame_mul, inv_mul_cancel, inFrame_one]
    calc inFrame b g⁻¹ = inFrame b g⁻¹ * (incM F M0 * incM F M1) := by rw [i01, Matrix.mul_one]
      _ = (inFrame b g⁻¹ * inFrame b g) * incM F M1 := by rw [hg, Matrix.mul_assoc]
      _ = incM F M1 := by rw [e, Matrix.one_mul]
  exact ⟨g, rat_of g M0 M1 hg hg', hg.trans hM⟩
end PositivityTheory.SiegelWeilFormula.Afc
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
namespace PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem fc_U {d : SD σ} (L : LD d) {nb : nA σ d.Y d.b → d.G} {lam : Measure (nA σ d.Y d.b)} {𝓖 : Set (nA σ d.Y d.b)}
    (hc : CoefData (σ := σ) (Y := d.Y) d.b nb lam 𝓖) {uM : (Fin L.n → AE F E) → d.G}
    {ν : Measure (Fin L.n → AE F E)} {𝓤 : Set (Fin L.n → AE F E)} (hU : L.UData uM ν 𝓤) (T : nF σ d.Y d.b)
    (T' : nF σ L.Y L.b) (hs : L.IsSub T T') (φ : d.G → ℂ) (hφ : ∀ γ' ∈ rat2 σ d.Y, ∀ g, φ (γ' * g) = φ g)
    (u : Fin L.n → AE F E) (hu : u ∈ L.ratV) (x : d.G) :
    fc d.B.ψ d.b nb lam 𝓖 φ T (uM u * x) = fc d.B.ψ d.b nb lam 𝓖 φ T x := by
  have hσ := sigma_sigma_of_good d.ok.good
  have hb : IsFrame2 σ d.Y d.b := d.ok.frame
  have hψ : ∀ z : F, d.B.ψ (algebraMap F (AF F) z) = 1 := d.ok.good.std.2.1
  have hcc : ∀ z, cA σ (cA σ z) = z := GlobalTheory.EisBL.DoubledUnipotentRadical.cA_cA σ hσ
  obtain ⟨v, rfl⟩ := (mem_ratV_iff L u).1 hu
  obtain ⟨a', ha'⟩ := hU.1 (GlobalTheory.ThK.incV F v)
  set N0 : Matrix (Fin d.n) (Fin d.n) E := ∑ j, Matrix.single L.i₀ (L.em j) (v j) with hN0
  have hne : ∀ j, L.em j ≠ L.i₀ := fun j => (L.rng (L.em j)).2 ⟨j, rfl⟩
  have hN2 : N0 * N0 = 0 := by
    rw [hN0, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j' _ => ?_
    ext r s
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : L.i₀ = k
    · subst hk; simp [hne j]
    · simp [hk]
  let a : GL (Fin d.n) E := ⟨1 + N0, 1 - N0, by
      rw [mul_sub, mul_one, add_mul, one_mul, hN2, add_zero, add_sub_cancel_right], by
      rw [mul_add, mul_one, sub_mul, one_mul, hN2, sub_zero, sub_add_cancel]⟩
  obtain ⟨g, hg, hgf⟩ := levi_ex hσ hb a
  have hA : (1 + ∑ j, Matrix.single L.i₀ (L.em j) (GlobalTheory.ThK.incV F v j)) = incM F (1 + N0) := by
    ext r s
    simp [hN0, incM, Matrix.sum_apply, Matrix.single_apply, GlobalTheory.ThK.incV, Matrix.one_apply, apply_ite]
  rw [hA] at ha'
  have hgu : uM (GlobalTheory.ThK.incV F v) = g := by
    apply inFrame_injective d.b
    rw [ha', hgf]
    have r1 := (blk_rel hb _ ha').1
    have r2 := (blk_rel hb _ hgf).1
    have r1' := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 r1
    have e1 : a'.map (cA σ) = (incM F (((a⁻¹).1)ᵀ.map σ)).map (cA σ) := by
      calc a'.map (cA σ) = a'.map (cA σ) * ((incM F (a.1))ᵀ * (incM F (((a⁻¹).1)ᵀ.map σ)).map (cA σ)) := by
            rw [r2, Matrix.mul_one]
        _ = (a'.map (cA σ) * (incM F (a.1))ᵀ) * (incM F (((a⁻¹).1)ᵀ.map σ)).map (cA σ) := by rw [Matrix.mul_assoc]
        _ = _ := by rw [r1', Matrix.one_mul]
    have e2 : a' = incM F (((a⁻¹).1)ᵀ.map σ) := by
      have := congrArg (fun M => M.map (cA σ)) e1
      simpa [Matrix.map_map, Function.comp_def, hcc] using this
    rw [e2]
  have hgm : uM (GlobalTheory.ThK.incV F v) ∈ rat2 σ d.Y := hgu ▸ hg
  refine fc_levi hσ hb hψ hc _ hgm ha' T T ?_ φ hφ x
  rw [← hA]
  exact cong_unip L T.1.1 hs.1 _
end PositivityTheory.SiegelWeilFormula.Afc
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
omit [NumberField E]
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
omit [NumberField E]
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl SiegelEisensteinSeries.Grp
namespace PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
end PositivityTheory.SiegelWeilFormula.kfour
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
namespace PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem fc_deg {d : SD σ} (L : LD d) {nb : nA σ d.Y d.b → d.G} {lam : Measure (nA σ d.Y d.b)} {𝓖 : Set (nA σ d.Y d.b)}
    (hc : CoefData (σ := σ) (Y := d.Y) d.b nb lam 𝓖) (T : nF σ d.Y d.b) (hT : ¬ IsND T) :
    ∃ γ ∈ rat2 σ d.Y, ∃ T₀ T', L.IsSub T₀ T' ∧ ∀ φ : d.G → ℂ, Continuous φ →
      (∀ γ' ∈ rat2 σ d.Y, ∀ g, φ (γ' * g) = φ g) → ∀ x,
        fc d.B.ψ d.b nb lam 𝓖 φ T x = fc d.B.ψ d.b nb lam 𝓖 φ T₀ (γ * x) := by
  have hσ := sigma_sigma_of_good d.ok.good
  have hb : IsFrame2 σ d.Y d.b := d.ok.frame
  have hψ : ∀ z : F, d.B.ψ (algebraMap F (AF F) z) = 1 := d.ok.good.std.2.1
  obtain ⟨ε, hε⟩ := hb.1
  obtain ⟨ε', hε'⟩ := L.ok.frame.1
  have hee := eps_eq L hε hε'
  obtain ⟨T0, hT0⟩ := (mem_nF_iff T.1).1 T.2
  have hC : incM F T0 ∈ nCond σ d.n ε := hT0 ▸ (mem_nA_iff hσ hε T.1.1).1 T.1.2
  have hdet : T0.det = 0 := by
    have h1 : T.1.1.det = 0 := not_not.1 hT
    rw [hT0, incM, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
    exact kfour.inclR_injective (F := F) (h1.trans (map_zero _).symm)
  obtain ⟨v, hv0, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨a', ha'⟩ := exists_gl_col v hv0 L.i₀
  obtain ⟨γ, hγ, hγf⟩ := levi_ex hσ hb a'⁻¹
  set M0 : Matrix (Fin d.n) (Fin d.n) E := (a'.1.map σ)ᵀ * T0 * a'.1 with hM0
  have hMc : incM F M0 = ((incM F a'.1).map (cA σ))ᵀ * incM F T0 * incM F a'.1 := by
    rw [incM_mapc, incM_tr, hM0, incM_mul', incM_mul']
  have hM0C : incM F M0 ∈ nCond σ d.n ε := hMc ▸ cong_nCond hσ _ _ hC
  have hM0A : incM F M0 ∈ nA σ d.Y d.b := (mem_nA_iff hσ hε _).2 hM0C
  let T₀ : nF σ d.Y d.b := ⟨⟨incM F M0, hM0A⟩, (mem_nF_iff _).2 ⟨M0, rfl⟩⟩
  have hsubC : (incM F M0).submatrix L.em L.em ∈ nCond σ L.n ε' := hee ▸ sub_nCond L.em _ hM0C
  let T' : nF σ L.Y L.b := ⟨⟨(incM F M0).submatrix L.em L.em, (mem_nA_iff hσ hε' _).2 hsubC⟩,
    (mem_nF_iff _).2 ⟨M0.submatrix L.em L.em, rfl⟩⟩
  have hcol : ∀ k, M0 k L.i₀ = 0 := fun k => by
    have e1 : M0 k L.i₀ = (((a'.1.map σ)ᵀ * T0) *ᵥ v) k := by
      simp only [hM0, Matrix.mul_apply, Matrix.mulVec, dotProduct, ha']
    rw [e1, ← Matrix.mulVec_mulVec, hTv, Matrix.mulVec_zero, Pi.zero_apply]
  have hrow : ∀ k, M0 L.i₀ k = 0 := fun k => by
    have e0 : ∀ l, ∑ p, σ (v p) * T0 p l = 0 := fun l => by
      have h1 := congrArg σ (congrFun hTv l)
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Pi.zero_apply, map_zero] at h1
      calc ∑ p, σ (v p) * T0 p l = ∑ p, σ (v p) * -(((ε : ℤ) : E) * σ (T0 l p)) :=
            Finset.sum_congr rfl fun p _ => by rw [nCond_rat T0 hC l p]
        _ = -(((ε : ℤ) : E) * ∑ p, σ (T0 l p) * σ (v p)) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun p _ => by ring
        _ = 0 := by rw [h1, mul_zero, neg_zero]
    simp only [hM0, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, ha']
    simp only [e0, zero_mul, Finset.sum_const_zero]
  refine ⟨γ, hγ, T₀, T', ⟨fun i => ⟨?_, ?_⟩, rfl⟩, fun φ _ hφ x => ?_⟩
  · show inclR (F := F) (AF F) (M0 L.i₀ i) = 0
    rw [hrow, map_zero]
  · show inclR (F := F) (AF F) (M0 i L.i₀) = 0
    rw [hcol, map_zero]
  refine (fc_levi hσ hb hψ hc γ hγ hγf T₀ T ?_ φ hφ x).symm
  show ((incM F (a'⁻¹).1).map (cA σ))ᵀ * incM F M0 * incM F (a'⁻¹).1 = T.1.1
  rw [hT0, incM_mapc, incM_tr, ← incM_mul', ← incM_mul', hM0]
  congr 1
  have ha : a'.1 * (a'⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc ((a'⁻¹).1.map σ)ᵀ * ((a'.1.map σ)ᵀ * T0 * a'.1) * (a'⁻¹).1
      = ((a'.1 * (a'⁻¹).1).map σ)ᵀ * T0 * (a'.1 * (a'⁻¹).1) := by
        rw [mapσ_mul', Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = T0 := by rw [ha, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
end PositivityTheory.SiegelWeilFormula.Afc
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
namespace PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
theorem fcConj_of : AuxiliaryPrimeFunction → FcConj := fun _ _F _E _ _ _ _ _ _σ d L _nb _lam _𝓖 hc =>
  ⟨fun T hT => fc_deg L hc T hT, fun _uM _ν _𝓤 hU T T' hs φ _ hφ u hu x => fc_U L hc hU T T' hs φ hφ u hu x⟩
end PositivityTheory.SiegelWeilFormula.Afc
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
theorem solution : OrbRes ∧ UEx ∧ (AuxiliaryPrimeFunction → FcConj) := by
  exact ⟨orbRes, uEx, fcConj_of⟩
