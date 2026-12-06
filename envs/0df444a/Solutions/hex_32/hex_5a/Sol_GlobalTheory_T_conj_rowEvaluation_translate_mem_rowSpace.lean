-- Prove2me | solution 1 for GlobalTheory.T.conj_rowEvaluation_translate_mem_rowSpace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:12:15.032644+00:00
-- url     : https://prove2.me/submissions/10f761de-7db3-49e8-b080-131ce03d7b54

import Mathlib
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRowEvaluationTranslateMemRowSpace
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_2a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRowEvaluationTranslateMemRowSpaceStatement
import Theorems.hex_c6.hex_75.Thm_Formalism_IndefR_AutomorphicEvaluation_measurable_of_borel
import Theorems.hex_ed.hex_ae.Thm_Formalism_IndefR_AutomorphicEvaluation_re_ipM_eq
import Theorems.hex_d3.hex_b3.Thm_Formalism_IndefR_AutomorphicEvaluation_squareIntegrableTransfer_of_rational_points
import Theorems.hex_eb.hex_88.Thm_Formalism_IndefR_Mult_goodPart_le
import Theorems.hex_62.hex_fa.Thm_Formalism_IndefR_PeterssonHilbertSpace_borel_GA
import Theorems.hex_ed.hex_56.Thm_Formalism_IndefR_PeterssonHilbertSpace_mult_cont_left
import Theorems.hex_aa.hex_77.Thm_Formalism_IndefR_SchurOrthogonalityAlt_isUnit_of_mem_UJ
import Theorems.hex_5e.hex_d6.Thm_Formalism_IndefR_SchurOrthogonalityAlt_sm_stable
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_e8.hex_1b.Thm_Formalism_L2_SG_Closed_RowsBij_holds
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_21.hex_15.Thm_Formalism_L2_SG_Pf_idempotent_fixes_invariant_L2
import Theorems.hex_e3.hex_3f.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_isClopen
import Theorems.hex_f1.hex_e2.Thm_GlobalTheory_EvalNormTransfer_borel_inst
import Theorems.hex_2e.hex_7d.Thm_GlobalTheory_EvalNormTransfer_exists_map_eq_smul
import Theorems.hex_c2.hex_8b.Thm_GlobalTheory_EvalNormTransfer_iotaX_rat
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_IotaReal_iotaX_real_finite
import Theorems.hex_d1.hex_39.Thm_GlobalTheory_RowEvalHH_LevelFix_iotaX_symm_rat
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_RowEvalHH_LevelFix_mult_lev
import Theorems.hex_3a.hex_f6.Thm_GlobalTheory_RowEvalHH_Wsub_dense
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_RowEvalHH_mult_props
import Theorems.hex_44.hex_14.Thm_GlobalTheory_RowEvalHH_star_dite_mul_right
import Theorems.hex_88.hex_1a.Thm_GlobalTheory_RowEvalHH_tensT_dense
import Theorems.hex_11.hex_11.Thm_GlobalTheory_RowEvalHH_tensT_inner
import Theorems.hex_0d.hex_13.Thm_GlobalTheory_RowEvalHH_tensT_w
import Theorems.hex_f6.hex_fc.Thm_GlobalTheory_RowEvalHHNorm_norm_sq_toLp_eq
import Theorems.hex_06.hex_69.Thm_GlobalTheory_RowEvalHHNorm_phi_add
import Theorems.hex_f9.hex_70.Thm_GlobalTheory_RowEvalHHNorm_phi_memLp_integral
import Theorems.hex_62.hex_65.Thm_GlobalTheory_RowEvalHHNorm_phi_smul
import Theorems.hex_7a.hex_45.Thm_GlobalTheory_T_discreteSeries_testData_large_gaps_integrable
import Theorems.hex_51.hex_f7.Thm_GlobalTheory_T_goodRows_level_sub_principalLevel_hilbertModel
import Theorems.hex_fe.hex_d4.Thm_GlobalTheory_T_inner_multilinearMap_eq_mul_prod_inner
import Theorems.hex_18.hex_2b.Thm_P2M_GlobalTheory_T_dense_span_tensor_of_dense_subspaces__fa1ab8303039
import Theorems.hex_fd.hex_af.Thm_P2M_GlobalTheory_T_exists_clm_of_gram_eq_smul__61358ba6bfef
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
end Formalism.IndefR.SchurOrthogonalityAlt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
end Formalism.IndefR.SchurOrthogonalityAlt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology
open scoped InnerProductSpace ContDiff TensorProduct
namespace Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
end Formalism.IndefR.SchurOrthogonalityAlt
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowEvalHH
private lemma isUnit_of_mem_UH' {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
    {g : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) : IsUnit g := by
  have h1 := Formalism.IndefR.SchurOrthogonalityAlt.isUnit_of_mem_UJ _ (Formalism.IndefR.SchurOrthogonalityAlt.conj_mem M τ hg)
  have h2 : g = (M.fr τ)⁻¹ * (M.fr τ * g * (M.fr τ)⁻¹) * M.fr τ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Formalism.IndefR.SchurOrthogonalityAlt.fr_inv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc, Formalism.IndefR.SchurOrthogonalityAlt.fr_inv_mul, Matrix.one_mul]
  rw [h2]
  exact ((Matrix.isUnit_nonsing_inv_iff.mpr (M.fr_unit τ)).mul h1).mul (M.fr_unit τ)
end GlobalTheory.RowEvalHH
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowEvalHH
private lemma rep_mem_sm_of_mem_UH {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (τ : D.what₂.Tau)
    {g : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)) {w : M.H τ}
    (hw : w ∈ M.sm τ) : M.rep τ g w ∈ M.sm τ := by
  have hu := isUnit_of_mem_UH' M τ hg
  have hmem : hu.unit ∈ Formalism.IndefR.SchurOrthogonalityAlt.Gt V τ := by
    show ((hu.unit : GL (Fin V.rank) ℂ) : Matrix (Fin V.rank) (Fin V.rank) ℂ) ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)
    rw [IsUnit.unit_spec]
    exact hg
  have h := Formalism.IndefR.SchurOrthogonalityAlt.sm_stable M τ ⟨hu.unit, hmem⟩ hw
  simpa [Formalism.IndefR.SchurOrthogonalityAlt.gm, IsUnit.unit_spec] using h
end GlobalTheory.RowEvalHH
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowEvalHH
theorem evF_equiv : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → HostHyp D → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)), t ∈ GfC (Yc D 0) → (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D (D.sp.Y 0) τ), ∀ w, c τ ((MP R).rep τ g w) = X.B.σ (X.pl.symm τ) (uMat ((iotaX X h (atTau R.θ (D.sp.Y 0) τ g)).1 (X.pl.symm τ))) (c τ w)) → ∀ S ∈ EP R F, ∀ (g : X.B.I.Ginf) (y : ∀ τ, ↥(GlobalTheory.RowEvalHH.Wsub R X c τ)), ∃ y' : ∀ τ, ↥(GlobalTheory.RowEvalHH.Wsub R X c τ), GlobalTheory.RowEvalHH.tensT X (fun τ => (y' τ : X.B.H (X.pl.symm τ))) = X.B.σs g (GlobalTheory.RowEvalHH.tensT X (fun τ => (y τ : X.B.H (X.pl.symm τ)))) ∧ GlobalTheory.RowEvalHH.evF R X h t c S y' = X.B.R (g, 1) (GlobalTheory.RowEvalHH.evF R X h t c S y) := by
  classical
  intro D G _ _ Pl0 T A Ks _ _ _ R F X h hLev hGrp hMod _hHost hι t c ht hc S hS g y
  obtain ⟨hfin, hat, hsurj⟩ := GlobalTheory.IotaReal.iotaX_real_finite R F X h hLev hGrp hMod hι
  choose g' hg' hg'eq using fun τ => hsurj τ (g (X.pl.symm τ))
  have hS0 := hS
  unfold EP RealDat.EEat goodPart at hS0
  have hS' := mult_props R.θ (MP R) _ _ S hS0.1
  obtain ⟨w', hw'⟩ : ∃ w' : (MP R).Vec, ∀ τ, ((w' τ : (MP R).sm τ) : (MP R).H τ) =
      (MP R).rep τ (g' τ) ((vecOf R X c y τ : (MP R).sm τ) : (MP R).H τ) :=
    ⟨fun τ => ⟨_, rep_mem_sm_of_mem_UH (MP R) τ (hg' τ) (vecOf R X c y τ).2⟩, fun τ => rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ∀ τ, ↥(Wsub R X c τ), ∀ τ,
      ((y' τ : ↥(Wsub R X c τ)) : X.B.H (X.pl.symm τ)) = c τ (w' τ : (MP R).H τ) :=
    ⟨fun τ => ⟨c τ (w' τ : (MP R).H τ), by unfold Wsub; exact Submodule.mem_map_of_mem (w' τ).2⟩,
      fun τ => rfl⟩
  have hyσ : ∀ τ, ((y' τ : ↥(Wsub R X c τ)) : X.B.H (X.pl.symm τ)) =
      X.B.σ (X.pl.symm τ) (uMat (g (X.pl.symm τ))) (y τ : X.B.H (X.pl.symm τ)) := by
    intro τ
    rw [hy', hw', hc τ (g' τ) (hg' τ), hg'eq τ]
    congr 1
    exact (c τ).apply_symm_apply _
  obtain ⟨a, ha⟩ : ∃ a : Finset D.what₂.Tau → GA D (D.sp.Y 0), ∀ s,
      iotaX X h (a s) = ((fun v => if X.pl v ∈ s then g v else 1 : X.B.I.Ginf), (1 : X.B.I.Gf)) :=
    ⟨fun s => (iotaX X h).symm _, fun s => (iotaX X h).apply_symm_apply _⟩
  have hstep : ∀ τ (s : Finset D.what₂.Tau), τ ∉ s →
      atTau R.θ (D.sp.Y 0) τ (g' τ) * a s = a (insert τ s) := by
    intro τ s hτ
    apply (iotaX X h).injective
    obtain ⟨h2, h1, -⟩ := hat τ (g' τ) (hg' τ)
    rw [map_mul, ha, ha]
    refine Prod.ext ?_ ?_
    · funext v
      simp only [Prod.fst_mul, Pi.mul_apply]
      by_cases hv : v = X.pl.symm τ
      · subst hv
        rw [hg'eq τ]
        simp [hτ]
      · rw [h1 v hv, one_mul]
        have hne : X.pl v ≠ τ := fun e => hv (by rw [← e, Equiv.symm_apply_apply])
        simp [hne]
    · simp only [Prod.snd_mul, h2, one_mul]
  have hclaim : ∀ s : Finset D.what₂.Tau, ∀ z,
      S (fun τ => if τ ∈ s then w' τ else vecOf R X c y τ) z = S (vecOf R X c y) (z * a s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro z
      have h1 : a ∅ = 1 := by
        apply (iotaX X h).injective
        rw [ha, map_one]
        refine Prod.ext ?_ rfl
        funext v
        simp
      simp [h1]
    | @insert τ s hτ ih =>
      intro z
      have hw : ((w' τ : (MP R).sm τ) : (MP R).H τ) = (MP R).rep τ (g' τ)
          (((fun τ' => if τ' ∈ s then w' τ' else vecOf R X c y τ') τ : (MP R).sm τ) : (MP R).H τ) := by
        simp only [if_neg hτ]
        exact hw' τ
      have e := hS'.2 τ (g' τ) (hg' τ) (fun τ' => if τ' ∈ s then w' τ' else vecOf R X c y τ') (w' τ) hw z
      refine Eq.trans (congrArg (fun v => S v z) ?_) (e.trans ?_)
      · funext τ'
        by_cases hτ' : τ' = τ
        · subst hτ'
          simp
        · simp [hτ', Function.update_of_ne hτ']
      · rw [ih, mul_assoc, hstep τ s hτ]
  have hclaim' : ∀ z, S w' z = S (vecOf R X c y) (z * a Finset.univ) := by
    intro z
    have e := hclaim Finset.univ z
    simpa using e
  refine ⟨y', ?_, ?_⟩
  · unfold tensT
    rw [X.B.tens_spec.2.1 g]
    congr 1
    funext v
    obtain ⟨τ, rfl⟩ := X.pl.symm.surjective v
    simp only [Equiv.piCongrLeft_apply_apply]
    exact hyσ τ
  · have hvec : vecOf R X c y' = w' := by
      funext τ
      apply Subtype.ext
      show (c τ).symm ((y' τ : X.B.H (X.pl.symm τ))) = _
      rw [hy']
      exact (c τ).symm_apply_apply _
    let t0 : GA D (D.sp.Y 0) := t
    have htfin : (iotaX X h t0).1 = 1 := (hfin t0).mp ht
    have ha1 : a Finset.univ = (iotaX X h).symm (g, 1) := by
      apply (iotaX X h).injective
      rw [ha, ContinuousMulEquiv.apply_symm_apply]
      refine Prod.ext ?_ rfl
      funext v
      simp
    have hcomm : t0 * a Finset.univ = a Finset.univ * t0 := by
      apply (iotaX X h).injective
      rw [map_mul, map_mul, ha]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_mul, htfin, one_mul, mul_one]
      · simp only [Prod.snd_mul, one_mul, mul_one]
    unfold evF
    rw [hvec]
    refine star_dite_mul_right X.B _ _ (g, 1) ?_ ?_
    · intro γ hγ x
      show S (vecOf R X c y) ((iotaX X h).symm (γ * x) * t0) =
        S (vecOf R X c y) ((iotaX X h).symm x * t0)
      have hγ' : (iotaX X h).symm γ ∈ GQ (D.sp.Y 0) := by
        refine (GlobalTheory.EvalNormTransfer.iotaX_rat X h _).mpr ?_
        convert hγ using 1
        exact (iotaX X h).apply_symm_apply γ
      rw [map_mul, mul_assoc, hS'.1 _ _ hγ']
    · intro x
      show S w' ((iotaX X h).symm x * t0) =
        S (vecOf R X c y) ((iotaX X h).symm (x * (g, 1)) * t0)
      rw [hclaim', map_mul, ← ha1, mul_assoc, hcomm, ← mul_assoc]
end GlobalTheory.RowEvalHH
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.conjTranslatedRowEvaluation_intertwines_realGroup : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → HostHyp D → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)), t ∈ GfC (Yc D 0) → (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D (D.sp.Y 0) τ), ∀ w, c τ ((MP R).rep τ g w) = X.B.σ (X.pl.symm τ) (uMat ((iotaX X h (atTau R.θ (D.sp.Y 0) τ g)).1 (X.pl.symm τ))) (c τ w)) → ∀ S ∈ EP R F, ∀ (g : X.B.I.Ginf) (y : ∀ τ, ↥(GlobalTheory.RowEvalHH.Wsub R X c τ)), ∃ y' : ∀ τ, ↥(GlobalTheory.RowEvalHH.Wsub R X c τ), GlobalTheory.RowEvalHH.tensT X (fun τ => (y' τ : X.B.H (X.pl.symm τ))) = X.B.σs g (GlobalTheory.RowEvalHH.tensT X (fun τ => (y τ : X.B.H (X.pl.symm τ)))) ∧ GlobalTheory.RowEvalHH.evF R X h t c S y' = X.B.R (g, 1) (GlobalTheory.RowEvalHH.evF R X h t c S y) := by
  first | exact @GlobalTheory.RowEvalHH.evF_equiv | exact GlobalTheory.RowEvalHH.evF_equiv | (intros; apply GlobalTheory.RowEvalHH.evF_equiv <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.EvalNormTransfer
theorem evalTranslate_norm : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → ∀ t ∈ GfC (Yc D 0), ∃ c : ℝ, 0 < c ∧ ∀ v₀ : (MP R).Vec, (∀ τ, ‖(v₀ τ : (MP R).H τ)‖ = 1) → ∀ S ∈ EP R F, MemLp (fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) 2 (muX X) ∧ ∫ x, ‖(fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) x‖ ^ 2 ∂(muX X) = c * (ipM (MP R) R.ν0 R.fd0 S S).re ∧ ((ipM (MP R) R.ν0 R.fd0 S S).re = 0 → S = 0) := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F X h hL hG hM t ht
  haveI hνH : R.ν0.IsHaarMeasure := hM.ν0.1.1
  obtain ⟨c, hc, hmap⟩ := @exists_map_eq_smul D X h R.ν0 hνH
  obtain ⟨hι, hιs⟩ := measurable_of_borel X (iotaX X h) (borel_inst X)
  have hTr : SquareIntegrableTransfer R.ν0 R.fd0 X (iotaX X h).toMulEquiv t c :=
    squareIntegrableTransfer_of_rational_points R.ν0 R.fd0 X _ t c hι hιs hc hmap hνH hM.ν0.2 (iotaX_rat X h)
  refine ⟨c, hc, fun v₀ hv S hS => ?_⟩
  have hI := GlobalTheory.T.goodRows_level_sub_principalLevel_hilbertModel R hM
  have hS' : S ∈ R.EEat (R.levR F true) := hS
  have hMult : S ∈ Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F true)))
      (levChi _ (R.βY 0) (R.dat0 (R.levR F true))) := hS'.1
  have hcl := Formalism.IndefR.PeterssonHilbertSpace.mult_cont_left (M := R.MY 0) (θ := R.θ) (J := _) (χ := _) hMult v₀
  have hip := hI.2.2 _ S hS' S hS'
  have := Formalism.IndefR.PeterssonHilbertSpace.borel_GA (Yc D 0)
  have hL2 : MemLp (S v₀) 2 (R.ν0.restrict R.fd0) := by
    refine (memLp_two_iff_integrable_sq_norm hcl.1.measurable.aestronglyMeasurable).2
      (((hip v₀ v₀).1).norm.congr (.of_forall fun x => ?_))
    simp only [norm_mul, norm_star, sq]
  obtain ⟨hm, hn⟩ := hTr (S v₀) hcl.1 hcl.2 hL2
  refine ⟨hm, hn.trans (congrArg (c * ·) (re_ipM_eq ⟨_, hip⟩ hv).symm), ?_⟩
  intro h0
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.1 (hI.2.1 _ hS')
  have hx : inner ℂ x x = ipM (R.MY 0) R.ν0 R.fd0 (R.HE.e x) (R.HE.e x) := hM.HE.2.2 x x
  have hre : ‖x‖ ^ 2 = (ipM (R.MY 0) R.ν0 R.fd0 (R.HE.e x) (R.HE.e x)).re := by
    rw [← hx]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  have h00 : ‖x‖ ^ 2 = 0 := hre.trans h0
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero] at h00
  rw [h00]
  exact map_zero R.HE.e
end GlobalTheory.EvalNormTransfer
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.RowEvalHHNorm
open GlobalTheory.RowEvalHH
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
theorem evF_multilinear_norm : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)), t ∈ GfC (Yc D 0) → ∀ S ∈ EP R F, ∃ (f : MultilinearMap ℂ (fun τ => ↥(GlobalTheory.RowEvalHH.Wsub R X c τ)) (L2X X)) (K : ℝ), (∀ y, f y = GlobalTheory.RowEvalHH.evF R X h t c S y) ∧ ∀ y, ‖f y‖ ^ 2 = K * ∏ τ, ‖(y τ : X.B.H (X.pl.symm τ))‖ ^ 2 := by
  classical
  intro D G _ _ Pl0 T A Ks _ _ _ R F X h hL hG hM t c ht S hS
  obtain ⟨c0, -, hc0⟩ := GlobalTheory.EvalNormTransfer.evalTranslate_norm R F X h hL hG hM t ht
  set K : ℝ := c0 * (ipM (MP R) R.ν0 R.fd0 S S).re with hKdef
  have hK : ∀ v₀ : (MP R).Vec, (∀ τ, ‖(v₀ τ : (MP R).H τ)‖ = 1) →
      MemLp (fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _
        ((iotaX X h).symm x) t)) 2 (muX X) ∧
      ∫ x, ‖ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _
        ((iotaX X h).symm x) t)‖ ^ 2 ∂(muX X) = K := fun v₀ hv =>
    ⟨(hc0 v₀ hv S hS).1, (hc0 v₀ hv S hS).2.1⟩
  have hmem : ∀ y, MemLp (phi R X h t c S y) 2 (muX X) := fun y =>
    (phi_memLp_integral R X h t c S K hK y).1
  let L : (∀ τ, Wsub R X c τ) → L2X X := fun y => (hmem y).toLp (phi R X h t c S y)
  have hL_add : ∀ [DecidableEq D.what₂.Tau] (y : ∀ τ, Wsub R X c τ) (τ : D.what₂.Tau) (z₁ z₂ : Wsub R X c τ),
      L (Function.update y τ (z₁ + z₂)) = L (Function.update y τ z₁) + L (Function.update y τ z₂) := by
    intro _ y τ z₁ z₂
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (phi_add R X h t c S y τ z₁ z₂) x)
  have hL_smul : ∀ [DecidableEq D.what₂.Tau] (y : ∀ τ, Wsub R X c τ) (τ : D.what₂.Tau) (a : ℂ) (z : Wsub R X c τ),
      L (Function.update y τ (a • z)) = (starRingEnd ℂ a) • L (Function.update y τ z) := by
    intro _ y τ a z
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x => congrFun (phi_smul R X h t c S y τ a z) x)
  let f : MultilinearMap ℂ (fun τ => ↥(Wsub R X c τ)) (L2X X) :=
    { toFun := fun y => conjL (muX X) (L y)
      map_update_add' := fun y τ z₁ z₂ => by
        rw [hL_add, map_add]
      map_update_smul' := fun y τ a z => by
        rw [hL_smul, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_self_apply] }
  refine ⟨f, K, fun y => ?_, fun y => ?_⟩
  · show conjL (muX X) (L y) = evF R X h t c S y
    unfold evF
    split
    · rfl
    · exact absurd (hmem y) ‹_›
  · show ‖conjL (muX X) (L y)‖ ^ 2 = _
    rw [LinearIsometryEquiv.norm_map, norm_sq_toLp_eq]
    exact (phi_memLp_integral R X h t c S K hK y).2
end GlobalTheory.RowEvalHHNorm
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.conjTranslatedRowEvaluation_multilinear_norm_sq : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)), t ∈ GfC (Yc D 0) → ∀ S ∈ EP R F, ∃ (f : MultilinearMap ℂ (fun τ => ↥(GlobalTheory.RowEvalHH.Wsub R X c τ)) (L2X X)) (K : ℝ), (∀ y, f y = GlobalTheory.RowEvalHH.evF R X h t c S y) ∧ ∀ y, ‖f y‖ ^ 2 = K * ∏ τ, ‖(y τ : X.B.H (X.pl.symm τ))‖ ^ 2 := by
  first | exact @GlobalTheory.RowEvalHHNorm.evF_multilinear_norm | exact GlobalTheory.RowEvalHHNorm.evF_multilinear_norm | (intros; apply GlobalTheory.RowEvalHHNorm.evF_multilinear_norm <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory.RowEvalHH GlobalTheory.RowEvalHH.LevelFix
theorem GlobalTheory.RowEvalHH.Re_evF : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → HostHyp D → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)), t ∈ GfC (Yc D 0) → LevelMatchA R F X h t → ∀ S ∈ EP R F, ∀ y : ∀ τ, ↥(GlobalTheory.RowEvalHH.Wsub R X c τ), X.B.Re (GlobalTheory.RowEvalHH.evF R X h t c S y) = GlobalTheory.RowEvalHH.evF R X h t c S y := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F X h hLev hGrp hMod hHost hιE t c ht hLM S hS y
  classical
  have hSM := Formalism.IndefR.Mult.goodPart_le _ _ _ _ _ hS
  have hcl := Formalism.IndefR.PeterssonHilbertSpace.mult_cont_left (MP R) R.θ _ _ hSM (vecOf R X c y)
  have hlev := mult_lev hSM (vecOf R X c y)
  let ιY : X.B.I.GA ≃* GA D (Yc D 0) := (iotaX X h).symm.toMulEquiv
  unfold evF
  by_cases hm : MemLp (fun x => ev (MP R) (vecOf R X c y) S
      (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) 2 (muX X)
  · rw [dif_pos hm]
    set f : X.B.I.GA → ℂ := fun x => ev (MP R) (vecOf R X c y) S
      (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t) with hf
    have hm0 : MemLp (fun x => star (f x)) 2 (muX X) := hm.star
    have eF : star (hm.toLp f) = hm0.toLp (fun x => star (f x)) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_star (hm.toLp f), hm.coeFn_toLp, hm0.coeFn_toLp] with x a1 a2 a3
      rw [a1, a3, Pi.star_apply, a2]
    rw [eF]
    have hfY : ∀ x, f x = S (vecOf R X c y) (ιY x * t) := fun x => rfl
    have hinv : ∀ γ ∈ X.B.I.GFset, ∀ x, star (f (γ * x)) = star (f x) := by
      intro γ hγ x
      congr 1
      rw [hfY, hfY, map_mul, mul_assoc]
      exact hcl.2 _ (iotaX_symm_rat X h γ hγ) _
    have hmeas : Measurable fun x => star (f x) := by
      haveI : IsTopologicalGroup (GA D (D.sp.Y 0)) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
      have : Continuous f := hcl.1.comp ((iotaX X h).symm.continuous.mul continuous_const)
      exact (continuous_star.comp this).measurable
    have hright : ∀ k ∈ X.K2, ∀ x, star (f (x * (1, k))) = X.chi2 k * star (f x) := by
      intro k hk x
      have ek : (kap X h t k : GA D (Yc D 0)) = t⁻¹ * ιY (1, k) * t := rfl
      have e2 : ιY (x * (1, k)) * t = (ιY x * t) * kap X h t k := by
        rw [ek, map_mul]
        simp only [mul_assoc, mul_inv_cancel_left]
      have h1 : f (x * (1, k)) = star (X.chi2 k) * f x := by
        have hl := hlev _ (hLM k hk).1 (ιY x * t)
        rw [(hLM k hk).2] at hl
        rw [hfY, hfY, e2]
        exact hl
      rw [h1, star_mul', star_star, mul_comm]
    have hK := Formalism.L2.SG.Closed.level_subgroup_is_group X
    have hKL := Formalism.L2.SG.Closed.level_subgroup_properties X
    have hKM : MeasurableSet X.K2 := (Formalism.L2.SG.PoincareInHH.Cut.level_subgroup_isClopen X hK hKL).isOpen.measurableSet
    have hfix : ∀ᵐ z ∂(X.B.I.muA X.B.μf), ∫ g, X.B.e g * star (f (z * (1, g))) ∂X.B.μf = star (f z) := by
      refine Filter.Eventually.of_forall fun z => ?_
      have hvol : (X.B.μf X.K2).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hKL.2.2.1.ne', hKL.2.2.2.ne⟩
      have hfun : (fun g => X.B.e g * star (f (z * (1, g)))) =
          X.K2.indicator (fun _ => star (f z) / ((X.B.μf X.K2).toReal : ℂ)) := by
        funext g
        rw [X.e_eq g]
        by_cases hg : g ∈ X.K2
        · have hg' : g ∈ Formalism.L2.SG.HidaSetting.K2set X.B.I X.B.g X.e0 X.z0 X.bw := hg
          rw [if_pos hg', Set.indicator_of_mem hg, hright g hg z]
          have hn : ‖X.chi2 g‖ = 1 := hK.2.2.2.2 g hg
          have hc : star (X.chi2 g) * X.chi2 g = 1 := by
            rw [RCLike.star_def, RCLike.conj_mul, hn]; simp
          show star (X.chi2 g) / ((X.B.μf X.K2).toReal : ℂ) * (X.chi2 g * star (f z)) =
            star (f z) / ((X.B.μf X.K2).toReal : ℂ)
          rw [div_mul_eq_mul_div, ← mul_assoc, hc, one_mul]
        · have hg' : g ∉ Formalism.L2.SG.HidaSetting.K2set X.B.I X.B.g X.e0 X.z0 X.bw := hg
          rw [if_neg hg', Set.indicator_of_notMem hg, zero_mul]
      rw [hfun, integral_indicator hKM, setIntegral_const]
      simp only [measureReal_def, Complex.real_smul]
      have hC : ((X.B.μf X.K2).toReal : ℂ) ≠ 0 := by exact_mod_cast hvol
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hC]
    exact Formalism.L2.SG.Pf.idempotent_fixes_invariant_L2 X (fun x => star (f x)) hmeas hinv hm0 hfix
  · rw [dif_neg hm]
    have h0 : (star (0 : L2X X)) = 0 := (Formalism.L2.SG.RowDict.conjL (muX X)).map_zero
    rw [h0, map_zero]
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.conj_translatedRowEvaluation_levelProjector_fixed : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → HostHyp D → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)), t ∈ GfC (Yc D 0) → LevelMatchA R F X h t → ∀ S ∈ EP R F, ∀ y : ∀ τ, ↥(GlobalTheory.RowEvalHH.Wsub R X c τ), X.B.Re (GlobalTheory.RowEvalHH.evF R X h t c S y) = GlobalTheory.RowEvalHH.evF R X h t c S y := by
  first | exact @GlobalTheory.RowEvalHH.Re_evF | exact GlobalTheory.RowEvalHH.Re_evF | (intros; apply GlobalTheory.RowEvalHH.Re_evF <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.translatedRowEvaluation_squareIntegrable_norm : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → ∀ t ∈ GfC (Yc D 0), ∃ c : ℝ, 0 < c ∧ ∀ v₀ : (MP R).Vec, (∀ τ, ‖(v₀ τ : (MP R).H τ)‖ = 1) → ∀ S ∈ EP R F, MemLp (fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) 2 (muX X) ∧ ∫ x, ‖(fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) x‖ ^ 2 ∂(muX X) = c * (ipM (MP R) R.ν0 R.fd0 S S).re ∧ ((ipM (MP R) R.ν0 R.fd0 S S).re = 0 → S = 0) := by
  first | exact @GlobalTheory.EvalNormTransfer.evalTranslate_norm | exact GlobalTheory.EvalNormTransfer.evalTranslate_norm | (intros; apply GlobalTheory.EvalNormTransfer.evalTranslate_norm <;> assumption)
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEvalHH
theorem GlobalTheory.RowEvalHH.conj_eval_mem_HH : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → HostHyp D → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)) (v₀ : (MP R).Vec), t ∈ GfC (Yc D 0) → LevelMatchA R F X h t → (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D (D.sp.Y 0) τ), ∀ w, c τ ((MP R).rep τ g w) = X.B.σ (X.pl.symm τ) (uMat ((iotaX X h (atTau R.θ (D.sp.Y 0) τ g)).1 (X.pl.symm τ))) (c τ w)) → (∀ τ, c τ (v₀ τ : (MP R).H τ) = X.B.w (X.pl.symm τ)) → ∀ S ∈ EP R F, ∀ φ : L2X X, φ =ᵐ[muX X] (fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) → star φ ∈ HHX X := by
  intro D G _ _ Pl0 T A Ks _ _ _ R F X h hLev hGrp hMod hHost hιE t c v₀ ht hLM hc hv S hS φ hφ
  classical
  obtain ⟨hDS, -, -, -, -, hloc⟩ := GlobalTheory.T.discreteSeries_testData_large_gaps_integrable X hHost
  obtain ⟨hinj, hran⟩ := Formalism.L2.SG.Closed.RowsBij_holds X.B.I X.B.μf X.B.fund X.B.fund_spec X.B.R X.B.R_spec
    X.B.e X.B.Re X.B.Re_spec X.B.H X.B.σ X.dv X.B.w (fun v => (X.ds v).2.2.1) (fun v => (X.ds v).2.2.2.1)
    (fun v => (hDS v).2.2.2) (fun v => (X.low v).1) hloc X.Rph X.Rph_spec X.B.Hs X.B.σs X.B.tens X.B.tens_spec

  let u : (∀ τ, ↥(Wsub R X c τ)) → X.B.Hs := fun y => tensT X (fun τ => (y τ : X.B.H (X.pl.symm τ)))
  obtain ⟨f, K, hfe, hfn⟩ := GlobalTheory.T.conjTranslatedRowEvaluation_multilinear_norm_sq R F X h hLev hGrp hMod t c ht S hS
  have hfi := GlobalTheory.T.inner_multilinearMap_eq_mul_prod_inner f K hfn
  have hgram : ∀ a b, ⟪evF R X h t c S a, evF R X h t c S b⟫_ℂ = (K : ℂ) * ⟪u a, u b⟫_ℂ := by
    intro a b
    rw [← hfe a, ← hfe b, hfi a b, tensT_inner]
    rfl
  have hdense : Dense (Submodule.span ℂ (Set.range u) : Set X.B.Hs) :=
    GlobalTheory.T.dense_span_tensor_of_dense_subspaces' (tensT X) (Wsub R X c) (tensT_inner X) (tensT_dense X) (Wsub_dense R X c)
  obtain ⟨Aop, hA⟩ := GlobalTheory.T.exists_clm_of_gram_eq_smul' u (evF R X h t c S) K hgram hdense
  have hHom : Aop ∈ X.B.I.HomS X.B.σs X.B.μf X.B.fund X.B.R := by
    intro g
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨y, rfl⟩
    obtain ⟨y', hy1, hy2⟩ := GlobalTheory.T.conjTranslatedRowEvaluation_intertwines_realGroup R F X h hLev hGrp hMod hHost hιE t c ht hc S hS g y
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    change Aop (X.B.σs g (u y)) = X.B.R (g, 1) (Aop (u y))
    rw [← hy1]
    change Aop (u y') = _
    rw [hA, hA, hy2]
  have hRe : X.B.Re.comp Aop = Aop := by
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨y, rfl⟩
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
    rw [hA]
    exact GlobalTheory.T.conj_translatedRowEvaluation_levelProjector_fixed R F X h hLev hGrp hMod hHost hιE t c ht hLM S hS y
  have heHom : Aop ∈ X.B.I.eHom X.B.σs X.B.μf X.B.fund X.B.R X.B.Re :=
    Submodule.mem_map.2 ⟨Aop, hHom, hRe⟩

  let y₀ : ∀ τ, ↥(Wsub R X c τ) := fun τ => ⟨c τ (v₀ τ), Submodule.mem_map_of_mem (v₀ τ).2⟩
  have hu0 : u y₀ = X.B.tens X.B.w := by
    have : (fun τ => ((y₀ τ : ↥(Wsub R X c τ)) : X.B.H (X.pl.symm τ))) = fun τ => X.B.w (X.pl.symm τ) := by
      funext τ
      exact hv τ
    change tensT X _ = _
    rw [this, tensT_w]
  have hvec : vecOf R X c y₀ = v₀ := by
    funext τ
    apply Subtype.ext
    exact (c τ).symm_apply_apply (v₀ τ)
  obtain ⟨c', -, hnorm⟩ := GlobalTheory.T.translatedRowEvaluation_squareIntegrable_norm R F X h hLev hGrp hMod t ht
  have hunit : ∀ τ, ‖((v₀ τ : (MP R).H τ))‖ = 1 := by
    intro τ
    rw [← (c τ).norm_map, hv τ]
    exact (X.low _).1
  obtain ⟨hmem, -, -⟩ := hnorm v₀ hunit S hS
  have hval : Aop (X.B.tens X.B.w) = star φ := by
    rw [← hu0, hA]
    unfold evF
    rw [hvec, dif_pos hmem]
    congr 1
    exact (Lp.ext (hφ.trans hmem.coeFn_toLp.symm)).symm
  have hmemHH : star φ ∈ Formalism.L2.SG.RowsDef.HH X.B.I X.B.μf X.B.fund X.B.Re X.Rph := by
    rw [← hran]
    exact ⟨⟨Aop, heHom⟩, hval⟩
  exact hmemHH
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D), R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsModels → HostHyp D → (∀ x : X.B.I.E, HEq (X.ιE x) x) → ∀ (t : GA D (Yc D 0)) (c : ∀ τ, (MP R).H τ ≃ₗᵢ⋆[ℂ] X.B.H (X.pl.symm τ)) (v₀ : (MP R).Vec), t ∈ GfC (Yc D 0) → LevelMatchA R F X h t → (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D (D.sp.Y 0) τ), ∀ w, c τ ((MP R).rep τ g w) = X.B.σ (X.pl.symm τ) (uMat ((iotaX X h (atTau R.θ (D.sp.Y 0) τ g)).1 (X.pl.symm τ))) (c τ w)) → (∀ τ, c τ (v₀ τ : (MP R).H τ) = X.B.w (X.pl.symm τ)) → ∀ S ∈ EP R F, ∀ φ : L2X X, φ =ᵐ[muX X] (fun x => ev (MP R) v₀ S (@HMul.hMul (GA D (Yc D 0)) (GA D (Yc D 0)) (GA D (Yc D 0)) _ ((iotaX X h).symm x) t)) → star φ ∈ HHX X := by
  first | exact @GlobalTheory.RowEvalHH.conj_eval_mem_HH | exact GlobalTheory.RowEvalHH.conj_eval_mem_HH | (intros; apply GlobalTheory.RowEvalHH.conj_eval_mem_HH <;> assumption)
