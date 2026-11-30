-- Prove2me | Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
-- name    : Formalism_LocalToGlobal_Columns_MtAdWt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:07:04.976097+00:00
-- url     : https://prove2.me/theorems/18d16f02-bf78-5959-a636-39cf21e2bcfa
-- title:
--   Mt Ad Wt
-- statement:
--   Definitions and structural lemmas for Mt Ad Wt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtAdWt.lean

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_da.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtDualUniq
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_94.hex_08.Thm_Formalism_GradedWeylDivisibility_hwMem
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
import Theorems.hex_a8.hex_07.Thm_PI_WGB_natW_anti_A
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
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll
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
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
section MtwRat
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
abbrev mtwInc : GL (Fin n) L →* GL (Fin n) (AL L) :=
  Matrix.GeneralLinearGroup.map (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L)
theorem mtwInc_injective : Function.Injective (mtwInc (L := L) (n := n)) := by
  have hf : Function.Injective (Algebra.TensorProduct.includeLeftRingHom : L →+* AL L) := by
    first
      | exact RingHom.injective _
      | exact Algebra.TensorProduct.includeLeft_injective (RingHom.injective _)
      | exact Algebra.TensorProduct.includeLeft_injective (S := L) (RingHom.injective (algebraMap _ _))
  intro a b h
  apply Units.ext
  ext i j
  have hij := congrArg (fun g : GL (Fin n) (AL L) => (g : Matrix (Fin n) (Fin n) (AL L)) i j) h
  first
    | exact hf hij
    | exact hf (by simpa using hij)
theorem mtw_mem (γ : GQ L n) : ((γ : GAf L n) : GL (Fin n) (AL L)) ∈ (GQ0 L n).map mtwInc := by
  first
    | exact Subgroup.mem_subgroupOf.1 γ.2
    | exact γ.2
def mtwRatFun (γ : GQ L n) : GL (Fin n) L := (Subgroup.mem_map.1 (mtw_mem γ)).choose
theorem mtwRatFun_mem (γ : GQ L n) : mtwRatFun γ ∈ GQ0 L n :=
  (Subgroup.mem_map.1 (mtw_mem γ)).choose_spec.1
theorem mtwInc_mtwRatFun (γ : GQ L n) : mtwInc (mtwRatFun γ) = ((γ : GAf L n) : GL (Fin n) (AL L)) :=
  (Subgroup.mem_map.1 (mtw_mem γ)).choose_spec.2
def mtwRat : GQ L n →* GL (Fin n) L where
  toFun := mtwRatFun
  map_one' := mtwInc_injective (by rw [mtwInc_mtwRatFun, map_one]; rfl)
  map_mul' γ δ := mtwInc_injective (by rw [map_mul, mtwInc_mtwRatFun, mtwInc_mtwRatFun, mtwInc_mtwRatFun]; rfl)
theorem mtwRat_mem (γ : GQ L n) : mtwRat γ ∈ GQ0 L n :=
  mtwRatFun_mem γ
theorem mtwRat_eq_of_match (γ : GQ L n) (γ₀ : GL (Fin n) L)
    (h : (((γ : GAf L n) : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) =
      (γ₀ : Matrix (Fin n) (Fin n) L).map (Algebra.TensorProduct.includeLeftRingHom)) : γ₀ = mtwRat γ := by
  apply mtwInc_injective
  rw [show mtwRat γ = mtwRatFun γ from rfl, mtwInc_mtwRatFun]
  first
    | exact Units.ext h.symm
    | (apply Units.ext; rw [h]; rfl)
    | (apply Units.ext; ext i j; simp [h])
end MtwRat
section Reps
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
def mtwEmb (emb : ι → L →+* ℂ) : GL (Fin n) L →* (ι → GL (Fin n) ℂ) :=
  MonoidHom.pi fun τ => Matrix.GeneralLinearGroup.map (emb τ)
def mtwInvTr : (ι → GL (Fin n) ℂ) →* (ι → GL (Fin n) ℂ) where
  toFun g τ := inside₂ ℂ n (g τ)
  map_one' := by
    funext τ
    apply Units.ext
    simp [inside₂]
  map_mul' g h := by
    funext τ
    apply Units.ext
    simp [inside₂, Matrix.transpose_mul]
def mtwConj (emb : ι → L →+* ℂ) : ι → L →+* ℂ := fun τ => ComplexEmbedding.conjugate (emb τ)
def tenRep (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : Representation ℂ (GQ L n) (VV ℂ lam) :=
  (rhoK lam).comp ((mtwEmb emb).comp mtwRat)
def mtRep (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : Representation ℂ (GQ L n) (VV ℂ lam) :=
  (rhoK lam).comp (mtwInvTr.comp ((mtwEmb emb).comp mtwRat))
theorem embedding_complexConj_eq_conjugate (φ : L →+* ℂ) (x : L) :
    φ ((IsCMField.complexConj L : L →+* L) x) = ComplexEmbedding.conjugate φ x := by
  first
    | exact (IsCMField.complexEmbedding_complexConj φ x).trans (ComplexEmbedding.conjugate_coe_eq φ x).symm
    | (rw [ComplexEmbedding.conjugate_coe_eq]; exact IsCMField.complexEmbedding_complexConj φ x)
    | simp [ComplexEmbedding.conjugate_coe_eq]
theorem mtwInvTr_emb (emb : ι → L →+* ℂ) (γ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n) :
    mtwInvTr (mtwEmb emb γ₀) = mtwEmb (mtwConj emb) γ₀ := by
  have hinv : ((γ₀⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      ReciprocityTheory.Aut.conjT (IsCMField.complexConj L : L →+* L) γ₀ :=
    Units.inv_eq_of_mul_eq_one_right hγ
  funext τ
  apply Units.ext
  ext a b
  have e1 : ((mtwInvTr (mtwEmb emb γ₀) τ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b =
      emb τ (((γ₀⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) b a) := rfl
  have e2 : ((mtwEmb (mtwConj emb) γ₀ τ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) a b =
      ComplexEmbedding.conjugate (emb τ) ((γ₀ : Matrix (Fin n) (Fin n) L) a b) := rfl
  rw [e1, e2, hinv]
  simp only [ReciprocityTheory.Aut.conjT, Matrix.transpose_apply, Matrix.map_apply]
  exact embedding_complexConj_eq_conjugate (emb τ) _
theorem mtRep_eq_tenRep (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) :
    mtRep emb lam = tenRep (mtwConj emb) lam := by
  apply MonoidHom.ext
  intro γ
  simp only [mtRep, tenRep, MonoidHom.comp_apply]
  rw [mtwInvTr_emb emb _ (mtwRat_mem γ)]
end Reps
section Poly
variable {ι : Type} [Fintype ι] {n : ℕ}
def mtwUniv : Pol ℂ ι n →ₐ[ℂ] MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) ℂ) :=
  aeval fun v => ∑ b : Fin n, C (X (v.1, b, v.2.1)) * X (v.1, b, v.2.2)
theorem mtwUniv_map (M : ι → Matrix (Fin n) (Fin n) ℂ) (F : Pol ℂ ι n) :
    MvPolynomial.map (eval fun y : ι × Fin n × Fin n => M y.1 y.2.1 y.2.2) (mtwUniv F) =
      Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (M τ)ᵀ) F := by
  induction F using MvPolynomial.induction_on
  · simp [mtwUniv, Formalism.GradedWeylDivisibility.blockAct, MvPolynomial.algebraMap_apply]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p v hp
    have hX : MvPolynomial.map (eval fun y : ι × Fin n × Fin n => M y.1 y.2.1 y.2.2) (mtwUniv (X v)) =
        Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (M τ)ᵀ) (X v) := by
      simp [mtwUniv, Formalism.GradedWeylDivisibility.blockAct, Matrix.transpose_apply]
    simp only [map_mul, hp, hX]
def mtwCf (ℓ : Pol ℂ ι n →ₗ[ℂ] ℂ)
    (Q : MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) ℂ)) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  ∑ m ∈ Q.support, coeff m Q * C (ℓ (monomial m 1))
theorem mtwCf_eval (ℓ : Pol ℂ ι n →ₗ[ℂ] ℂ) (y : ι × Fin n × Fin n → ℂ)
    (Q : MvPolynomial (ι × Fin n × Fin n) (MvPolynomial (ι × Fin n × Fin n) ℂ)) :
    eval y (mtwCf ℓ Q) = ℓ (MvPolynomial.map (eval y) Q) := by
  conv_rhs => rw [Q.as_sum]
  simp only [mtwCf, map_sum, MvPolynomial.map_monomial, map_mul, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm : (monomial m (eval y (coeff m Q)) : MvPolynomial (ι × Fin n × Fin n) ℂ) =
      eval y (coeff m Q) • monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, LinearMap.map_smul, smul_eq_mul]
def mtwCoord (lam : ι → DomWeight n) (i : VVIdx lam) : Pol ℂ ι n →ₗ[ℂ] ℂ :=
  (LinearMap.exists_extend ((bVV ℂ lam).coord i)).choose
theorem mtwCoord_spec (lam : ι → DomWeight n) (i : VVIdx lam) (F : VV ℂ lam) :
    mtwCoord lam i (F : Pol ℂ ι n) = (bVV ℂ lam).repr F i := by
  have h := LinearMap.congr_fun (LinearMap.exists_extend ((bVV ℂ lam).coord i)).choose_spec F
  rw [LinearMap.comp_apply, Module.Basis.coord_apply] at h
  exact h
def mtwCoef (lam : ι → DomWeight n) (i j : VVIdx lam) : MvPolynomial (ι × Fin n × Fin n) ℂ :=
  mtwCf (mtwCoord lam i) (mtwUniv (bVVfun ℂ lam j))
theorem mtwCoef_eval (lam : ι → DomWeight n) (M : ι → Matrix (Fin n) (Fin n) ℂ) (i j : VVIdx lam) :
    eval (fun y : ι × Fin n × Fin n => M y.1 y.2.1 y.2.2) (mtwCoef lam i j) =
      mtwCoord lam i (Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (M τ)ᵀ) (bVVfun ℂ lam j)) := by
  unfold mtwCoef
  rw [mtwCf_eval, mtwUniv_map]
theorem mtw_eval_aeval {σ ρ : Type} (f : σ → MvPolynomial ρ ℂ) (d : ρ → ℂ) (P : MvPolynomial σ ℂ) :
    eval d (aeval f P) = eval (fun x => eval d (f x)) P := by
  induction P using MvPolynomial.induction_on
  · simp [MvPolynomial.algebraMap_eq]
  · rename_i p q hp hq
    simp only [map_add, hp, hq]
  · rename_i p v hp
    simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
end Poly
section Alg
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
def mtwDetP (σ : L →+* ℂ) : MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ :=
  (Matrix.of fun a b => (X (σ, a, b) : MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ)).det
theorem detPolynomial_eval (σ : L →+* ℂ) (y : (L →+* ℂ) × Fin n × Fin n → ℂ) :
    eval y (mtwDetP σ) = (Matrix.of fun a b => y (σ, a, b)).det := by
  unfold mtwDetP
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply]
theorem mtw_det_conj (σ : L →+* ℂ) (γ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n) :
    ComplexEmbedding.conjugate σ (γ₀ : Matrix (Fin n) (Fin n) L).det = (σ (γ₀ : Matrix (Fin n) (Fin n) L).det)⁻¹ := by
  have hu : (γ₀ : Matrix (Fin n) (Fin n) L) * ReciprocityTheory.Aut.conjT (IsCMField.complexConj L : L →+* L) γ₀ = 1 := hγ
  have hd := congrArg Matrix.det hu
  rw [Matrix.det_mul, Matrix.det_one, ReciprocityTheory.Aut.conjT, Matrix.det_transpose] at hd
  have hm : ((γ₀ : Matrix (Fin n) (Fin n) L).map (IsCMField.complexConj L : L →+* L)).det =
      (IsCMField.complexConj L : L →+* L) (γ₀ : Matrix (Fin n) (Fin n) L).det := (RingHom.map_det _ _).symm
  rw [hm] at hd
  have hs := congrArg σ hd
  rw [map_mul, map_one, embedding_complexConj_eq_conjugate] at hs
  exact eq_inv_of_mul_eq_one_right hs
def mtwTwP (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ :=
  ∏ τ, if 0 ≤ (lam τ).detShift then mtwDetP (emb τ) ^ (lam τ).detShift.toNat
    else mtwDetP (ComplexEmbedding.conjugate (emb τ)) ^ (-(lam τ).detShift).toNat
def mtwPt (γ₀ : Matrix (Fin n) (Fin n) L) : (L →+* ℂ) × Fin n × Fin n → ℂ := fun p => p.1 (γ₀ p.2.1 p.2.2)
theorem twistPolynomial_eval (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (γ₀ : GL (Fin n) L) (hγ : γ₀ ∈ GQ0 L n) :
    eval (mtwPt (γ₀ : Matrix (Fin n) (Fin n) L)) (mtwTwP emb lam) = detTwK lam (mtwEmb emb γ₀) := by
  have hdet : ∀ σ : L →+* ℂ, eval (mtwPt (γ₀ : Matrix (Fin n) (Fin n) L)) (mtwDetP σ) =
      σ (γ₀ : Matrix (Fin n) (Fin n) L).det := by
    intro σ
    rw [detPolynomial_eval, RingHom.map_det]
    rfl
  unfold mtwTwP detTwK
  rw [map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have hP : detPow ℂ n (mtwEmb emb γ₀ τ) (lam τ).detShift =
      (emb τ (γ₀ : Matrix (Fin n) (Fin n) L).det) ^ (lam τ).detShift := by
    show (((Matrix.GeneralLinearGroup.det (mtwEmb emb γ₀ τ)) ^ (lam τ).detShift : ℂˣ) : ℂ) = _
    rw [Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
    rfl
  rw [hP]
  split_ifs with h
  · rw [map_pow, hdet, ← zpow_natCast, Int.toNat_of_nonneg h]
  · rw [map_pow, hdet, mtw_det_conj (emb τ) γ₀ hγ, ← zpow_natCast, Int.toNat_of_nonneg (by omega), inv_zpow',
      neg_neg]
def tenP (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (i j : VVIdx lam) : MvPolynomial ((L →+* ℂ) × Fin n × Fin n) ℂ :=
  mtwTwP emb lam * aeval (fun y : ι × Fin n × Fin n => (X (emb y.1, y.2.1, y.2.2) : MvPolynomial _ ℂ)) (mtwCoef lam i j)
theorem eval_tensorCoeff (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (i j : VVIdx lam) (y : (L →+* ℂ) × Fin n × Fin n → ℂ) :
    eval y (tenP emb lam i j) = eval y (mtwTwP emb lam) *
      mtwCoord lam i (Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (Matrix.of fun a b => y (emb τ, a, b))ᵀ) (bVVfun ℂ lam j)) := by
  have key := mtwCoef_eval lam (fun τ => Matrix.of fun a b => y (emb τ, a, b)) i j
  simp only [Matrix.of_apply] at key
  simp only [tenP, map_mul, mtw_eval_aeval, MvPolynomial.eval_X, key]
theorem tenRep_toMatrix (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (γ : GQ L n) (γ₀ : GL (Fin n) L)
    (hm : (((γ : GAf L n) : GL (Fin n) (AL L)) : Matrix (Fin n) (Fin n) (AL L)) =
      (γ₀ : Matrix (Fin n) (Fin n) L).map (Algebra.TensorProduct.includeLeftRingHom)) :
    LinearMap.toMatrix (bVV ℂ lam) (bVV ℂ lam) (tenRep emb lam γ) =
      fun i j => MvPolynomial.eval (fun p => p.1 ((γ₀ : Matrix _ _ L) p.2.1 p.2.2)) (tenP emb lam i j) := by
  have h0 := mtwRat_eq_of_match γ γ₀ hm
  subst h0
  have hb : ∀ j, ((bVV ℂ lam j : VV ℂ lam) : Pol ℂ ι n) = bVVfun ℂ lam j := by
    intro j
    first
      | simp only [bVV, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
      | simp [bVV]
      | rfl
  have htw : MvPolynomial.eval (fun p : (L →+* ℂ) × Fin n × Fin n => p.1 (((mtwRat γ : GL (Fin n) L) :
      Matrix (Fin n) (Fin n) L) p.2.1 p.2.2)) (mtwTwP emb lam) = detTwK lam (mtwEmb emb (mtwRat γ)) :=
    twistPolynomial_eval emb lam _ (mtwRat_mem γ)
  ext i j
  rw [LinearMap.toMatrix_apply, eval_tensorCoeff, htw, ← mtwCoord_spec]
  show mtwCoord lam i (actP lam (mtwEmb emb (mtwRat γ)) ((bVV ℂ lam j : VV ℂ lam) : Pol ℂ ι n)) = _
  rw [hb, actP, LinearMap.smul_apply, LinearMap.map_smul, smul_eq_mul]
  rfl
theorem tenRep_alg (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : IsAlgWeight L n (tenRep emb lam) := by
  refine ⟨?_, VVIdx lam, inferInstance, inferInstance, bVV ℂ lam, tenP emb lam,
    fun γ γ₀ hm => tenRep_toMatrix emb lam γ γ₀ hm⟩
  first
    | exact FiniteDimensional.of_fintype_basis (bVV ℂ lam)
    | exact Module.Finite.of_basis (bVV ℂ lam)
    | infer_instance
theorem mtRep_alg (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : IsAlgWeight L n (mtRep emb lam) := by
  rw [mtRep_eq_tenRep]
  exact tenRep_alg _ _
def TenIrr (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : Prop := (mtRep emb lam).IsIrreducible
def mtWt (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (h : TenIrr emb lam) : NG.AlgWt L n where
  W := VV ℂ lam
  ρ := mtRep emb lam
  alg := mtRep_alg emb lam
  irr := h
end Alg
section HW
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
theorem mtwConj_conj (emb : ι → L →+* ℂ) : mtwConj (mtwConj emb) = emb := by
  funext τ
  first
    | exact ComplexEmbedding.conjugate_conjugate (emb τ)
    | simp [mtwConj]
theorem tenRep_eq_mtRep (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) : tenRep emb lam = mtRep (mtwConj emb) lam := by
  rw [mtRep_eq_tenRep, mtwConj_conj]
def tenWt (emb : ι → L →+* ℂ) (lam : ι → DomWeight n) (h : TenIrr (mtwConj emb) lam) : NG.AlgWt L n where
  W := VV ℂ lam
  ρ := tenRep emb lam
  alg := tenRep_alg emb lam
  irr := by
    rw [tenRep_eq_mtRep]
    exact h
def mtwHw (lam : ι → DomWeight n) : VV ℂ lam :=
  ⟨ten fun τ => extremal ℂ n (lam τ), Submodule.subset_span ⟨fun τ => extremal ℂ n (lam τ),
    fun τ => Formalism.GradedWeylDivisibility.hwMem ℂ n n le_rfl _ (PI.WGB.natW_anti_A (lam τ)), rfl⟩⟩
end HW
section HW2
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end HW2
section Dual
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
end Dual
end Formalism.L2.Col


