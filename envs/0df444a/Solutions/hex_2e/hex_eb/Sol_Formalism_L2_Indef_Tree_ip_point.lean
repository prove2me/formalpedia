-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.ip_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:53:17.225953+00:00
-- url     : https://prove2.me/submissions/592236b7-5833-410c-bccb-03eaccdc184c

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_5c.hex_24.Thm_Formalism_L2_Indef_Tree_gram_core
import Theorems.hex_1c.hex_53.Thm_Formalism_L2_Indef_Tree_fcoord_sum
import Theorems.hex_41.hex_8c.Thm_Formalism_L2_Indef_Tree_normAt_sq_eq
import Theorems.hex_cc.hex_3c.Thm_Formalism_L2_Indef_Tree_fcoord_scale
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_aa.hex_26.Thm_Formalism_LFunctionChainParameters_LLcv_fcoord_sum
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.Indef.Tree
theorem _root_.solution (wf : Df.WF) (S : IndefData Df) (hl1a : S.BaseTypeSubspacesMapOntoBothSides) (hl1c : S.RowLatticeBoundForBasis) (hXE : ∀ v, IsUnit (S.XE v).det)
    (g : InfinitePlace K → ℝ) (hg : ∀ v p, Df.Qp Bs.μ0 p ≠ ⊥ → g v ≤ ∑ j, Real.log (S.lam j Bs.μ0 p v))
    (v : InfinitePlace K) (q : Fin (Df.dQ Bs.μ0) → K) :
    Real.exp (g v) * Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin (Df.dQ Bs.μ0))) (Df.XQ Bs.μ0) v q ^ 2 ≤
      Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin S.D)) (Formalism.DivisionValues.scaleFrame (fun v => (S.κ v)⁻¹) S.XE) v
        ((S.ι Bs.μ0).mulVec q) ^ 2 := by
  classical
  have hκ : ∀ v, 0 < S.κ v := hl1c.2.2.1
  have hκi : ∀ v, 0 < (S.κ v)⁻¹ := fun v => inv_pos.mpr (hκ v)
  have hinj : Function.Injective (S.ι Bs.μ0).mulVecLin := (hl1c.1 Bs.μ0).1

  have hq : q ∈ ⨆ p, Df.Qp Bs.μ0 p := by rw [wf.Qp_top]; exact Submodule.mem_top
  obtain ⟨qp, hqp, hqs⟩ : ∃ qp : Bs.Ix → Fin (Df.dQ Bs.μ0) → K, (∀ p, qp p ∈ Df.Qp Bs.μ0 p) ∧ ∑ p, qp p = q := by
    induction hq using Submodule.iSup_induction' with
    | mem i y hy =>
      refine ⟨Pi.single i y, fun j => ?_, by simp⟩
      rcases eq_or_ne j i with rfl | h
      · simpa using hy
      · simp [h]
    | zero => exact ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨f1, hf1, rfl⟩ := hy
      obtain ⟨f2, hf2, rfl⟩ := hz
      exact ⟨f1 + f2, fun i => Submodule.add_mem _ (hf1 i) (hf2 i), by simp [Finset.sum_add_distrib]⟩

  have hpart : ∀ p, S.Qpart Bs.μ0 p = Df.Qp Bs.μ0 p := by
    intro p
    unfold IndefData.Qpart
    rw [← hl1a.1 p]
    exact Submodule.comap_map_eq_of_injective hinj _
  set bQ := Pi.basisFun K (Fin (Df.dQ Bs.μ0))
  set bE := Pi.basisFun K (Fin S.D)
  set XE' := Formalism.DivisionValues.scaleFrame (fun v => (S.κ v)⁻¹) S.XE
  set a : Bs.Ix → Fin (Df.dQ Bs.μ0) → ℂ := fun p => Formalism.HermitianLatticesTheory.fcoord bQ (Df.XQ Bs.μ0) v (qp p)
  set A : Bs.Ix → Fin S.D → ℂ := fun p => Formalism.HermitianLatticesTheory.fcoord bE XE' v ((S.ι Bs.μ0).mulVec (qp p))
  set s : Bs.Ix → ℝ := fun p => ∏ j, S.lam j Bs.μ0 p v
  have hA : ∀ p p', star (A p) ⬝ᵥ A p' = (s p : ℂ) * (star (a p) ⬝ᵥ a p') := by
    intro p p'
    have hsc := hl1c.2.2.2.2.1 Bs.μ0 v (Or.inl rfl) p (qp p) (by rw [hpart]; exact hqp p) (qp p')
    simp only [A, a, XE']
    rw [fcoord_scale _ hκi _ hXE, fcoord_scale _ hκi _ hXE, star_smul, smul_dotProduct, dotProduct_smul]
    have e1 : star (Formalism.HermitianLatticesTheory.fcoord bE S.XE v ((S.ι Bs.μ0).mulVec (qp p))) ⬝ᵥ
        Formalism.HermitianLatticesTheory.fcoord bE S.XE v ((S.ι Bs.μ0).mulVec (qp p')) =
        ((S.κ v * ∏ j, S.lam j Bs.μ0 p v : ℝ) : ℂ) * (star (a p) ⬝ᵥ a p') := hsc
    rw [e1, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul]
    have hsq : ((Real.sqrt (S.κ v)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (S.κ v)⁻¹ : ℝ) : ℂ) = (((S.κ v)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hκi v).le]
    have hk : (((S.κ v)⁻¹ : ℝ) : ℂ) * ((S.κ v : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hκ v).ne', Complex.ofReal_one]
    simp only [s]
    push_cast at hsq hk ⊢
    linear_combination ((S.κ v : ℂ) * (∏ j, (S.lam j Bs.μ0 p v : ℂ)) * (star (a p) ⬝ᵥ a p')) * hsq +
      ((∏ j, (S.lam j Bs.μ0 p v : ℂ)) * (star (a p) ⬝ᵥ a p')) * hk
  have hm : ∀ p, a p ≠ 0 → Real.exp (g v) ≤ s p := by
    intro p hap
    have hne : Df.Qp Bs.μ0 p ≠ ⊥ := by
      intro h
      apply hap
      have : qp p = 0 := by have := hqp p; rw [h] at this; exact (Submodule.mem_bot K).mp this
      have hv0 : Formalism.HermitianLatticesTheory.vecAt bQ v (0 : Fin (Df.dQ Bs.μ0) → K) = 0 := by funext i; simp [Formalism.HermitianLatticesTheory.vecAt]
      simp only [a, this, Formalism.HermitianLatticesTheory.fcoord, hv0, Matrix.mulVec_zero]
    have h1 := hg v p hne
    have hpos : ∀ j, 0 < S.lam j Bs.μ0 p v := fun j => hl1c.2.2.2.1 j Bs.μ0 p v
    calc Real.exp (g v) ≤ Real.exp (∑ j, Real.log (S.lam j Bs.μ0 p v)) := Real.exp_le_exp.mpr h1
      _ = s p := by rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j _ => Real.exp_log (hpos j)
  have hcore := gram_core a A s (Real.exp (g v)) hA hm
  have eq1 : Formalism.HermitianLatticesTheory.fcoord bQ (Df.XQ Bs.μ0) v q = ∑ p, a p := by rw [← hqs, fcoord_sum]
  have eq2 : Formalism.HermitianLatticesTheory.fcoord bE XE' v ((S.ι Bs.μ0).mulVec q) = ∑ p, A p := by
    rw [← hqs, Matrix.mulVec_sum, fcoord_sum]
  rw [normAt_sq_eq, normAt_sq_eq, eq1, eq2]
  exact hcore
end Formalism.L2.Indef.Tree
