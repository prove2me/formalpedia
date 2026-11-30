-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.ip_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:06.063126+00:00
-- url     : https://prove2.me/submissions/1a1a5fba-07d9-452e-812f-843b50b9f72b

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_bd.hex_f2.Thm_Formalism_L2_Indef_Tree_isUnit_scaleFrame
import Theorems.hex_2e.hex_eb.Thm_Formalism_L2_Indef_Tree_ip_point
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_11.hex_0a.Thm_Formalism_HN_PlaceOperatorNorms_normAt_map_le
import Theorems.hex_82.hex_5c.Thm_Formalism_HN_PlaceOperatorNorms_opNormAt_pos
import Theorems.hex_8b.hex_4f.Thm_Formalism_HN_twist_finrank_eq
import Theorems.hex_f4.hex_57.Thm_Formalism_L2_Geo_ExtensionFiltration_opNormAt_le_of_points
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
theorem _root_.solution [IsTotallyComplex K] (wf : Df.WF) (S : IndefData Df) (hl1a : S.BaseTypeSubspacesMapOntoBothSides) (hl1c : S.RowLatticeBoundForBasis)
    (hXE : ∀ v, IsUnit (S.XE v).det) (hD : 0 < S.D) {n : ℕ} (X' : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ)
    (hX' : ∀ v, IsUnit (X' v).det) (Ψ : Matrix (Fin n) (Fin S.D) K) (hΨ : Function.Injective Ψ.mulVec)
    (g : InfinitePlace K → ℝ) (hg : ∀ v p, Df.Qp Bs.μ0 p ≠ ⊥ → g v ≤ ∑ j, Real.log (S.lam j Bs.μ0 p v)) :
    htMap (Pi.basisFun K (Fin S.D)) (Formalism.DivisionValues.scaleFrame (fun v => (S.κ v)⁻¹) S.XE) (Pi.basisFun K (Fin n)) X'
        (Matrix.mulVecLin Ψ) ≤
      htMap (Pi.basisFun K (Fin (Df.dQ Bs.μ0))) (Df.XQ Bs.μ0) (Pi.basisFun K (Fin n)) X'
        (Matrix.mulVecLin (Ψ * S.ι Bs.μ0)) - meanInf K g := by
  classical
  have hκ : ∀ v, 0 < S.κ v := hl1c.2.2.1
  have hκi : ∀ v, 0 < (S.κ v)⁻¹ := fun v => inv_pos.mpr (hκ v)
  have hXQ : ∀ v, IsUnit (Df.XQ Bs.μ0 v).det := fun v => (wf.XQ_quot Bs.μ0 v).1
  have hXE' := isUnit_scaleFrame (fun v => (S.κ v)⁻¹) hκi S.XE hXE
  set bQ := Pi.basisFun K (Fin (Df.dQ Bs.μ0))
  set bE := Pi.basisFun K (Fin S.D)
  set bn := Pi.basisFun K (Fin n)
  set XE' := Formalism.DivisionValues.scaleFrame (fun v => (S.κ v)⁻¹) S.XE
  set vb := Ψ * S.ι Bs.μ0
  have hΨ0 : Matrix.mulVecLin Ψ ≠ 0 := by
    intro h
    have e : Ψ.mulVec (Pi.single ⟨0, hD⟩ 1) = Ψ.mulVec 0 := by
      rw [Matrix.mulVec_zero]; exact congrArg (fun f => f (Pi.single ⟨0, hD⟩ (1 : K))) h
    have := hΨ e
    have h1 := congrFun this ⟨0, hD⟩
    simp at h1
  have hpt : ∀ v, Formalism.HN.opNormAt bE XE' bn X' v (Matrix.mulVecLin Ψ) ≤
      Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) * Real.exp (-(g v) / 2) := by
    intro v
    refine Formalism.L2.Geo.ExtensionFiltration.opNormAt_le_of_points bE XE' bn X' hXE' _ v _
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) fun y => ?_
    obtain ⟨q, rfl⟩ := (hl1c.1 Bs.μ0).2 y
    have h1 : Ψ.mulVec ((S.ι Bs.μ0).mulVec q) = vb.mulVec q := Matrix.mulVec_mulVec _ _ _
    have h2 := Formalism.HN.PlaceOperatorNorms.normAt_map_le bQ (Df.XQ Bs.μ0) bn X' hXQ v (Matrix.mulVecLin vb) q
    have h3 := ip_point wf S hl1a hl1c hXE g hg v q
    simp only [Matrix.mulVecLin_apply] at h2 ⊢
    rw [h1]
    set nq := Formalism.HermitianLatticesTheory.normAt bQ (Df.XQ Bs.μ0) v q
    set ny := Formalism.HermitianLatticesTheory.normAt bE XE' v ((S.ι Bs.μ0).mulVec q)
    have hnq : 0 ≤ nq := Real.sqrt_nonneg _
    have hny : 0 ≤ ny := Real.sqrt_nonneg _
    have h4 : nq ≤ Real.exp (-(g v) / 2) * ny := by
      have he : Real.exp (-(g v) / 2) ^ 2 * Real.exp (g v) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add,
          show ((2 : ℕ) : ℝ) * (-(g v) / 2) + g v = 0 by push_cast; ring, Real.exp_zero]
      have h5 : nq ^ 2 ≤ (Real.exp (-(g v) / 2) * ny) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h3 (sq_nonneg (Real.exp (-(g v) / 2)))
        nlinarith
      exact (pow_le_pow_iff_left₀ hnq (mul_nonneg (Real.exp_pos _).le hny) two_ne_zero).mp h5
    have hop := norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
      ((X' v)⁻¹ * (LinearMap.toMatrix bQ bn (Matrix.mulVecLin vb)).map v.embedding * Df.XQ Bs.μ0 v)))
    calc Formalism.HermitianLatticesTheory.normAt bn X' v (vb.mulVec q)
        ≤ Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) * nq := h2
      _ ≤ Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) * (Real.exp (-(g v) / 2) * ny) :=
          mul_le_mul_of_nonneg_left h4 hop
      _ = _ := by ring
  have hlog : ∀ v, Real.log (Formalism.HN.opNormAt bE XE' bn X' v (Matrix.mulVecLin Ψ) ^ 2) ≤
      Real.log (Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) ^ 2) - g v := by
    intro v
    have hpos := Formalism.HN.PlaceOperatorNorms.opNormAt_pos bE XE' bn X' hXE' hX' v _ hΨ0
    have hle := hpt v
    have hvb : 0 < Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) := by
      by_contra h
      push Not at h
      have : Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) * Real.exp (-(g v) / 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le
      linarith
    have h2 : Formalism.HN.opNormAt bE XE' bn X' v (Matrix.mulVecLin Ψ) ^ 2 ≤
        (Formalism.HN.opNormAt bQ (Df.XQ Bs.μ0) bn X' v (Matrix.mulVecLin vb) * Real.exp (-(g v) / 2)) ^ 2 :=
      pow_le_pow_left₀ hpos.le hle 2
    have h3 := Real.log_le_log (by positivity) h2
    rw [mul_pow, Real.log_mul (by positivity) (by positivity), ← Real.exp_nat_mul, Real.log_exp] at h3
    push_cast at h3
    linarith
  unfold htMap
  have hn : (Formalism.HN.nPl K : ℝ) ≠ 0 := by
    have := Formalism.HN.twist_finrank_eq K
    have h0 : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    intro h; rw [h] at this; linarith
  have hmean : meanInf K g = (1 / (Formalism.HN.nPl K : ℝ)) * ∑ v, g v := by
    unfold meanInf
    rw [Formalism.HN.twist_finrank_eq K]
    field_simp
  rw [hmean, ← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hlog v) (by positivity)
end Formalism.L2.Indef.Tree
