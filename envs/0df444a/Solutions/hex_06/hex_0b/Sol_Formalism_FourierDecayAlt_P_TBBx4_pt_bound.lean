-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx4.pt_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:34:03.669653+00:00
-- url     : https://prove2.me/submissions/34496ae0-9db0-4745-95ac-32ae76f3ee4f

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Theorems.hex_23.hex_72.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_zero_of
import Theorems.hex_66.hex_39.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_nonneg
import Theorems.hex_51.hex_48.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_Ew_top
import Theorems.hex_0c.hex_ce.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_cs_bound
import Theorems.hex_fb.hex_af.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_hsVec_smul
import Theorems.hex_22.hex_08.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_hsVec_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx4
open MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB
open scoped ENNReal ComplexConjugate
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
namespace Formalism.FourierDecayAlt.P.TBBx4
theorem _root_.solution (p : KB.Pl P Wp Wq) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) {n : ℕ}
    (fi : Fin n → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (co : Fin n → ℂ) (a : ℕ) (γ : C.LPt)
    (hexp : D.IsLocPt γ (P.r + 1) → 0 < Gp p γ →
      ((D.ptMatN γ (P.r + 1)).det ^ a) • p.V f γ = ∑ i, co i • p.V (fi i) γ) :
    ‖(D.ptMatN γ (P.r + 1)).det‖ ^ (2 * a) * Ew p (fun _ => 1) f (P.r + 1) [] γ ≤
      (∑ i, ‖co i‖) * ∑ i, ‖co i‖ * Ew p (fun _ => 1) (fi i) (P.r + 1) [] γ := by
  have hS : 0 ≤ ∑ i, ‖co i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  by_cases hγ : D.IsLocPt γ (P.r + 1) ∧ 0 < Gp p γ
  · obtain ⟨hl, hG⟩ := hγ
    simp only [TBBx2.Tri.Ew_top p _ hl]
    set nn := Real.sqrt (nPt P.k P.r (TTp p) γ) * Real.sqrt (nPt P.k P.r (TTp p) γ)
    have hn : 0 ≤ nn := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    set d := (D.ptMatN γ (P.r + 1)).det
    set x : Fin n → ℝ := fun i => ‖B.hsVec (p.V (fi i) γ)‖
    have htri : ‖d‖ ^ a * ‖B.hsVec (p.V f γ)‖ ≤ ∑ i, ‖co i‖ * x i := by
      have e : B.hsVec ((d ^ a) • p.V f γ) = ∑ i, co i • B.hsVec (p.V (fi i) γ) := by
        rw [hexp hl hG, TBBx2.Tri.hsVec_sum]
        exact Finset.sum_congr rfl fun i _ => TBBx2.Tri.hsVec_smul _ _
      have e2 : ‖B.hsVec ((d ^ a) • p.V f γ)‖ = ‖d‖ ^ a * ‖B.hsVec (p.V f γ)‖ := by
        rw [TBBx2.Tri.hsVec_smul, norm_smul, norm_pow]
      rw [← e2, e]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun i _ => norm_smul _ _
    have hsq : (‖d‖ ^ a * ‖B.hsVec (p.V f γ)‖) ^ 2 ≤ (∑ i, ‖co i‖ * x i) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htri 2
    have hcs := TBBx2.Tri.cs_bound (fun i => ‖co i‖) x (fun i => norm_nonneg _)
    have e3 : ‖d‖ ^ (2 * a) * (nn * ‖B.hsVec (p.V f γ)‖ ^ 2) = nn * (‖d‖ ^ a * ‖B.hsVec (p.V f γ)‖) ^ 2 := by
      rw [mul_comm 2 a, pow_mul]
      ring
    have e4 : (∑ i, ‖co i‖) * ∑ i, ‖co i‖ * (nn * x i ^ 2) =
        nn * ((∑ i, ‖co i‖) * ∑ i, ‖co i‖ * x i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_left (hsq.trans hcs) hn
  · rw [ew_zero_of p f hγ, mul_zero]
    exact mul_nonneg hS (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (ew_nonneg p _ _))
end Formalism.FourierDecayAlt.P.TBBx4
