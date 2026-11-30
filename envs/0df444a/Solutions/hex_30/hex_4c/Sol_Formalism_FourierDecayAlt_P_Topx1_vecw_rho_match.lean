-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_rho_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:32:09.165475+00:00
-- url     : https://prove2.me/submissions/07c83aa9-42d4-454c-b891-64d051a0bad5

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_65.hex_eb.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_for_u_prime_ok
import Theorems.hex_2d.hex_0d.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_prime_for_u_ok
import Theorems.hex_90.hex_42.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_xC_cpol
import Theorems.hex_20.hex_f1.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_sdec
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val


section
section PartBasic
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.Topx1
noncomputable section
section hs
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end hs
end
end Formalism.FourierDecayAlt.P.Topx1
end PartBasic
noncomputable section PartTypes
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
namespace Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section adj
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
end adj
section proj
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
end proj
section frames
end frames
section types
private theorem re_add_one_le_re_of_sDec_of_lt {n : ℕ} {a : Fin n → ℂ} (ha : Qr.SDec a) {x y : Fin n} (hxy : x < y) :
    (a y).re + 1 ≤ (a x).re := by
  obtain ⟨N, hN⟩ := ha x y hxy
  have h1 := congrArg Complex.re hN
  simp at h1
  have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith
private theorem eq_of_cpol_eq_of_sDec {n : ℕ} (a b : Fin n → ℂ) (ha : Qr.SDec a) (hb : Qr.SDec b)
    (h : ∀ w, Qr.cpol a w = Qr.cpol b w) : a = b := by
  have root : ∀ (c d : Fin n → ℂ), (∀ w, Qr.cpol c w = Qr.cpol d w) → ∀ i, ∃ j, d j = c i := by
    intro c d hcd i
    have h0 : Qr.cpol d (-c i) = 0 := by
      rw [← hcd]
      unfold Qr.cpol
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by ring)
    unfold Qr.cpol at h0
    obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp h0
    exact ⟨j, by linear_combination hj⟩
  have hba := root a b h
  have hab := root b a (fun w => (h w).symm)
  suffices H : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m → a i = b i from funext fun i => H _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    obtain ⟨j, hj⟩ := hba i
    obtain ⟨j', hj'⟩ := hab i
    have hij : i ≤ j := by
      by_contra hlt
      push_neg at hlt
      have hlt' : (j : ℕ) < i := hlt
      have e := ih j (by omega) j rfl
      have h1 := re_add_one_le_re_of_sDec_of_lt ha hlt
      rw [← hj, ← e] at h1
      linarith
    have hij' : i ≤ j' := by
      by_contra hlt
      push_neg at hlt
      have hlt' : (j' : ℕ) < i := hlt
      have e := ih j' (by omega) j' rfl
      have h1 := re_add_one_le_re_of_sDec_of_lt hb hlt
      rw [← hj', e] at h1
      linarith
    have le1 : (b j).re ≤ (b i).re := by
      rcases eq_or_lt_of_le hij with e | lt
      · rw [e]
      · have h1 := re_add_one_le_re_of_sDec_of_lt hb lt
        linarith
    rcases eq_or_lt_of_le hij' with e | lt
    · subst e
      exact hj'
    · exfalso
      have h1 := re_add_one_le_re_of_sDec_of_lt ha lt
      have h2 : (a i).re = (b j).re := by rw [hj]
      have h3 : (b i).re = (a j').re := by rw [hj']
      linarith
end types
end Formalism.FourierDecayAlt.P.Topx1
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.Topx1
end Formalism.FourierDecayAlt.P
end PartTypes
noncomputable section PartVec
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.Topx1
section group
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end group
section lie
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end lie
section cap
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end cap
section par
open Finset
end par
section final
open Finset
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end final
end Formalism.FourierDecayAlt.P.Topx1
end PartVec
end

set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {P : M.Par} (h : P.OK) (τ : M.Ty (parametersUForUPrime P)) (σ : M.Ty (parametersUPrimeForU P))
    (he : ∀ Y, M.xC (parametersUForUPrime P) τ Y = M.xC (parametersUPrimeForU P) σ Y) :
    ∀ i ∈ Icc 1 (P.k - 1), M.rho (parametersUForUPrime P) τ i = M.rho (parametersUPrimeForU P) σ i := by
  have e := eq_of_cpol_eq_of_sDec _ _ (vecw_sdec (parameters_u_for_u_prime_ok h) τ) (vecw_sdec (parameters_u_prime_for_u_ok h) σ)
    (fun w => (vecw_xC_cpol (parametersUForUPrime P) τ w).symm.trans ((he w).trans (vecw_xC_cpol (parametersUPrimeForU P) σ w)))
  intro i hi
  have hi' := Finset.mem_Icc.mp hi
  obtain ⟨j, rfl⟩ : ∃ j : Fin (P.k - 1), (j : ℕ) + 1 = i := ⟨⟨i - 1, by omega⟩, by show i - 1 + 1 = i; omega⟩
  have ej := congrFun e j
  simp only [vecwM] at ej
  exact_mod_cast ej
end Formalism.FourierDecayAlt.P.Topx1
