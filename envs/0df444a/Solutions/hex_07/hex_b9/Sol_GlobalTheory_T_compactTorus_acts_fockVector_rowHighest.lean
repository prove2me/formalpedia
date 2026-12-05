-- Prove2me | solution 1 for GlobalTheory.T.compactTorus_acts_fockVector_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:38:05.683477+00:00
-- url     : https://prove2.me/submissions/f90dc731-2cb4-4e04-a7c2-087f1b7e6421

import Mathlib
import Definitions.hex_23.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighest
import Definitions.hex_22.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RevPosRevPos
import Definitions.hex_8f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusActsFockVectorRowHighestStatement
import Theorems.hex_a2.hex_15.Thm_GlobalTheory_AdSpan_TorWt_bT_mem
import Theorems.hex_21.hex_a9.Thm_GlobalTheory_AdSpan_TorWt_bchar_bT
import Theorems.hex_6c.hex_a8.Thm_GlobalTheory_AdSpan_TorWt_conj_exp
import Theorems.hex_18.hex_43.Thm_GlobalTheory_AdSpan_TorWt_conj_exp_mul_exp
import Theorems.hex_92.hex_a1.Thm_GlobalTheory_AdSpan_TorWt_det_sgnM_ne
import Theorems.hex_9c.hex_97.Thm_GlobalTheory_AdSpan_TorWt_mat_bT
import Theorems.hex_71.hex_d4.Thm_GlobalTheory_AdSpan_TorWt_rho_add_smul
import Theorems.hex_8a.hex_39.Thm_GlobalTheory_AdSpan_TorWt_scalar_eq
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_0e.hex_df.Thm_GlobalTheory_T_adelicZakTheta_exists_unique
import Theorems.hex_d0.hex_49.Thm_GlobalTheory_T_exists_testFunction_of_fockVacuum_thetaFunction
import Theorems.hex_73.hex_10.Thm_GlobalTheory_T_fockPolynomialVector_laws
import Theorems.hex_c3.hex_b6.Thm_GlobalTheory_T_fockPolynomialVector_testTheta_zero_eq_thetaSeries
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_T_realPeriodMap_homeomorph_riemannForm_density
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_T_realPoints_classicalModel_realVectorSpace
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_T_thetaFunction_space_heisenberg_laws
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_thetaKernel_orthonormalFrame_inDomain_periodLinear
import Theorems.hex_20.hex_53.Thm_GlobalTheory_T_thetaKernel_testFunction_map_linear_injective_equivariant
import Theorems.hex_04.hex_33.Thm_GlobalTheory_T_thetaSeries_testFunction_holomorphic_weight
import Theorems.hex_11.hex_a0.Thm_GlobalTheory_T_weakWeilRep_carries_derivatives_vacua_fockVectors
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem mem_UH_tor (C : Ctx S T) {B : C.Bas} (hB : C.IsB B) (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) :
    B ρ * diagonal (fun a => cexp ((t a : ℂ) * I)) * (B ρ)⁻¹ ∈ Formalism.QuantumDeterminants.UH (gramAt D T ρ) := by
  set P := B ρ
  set d : Matrix (Fin T.rank) (Fin T.rank) ℂ := diagonal (fun a => cexp ((t a : ℂ) * I))
  set G := gramAt D T ρ
  have hP : Pᴴ * G * P = sgnM C.X := hB ρ
  have hdet : IsUnit P.det := by
    have h := congrArg Matrix.det hP
    rw [det_mul, det_mul] at h
    refine isUnit_iff_ne_zero.2 fun h0 => det_sgnM_ne C ?_
    rw [← h, h0, mul_zero]
  have hdd : dᴴ * sgnM C.X * d = sgnM C.X := by
    simp only [d, sgnM, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext a
    simp only [Pi.star_apply, RCLike.star_def]
    rw [mul_comm, ← mul_assoc, mul_comm _ (conj _), conj_exp_mul_exp, one_mul]
  show (P * d * P⁻¹)ᴴ * G * (P * d * P⁻¹) = G
  calc (P * d * P⁻¹)ᴴ * G * (P * d * P⁻¹) = (P⁻¹)ᴴ * (dᴴ * (Pᴴ * G * P) * d) * P⁻¹ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (P⁻¹)ᴴ * (Pᴴ * G * P) * P⁻¹ := by rw [hP, hdd]
    _ = (P * P⁻¹)ᴴ * G * (P * P⁻¹) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = G := by rw [mul_nonsing_inv _ hdet]; simp
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem compAt_torAt (C : Ctx S T) {B : C.Bas} (hB : C.IsB B) (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ)
    (τ : D.what₂.Tau) : compAt C.θ τ (mt T (torAt C.θ T B ρ t)) =
      if τ = ρ then B ρ * diagonal (fun a => cexp ((t a : ℂ) * I)) * (B ρ)⁻¹ else 1 := by
  have h := GlobalTheory.PointAtPlaceHom.atTau_spec C.inf T ρ (mem_UH_tor C hB ρ t)
  split_ifs with e
  · subst e
    exact h.2.1
  · exact h.2.2 τ e
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem detPow_torAt (C : Ctx S T) {B : C.Bas} (hB : C.IsB B) (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ)
    (m : D.what₂.Tau → ℤ) : detPow C.θ T m (torAt C.θ T B ρ t) = (∏ a, cexp ((t a : ℂ) * I)) ^ m ρ := by
  have hdet : IsUnit (B ρ).det := by
    have h := congrArg Matrix.det (hB ρ)
    rw [det_mul, det_mul] at h
    refine isUnit_iff_ne_zero.2 fun h0 => det_sgnM_ne C ?_
    rw [← h, h0, mul_zero]
  unfold detPow
  rw [Finset.prod_eq_single ρ (fun τ _ hτ => by rw [compAt_torAt C hB ρ t τ, if_neg hτ, det_one, _root_.one_zpow])
    (fun h => absurd (Finset.mem_univ _) h), compAt_torAt C hB ρ t ρ, if_pos rfl, det_mul, det_mul,
    det_diagonal, mul_comm, ← mul_assoc, ← det_mul, nonsing_inv_mul _ hdet, det_one, one_mul]
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem eq_zero_of_rho_finW_zero (C : Ctx S T) {F : WO S T → ℂ} (hF : C.IsTh F)
    (h0 : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, C.rho (finW S T y) F 0 = 0) : F = 0 := by
  obtain ⟨h0th, hlin, hfl⟩ := GlobalTheory.T.thetaFunction_space_heisenberg_laws D S T C
  have key := (hfl F hF).2.2.2.1
  have r0 : IsRealPt (0 : WO S T) := by
    ext i j
    simp
  have hv : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, F (-(ratW T S yᵀ - finW S T y)) = 0 := by
    intro y
    have e := key y 0 r0
    rw [h0 y, zero_sub] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨R, hRc, -, hadd, -, hR2, -, hfin, -⟩ := GlobalTheory.T.realPoints_classicalModel_realVectorSpace D S T C
  have hrat := (GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.2.2.2.2.2.2
  obtain ⟨B, hB⟩ := (GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).1
  have hdom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hd := (GlobalTheory.T.realPeriodMap_homeomorph_riemannForm_density D.host.E T.rank C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even _ hdom).2.2.2.1
  have hRe : ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, R (embR C.X y) = ratW T S yᵀ - finW S T y := by
    intro y
    obtain ⟨h1, h2, h3, -⟩ := hrat y
    have e : C.realPt (ratW T S yᵀ - finW S T y) = embR C.X y := by
      have := hadd (ratW T S yᵀ - finW S T y) (finW S T y)
      rw [sub_add_cancel, h1, hfin _ h2, add_zero] at this
      exact this.symm
    rw [← e, hR2 _ h3]
  have hG : (fun v => F (-(R v))) = fun _ => (0 : ℂ) := by
    refine hd.equalizer (hF.cont.comp (continuous_neg.comp hRc)) continuous_const (funext fun y => ?_)
    simp only [Function.comp_apply]
    rw [hRe y]
    exact hv y
  refine (hlin F 0 hF h0th).2 fun w hw => ?_
  have e := congrFun hG (-(C.realPt w))
  rw [map_neg, neg_neg, hR2 w hw] at e
  rw [e]
  rfl
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem fvec_Th_rmul (C : Ctx S T) {B B' : C.Bas} (hB : C.IsB B) (hB' : C.IsB B') {b : Frame C.X.Ψ T.rank}
    (hb : b ∈ Bor C.X.Ψ T.rank) (hx : C.xB B' = rmul (C.xB B) b)
    (c : C.X.Ψ → Fin C.q0 → ℕ) (c' : C.X.Ψ → Fin C.X.p0 → ℕ) (Q : MvPolynomial (FVar D T.rank S.rank) ℂ)
    (hQ : C.toH Q ∈ Harm.rowHighest ℂ c c') (φ : TF S.rank C.g) (hφ : SW.IsSB φ) :
    C.fvec B' (C.Th (C.xB B') φ) Q = bchar (wtOf C.X C.hr c c' S.rank) b • C.fvec B (C.Th (C.xB B) φ) Q := by
  obtain ⟨h0th, hlin, hfl⟩ := GlobalTheory.T.thetaFunction_space_heisenberg_laws D S T C
  have hdom := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.1
  have hdom' := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B' hB').2.1
  have hth : ∀ x ∈ C.X.dom, ∀ ψ : TF S.rank C.g, SW.IsSB ψ → C.IsTh (C.Th x ψ) :=
    fun x hx ψ hψ => (GlobalTheory.T.adelicZakTheta_exists_unique D S T C x hx ψ hψ).1.1
  have hhe : ∀ (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) (ψ : TF S.rank C.g), SW.IsSB ψ →
      SW.IsSB (heisG C.X C.bas y ψ) := fun y ψ h =>
    ((GlobalTheory.SW.heisG_laws D.host.E T.rank C.X C.g C.bas C.idx S.rank C.sympl C.even).2.2.2 y ψ h).1
  have hw := (GlobalTheory.T.thetaSeries_testFunction_holomorphic_weight D.host.E T.rank C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even c c')
  set la := bchar (wtOf C.X C.hr c c' S.rank) b
  have t1 : C.IsTh (C.fvec B' (C.Th (C.xB B') φ) Q) :=
    (GlobalTheory.T.fockPolynomialVector_laws D S T C B' hB' (fun _ => 1) _ (hth _ hdom' φ hφ) Q).1
  have t2 : C.IsTh (C.fvec B (C.Th (C.xB B) φ) Q) :=
    (GlobalTheory.T.fockPolynomialVector_laws D S T C B hB (fun _ => 1) _ (hth _ hdom φ hφ) Q).1
  have tG : C.IsTh (C.fvec B' (C.Th (C.xB B') φ) Q + (-la) • C.fvec B (C.Th (C.xB B) φ) Q) :=
    ((hlin _ _ t1 ((hfl _ t2).1 (-la))).1)

  have val : ∀ (B₀ : C.Bas), C.IsB B₀ → C.xB B₀ ∈ C.X.dom → ∀ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E,
      C.rho (finW S T y) (C.fvec B₀ (C.Th (C.xB B₀) φ) Q) 0 =
        thP C.X C.hr C.bas C.idx (heisG C.X C.bas (-y) φ) (C.toH Q) (C.xB B₀) := by
    intro B₀ hB₀ hd₀ y
    have e1 := (GlobalTheory.T.fockPolynomialVector_laws D S T C B₀ hB₀ (fun _ => 1) _ (hth _ hd₀ φ hφ) Q).2.2.2.2.2 (finW S T y)
      ((GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C).2.2.2.2.2.2.2 y).2.1
    rw [← e1, ((GlobalTheory.T.thetaKernel_testFunction_map_linear_injective_equivariant D S T C _ hd₀ φ hφ).2.2.1 y)]
    exact ((GlobalTheory.T.fockPolynomialVector_testTheta_zero_eq_thetaSeries D S T C).2 B₀ hB₀ _ (hhe (-y) φ hφ)).2 Q
  have hG := eq_zero_of_rho_finW_zero C tG fun y => by
    rw [rho_add_smul, Pi.add_apply, Pi.smul_apply, val B' hB' hdom' y, val B hB hdom y, hx,
      (hw _ (hhe (-y) φ hφ) _ hQ).2.1 _ hdom b hb, smul_eq_mul]
    ring
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hG
  exact hG
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem mvB_torAt (C : Ctx S T) {B : C.Bas} (hB : C.IsB B) (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) :
    C.mvB (torAt C.θ T B ρ t) B = fun τ => if τ = ρ then B ρ * diagonal (fun a => cexp ((t a : ℂ) * I)) else B τ := by
  have hdet : IsUnit (B ρ).det := by
    have h := congrArg Matrix.det (hB ρ)
    rw [det_mul, det_mul] at h
    refine isUnit_iff_ne_zero.2 fun h0 => det_sgnM_ne C ?_
    rw [← h, h0, mul_zero]
  funext τ
  simp only [Ctx.mvB, compAt_torAt C hB ρ t τ]
  split_ifs with e
  · subst e
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  · rw [Matrix.one_mul]
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
variable {D : D7} {S T : HSp D}
theorem xB_mvB_torAt (C : Ctx S T) {B : C.Bas} (hB : C.IsB B) (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) :
    C.xB (C.mvB (torAt C.θ T B ρ t) B) = rmul (C.xB B) (bT C ρ t) := by
  rw [mvB_torAt C hB ρ t]
  funext σ a c
  show conj ((if C.m.e.symm σ = ρ then B ρ * diagonal (fun a => cexp ((t a : ℂ) * I)) else B (C.m.e.symm σ)) a c) =
    (mat (C.xB B) σ * mat (bT C ρ t) σ) a c
  rw [mat_bT]
  by_cases e : σ = C.m.e ρ
  · subst e
    rw [if_pos (Equiv.symm_apply_apply _ _), if_pos rfl, mul_diagonal, mul_diagonal, map_mul, conj_exp]
    simp [mat, Ctx.xB]
  · have e' : C.m.e.symm σ ≠ ρ := fun h => e (by rw [← h, Equiv.apply_symm_apply])
    rw [if_neg e', if_neg e, Matrix.mul_one]
    rfl
end GlobalTheory.AdSpan.TorWt
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.TorWt
theorem torAt_fvec : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeak C.ψ S T om → ∀ B, C.IsB B → ∀ f, C.IsTh f → C.IsFock B f → ∀ (c : C.X.Ψ → Fin C.q0 → ℕ) (c' : C.X.Ψ → Fin C.X.p0 → ℕ) (Q : MvPolynomial (FVar D T.rank S.rank) ℂ), C.toH Q ∈ Harm.rowHighest ℂ c c' → ∀ (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) (m : D.what₂.Tau → ℤ), RealScal C om B (torAt C.θ T B ρ t) (detPow C.θ T m (torAt C.θ T B ρ t)) → torAt C.θ T B ρ t ∈ GinfC T ∧ om (1, torAt C.θ T B ρ t) (C.fvec B f Q) = cexp (((∑ a, ((m ρ - ThFr.wtOf C.X C.hr c c' S.rank (C.m.e ρ) a : ℤ) : ℝ) * t a : ℝ) : ℂ) * I) • C.fvec B f Q := by
  intro D S T C om hom B hB f hf hF c c' Q hQ ρ t m hz
  refine ⟨GlobalTheory.PointAtPlaceHom.atTau_mem T ρ _, ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := GlobalTheory.T.exists_testFunction_of_fockVacuum_thetaFunction D S T C B hB f hf hF
  have hB' : C.IsB (C.mvB (torAt C.θ T B ρ t) B) := (((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 B hB).2.2.2.2.2 _).1
  have hdom' := ((GlobalTheory.T.thetaKernel_orthonormalFrame_inDomain_periodLinear D S T C).2 _ hB').2.1
  have hth' : C.IsTh (C.Th (C.xB (C.mvB (torAt C.θ T B ρ t) B)) φ) := (GlobalTheory.T.adelicZakTheta_exists_unique D S T C _ hdom' φ hφ).1.1
  have e1 := ((GlobalTheory.T.weakWeilRep_carries_derivatives_vacua_fockVectors D S T C om hom 1 (torAt C.θ T B ρ t) _ hf).2 B hB).2 Q
  have h1 : (fun τ => compAt C.θ τ (mt S (1 : GA D S))) = fun _ => 1 :=
    funext fun τ => GlobalTheory.PointAtPlaceHom.infMat_one S (C.θ τ)
  rw [h1] at e1
  have e2 : om (1, torAt C.θ T B ρ t) (C.fvec B (C.Th (C.xB B) φ) Q) =
      C.fvec (C.mvB (torAt C.θ T B ρ t) B) (om (1, torAt C.θ T B ρ t) (C.Th (C.xB B) φ)) Q := e1
  rw [e2, hz φ hφ, (GlobalTheory.T.fockPolynomialVector_laws D S T C _ hB' (fun _ => 1) _ hth' Q).2.2.2.2.1,
    fvec_Th_rmul C hB hB' (bT_mem C ρ t) (xB_mvB_torAt C hB ρ t) c c' Q hQ φ hφ, smul_smul,
    detPow_torAt C hB ρ t m, bchar_bT, scalar_eq t (m ρ) (ThFr.wtOf C.X C.hr c c' S.rank (C.m.e ρ))]
end GlobalTheory.AdSpan.TorWt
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (S T : HSp D) (C : Ctx S T) (om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)), IsWeak C.ψ S T om → ∀ B, C.IsB B → ∀ f, C.IsTh f → C.IsFock B f → ∀ (c : C.X.Ψ → Fin C.q0 → ℕ) (c' : C.X.Ψ → Fin C.X.p0 → ℕ) (Q : MvPolynomial (FVar D T.rank S.rank) ℂ), C.toH Q ∈ Harm.rowHighest ℂ c c' → ∀ (ρ : D.what₂.Tau) (t : Fin T.rank → ℝ) (m : D.what₂.Tau → ℤ), RealScal C om B (torAt C.θ T B ρ t) (detPow C.θ T m (torAt C.θ T B ρ t)) → torAt C.θ T B ρ t ∈ GinfC T ∧ om (1, torAt C.θ T B ρ t) (C.fvec B f Q) = cexp (((∑ a, ((m ρ - ThFr.wtOf C.X C.hr c c' S.rank (C.m.e ρ) a : ℤ) : ℝ) * t a : ℝ) : ℂ) * I) • C.fvec B f Q := by
  first | exact @GlobalTheory.AdSpan.TorWt.torAt_fvec | exact GlobalTheory.AdSpan.TorWt.torAt_fvec | (intros; apply GlobalTheory.AdSpan.TorWt.torAt_fvec <;> assumption)
