-- Prove2me | solution 1 for UnitaryProducts.PaperProof.walk_log_interior_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:33.721158+00:00
-- url     : https://prove2.me/submissions/e15bd7c8-51ad-4f87-af88-fe9799871646

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
public import Theorems.hex_f3.hex_c1.Thm_UnitaryProducts_PaperProof_chord_quadratures
public import Theorems.hex_46.hex_54.Thm_UnitaryProducts_PaperProof_centered_resolvent_le
public import Theorems.hex_5c.hex_40.Thm_UnitaryProducts_PaperProof_centered_log_derivatives
public import Theorems.hex_3e.hex_38.Thm_UnitaryProducts_PaperProof_norm_sandwich_integral_le
public import Theorems.hex_77.hex_f9.Thm_UnitaryProducts_Prose_evol_sub_scalar_one
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_45.hex_6e.Thm_UnitaryProducts_norm_walkLogHessian_integral_le
public import Theorems.hex_c9.hex_10.Thm_UnitaryProducts_star_evol_mul_self
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
namespace UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem centered_bounds {H Hd V Vd Vdd : ℝ → 𝕄}
   {Hdd : 𝕄}
    {a b s w : ℝ}
   (hs : s ∈ Ioo a b)
   (hw : w < 2 * π)
   (hHs : ‖H s‖ ≤ w / 2)
    (hH : ∀ x ∈ Icc a b, (H x).IsHermitian)
   (hwindow : ∀ x ∈ Icc a b, ‖H x‖ < π)
    (he : ∀ x ∈ Icc a b, evol (H x) 1 = V x)
   (hHd : ∀ x ∈ Ioo a b, HasDerivAt H (Hd x) x)
    (hHdd : HasDerivAt Hd Hdd s)
   (hV : ContinuousOn V (Icc a b))
    (hVd : ContinuousOn Vd (Icc a b))
   (hVdd : ContinuousOn Vdd (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt V (Vd x) x)
   (hdd : ∀ x ∈ Ioo a b, HasDerivAt Vd (Vdd x) x) :
    ‖Hd s‖ ≤ walkLogSlope w * ‖Vd s‖ ∧
      ‖Hdd‖ ≤ walkLogSlope w * ‖Vdd s‖ + (Real.cos (w / 4))⁻¹ ^ 2 * ‖Vd s‖ ^ 2 := by
  -- The norm bound implies w ≥ 0; no separate nonnegativity hypothesis is needed.
  have hw0 : 0 ≤ w := by linarith [(norm_nonneg _).trans hHs]
  have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le⟩
  have hc0 : -1 < Real.cos (w / 2) := by
    simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ w / 2) le_rfl (by linarith : w / 2 < π)
  have hnormal (x : ℝ) (hx : x ∈ Icc a b) : IsStarNormal (V x) := by
    rw [← he x hx]
    refine ⟨?_⟩
    change star (evol (H x) 1) * evol (H x) 1 = evol (H x) 1 * star (evol (H x) 1)
    rw [star_evol_mul_self (hH x hx) 1,
      mul_eq_one_comm.mpr (star_evol_mul_self (hH x hx) 1)]
  letI := hnormal s hs'
  have hZ (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖walkLogResolvent (V s) u‖ ≤
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ := by
    rw [← he s hs']
    exact centered_resolvent_le (hH s hs') hw hHs hu
  -- The two differentiated integrals of (A.3) use the same resolvent.
  obtain ⟨hfirst, hsecond⟩ :=
    centered_log_derivatives hs hH hwindow he hHd hHdd hV hVd hVdd hd hdd
  -- Apply the common chord bound to each integral, then the exact quadratures.
  have hfirstBound := norm_sandwich_integral_le (walkLogResolvent (V s)) (Vd s)
    hw0 hw hZ
  rw [(chord_quadratures hw0 hw).1, mul_comm ‖Vd s‖] at hfirstBound
  have hsecondBound := norm_walkLogHessian_integral_le (V s) (Vd s) (Vdd s)
    hc0 (Real.cos_le_one _) hZ
  rw [(chord_quadratures hw0 hw).1, (chord_quadratures hw0 hw).2] at hsecondBound
  simp only [hfirst, hsecond, norm_smul, Complex.norm_I, one_mul]
  exact ⟨hfirstBound, hsecondBound⟩
end UnitaryProducts.PaperProof
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution
    {H Hd Hdd W Wd Wdd : ℝ → 𝕄}
   {w s c : ℝ}
   (hw : w < 2 * π)
   (hs : s ∈ Ioo (0 : ℝ) 1)
    (hH : ∀ x ∈ Icc (0 : ℝ) 1, (H x).IsHermitian)
   (hc : ContinuousOn H (Icc (0 : ℝ) 1))
    (hcenter : ‖H s - (c : ℂ) • 1‖ ≤ w / 2)
   (he : ∀ x ∈ Icc (0 : ℝ) 1, evol (H x) 1 = W x)
    (hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt H (Hd x) x)
   (hdd : HasDerivAt Hd (Hdd s) s)
    (hW : ContinuousOn W (Icc (0 : ℝ) 1))
   (hWd : ContinuousOn Wd (Icc (0 : ℝ) 1))
    (hWdd : ContinuousOn Wdd (Icc (0 : ℝ) 1))
   (hdW : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt W (Wd x) x)
    (hddW : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Wd (Wdd x) x) :
    ‖Hd s‖ ≤ walkLogSlope w * ‖Wd s‖ ∧
      ‖Hdd s‖ ≤ walkLogSlope w * ‖Wdd s‖ + (Real.cos (w/4))⁻¹^2*‖Wd s‖^2 := by
  let z : ℂ := Complex.exp (I*(c:ℂ))
  let G : ℝ → 𝕄 := fun x ↦ H x-(c:ℂ) • 1
  have hnorm (M : 𝕄) : ‖z • M‖=‖M‖ := by
    rw [norm_smul,show ‖z‖=1 from Complex.norm_exp_I_mul_ofReal c,one_mul]
  have hcont : ContinuousAt (fun x ↦ ‖G x‖) s :=
    (((hc s ⟨hs.1.le,hs.2.le⟩).continuousAt (Icc_mem_nhds hs.1 hs.2)).sub continuousAt_const).norm
  have hn : ∀ᶠ x in 𝓝 s, ‖G x‖<π :=
    hcont.eventually (gt_mem_nhds (hcenter.trans_lt (by linarith)))
  obtain ⟨a,b,_,habn,hab⟩ := exists_Icc_mem_subset_of_mem_nhds
    (Filter.inter_mem (isOpen_Ioo.mem_nhds hs) hn)
  have hsab : s ∈ Ioo a b := Icc_mem_nhds_iff.mp habn
  have hsub : Icc a b ⊆ Icc (0:ℝ) 1 := fun x hx ↦
    ⟨(hab hx).1.1.le,(hab hx).1.2.le⟩
  have hG : ∀ x ∈ Icc a b, (G x).IsHermitian := by
    exact fun x hx ↦ (hH x (hsub hx)).sub (by
      change star ((c:ℂ) • (1:𝕄))=(c:ℂ) • (1:𝕄)
      simp only [star_smul,star_one,Complex.star_def,Complex.conj_ofReal])
  have heG : ∀ x ∈ Icc a b, evol (G x) 1=z • W x := fun x hx ↦ by
    rw [evol_sub_scalar_one,he x (hsub hx)]
  have hb := centered_bounds (H:=G) (Hd:=Hd) (V:=fun x ↦ z • W x)
    (Vd:=fun x ↦ z • Wd x) (Vdd:=fun x ↦ z • Wdd x)
    hsab hw hcenter hG (fun x hx ↦ (hab hx).2) heG
    (fun x hx ↦ (hd x (hab ⟨hx.1.le,hx.2.le⟩).1).sub_const _) hdd
    ((hW.mono hsub).const_smul z) ((hWd.mono hsub).const_smul z)
    ((hWdd.mono hsub).const_smul z)
    (fun x hx ↦ (hdW x (hab ⟨hx.1.le,hx.2.le⟩).1).const_smul z)
    (fun x hx ↦ (hddW x (hab ⟨hx.1.le,hx.2.le⟩).1).const_smul z)
  simpa only [hnorm] using hb
end UnitaryProducts.PaperProof
