-- Prove2me | solution 1 for FiniteEnergyPlane.exists_normalFrame_of_hasExpAsymptoticsEnd
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T07:13:34.454191+00:00
-- url     : https://prove2.me/submissions/184cd829-1ba3-42d7-9ac0-aa7dce7cd727

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib
import Theorems.hex_6f.hex_49.Thm_FiniteEnergyPlane_contDiff_and_transverse_boundary_of_isDiskCurve
import Theorems.hex_6b.hex_64.Thm_FiniteEnergyPlane_exists_re_frame_fderiv_pos_of_expDecay
import Theorems.hex_3e.hex_b4.Thm_FiniteEnergyPlane_exists_jtilde_complex_frame_reeb
import Theorems.hex_fc.hex_4b.Thm_FiniteEnergyPlane_expDecayCInfty_prodMk
import Theorems.hex_9f.hex_19.Thm_FiniteEnergyPlane_expDecayCInfty_comp_sub
import Theorems.hex_81.hex_4a.Thm_FiniteEnergyPlane_expDecayCInfty_comp_cylEndAt_sub
import Theorems.hex_3a.hex_c7.Thm_FiniteEnergyPlane_expDecayCInfty_comp_left
import Theorems.hex_39.hex_27.Thm_FiniteEnergyPlane_expDecayCInfty_congr
import Theorems.hex_ea.hex_bd.Thm_FiniteEnergyPlane_expDecayCInfty_mono
import Theorems.hex_4b.hex_22.Thm_FiniteEnergyPlane_exists_contDiffOn_det_ne_zero_closedBall_diff
import Theorems.hex_55.hex_66.Thm_FiniteEnergyPlane_fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_dc.hex_a5.Thm_FiniteEnergyPlane_jtilde_smul_of_pos
import Theorems.hex_37.hex_c1.Thm_FiniteEnergyPlane_contDiffAt_aCoord_proj
import Theorems.hex_c9.hex_27.Thm_FiniteEnergyPlane_proj_mem_energySurface
import Theorems.hex_e1.hex_3f.Thm_FiniteEnergyPlane_ReebOrbit_contDiff_x



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff Real

namespace TUBF

/-- `ν ↦ (β ↦ β • ν)`. -/
noncomputable def S : (ℂ × ℂ) →L[ℝ] ℂ →L[ℝ] ℂ × ℂ :=
  (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ × ℂ) →L[ℝ] ℂ × ℂ).flip

lemma S_apply (ν : ℂ × ℂ) (β : ℂ) : S ν β = β • ν := rfl

lemma ne_zero_of_mem {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H) {x : V 1}
    (hx : x ∈ energySurface H) : x ≠ 0 := by
  rintro rfl
  have := hH.2.2 0 hx
  simp at this

lemma sc_pos (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

lemma exp_smul_proj (H : V 1 → ℝ) (y : V 1) : Real.exp (2 * aCoord H y) • proj H y = y := by
  have hr := sc_pos H y
  simp only [aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

lemma eq_zero_of_det (a b : ℂ) (τ ν : ℂ × ℂ) (hd : τ.1 * ν.2 - τ.2 * ν.1 ≠ 0)
    (h : a • τ + b • ν = 0) : a = 0 ∧ b = 0 := by
  have h1 : a * τ.1 + b * ν.1 = 0 := by simpa using congrArg Prod.fst h
  have h2 : a * τ.2 + b * ν.2 = 0 := by simpa using congrArg Prod.snd h
  constructor
  · have : a * (τ.1 * ν.2 - τ.2 * ν.1) = 0 := by linear_combination ν.2 * h1 - ν.1 * h2
    exact (mul_eq_zero.1 this).resolve_right hd
  · have : b * (τ.1 * ν.2 - τ.2 * ν.1) = 0 := by linear_combination τ.1 * h2 - τ.2 * h1
    exact (mul_eq_zero.1 this).resolve_right hd

lemma exists_smul_of_det (τ ν : ℂ × ℂ) (hτ : τ ≠ 0) (hd : τ.1 * ν.2 - τ.2 * ν.1 = 0) :
    ∃ β : ℂ, ν = β • τ := by
  by_cases h1 : τ.1 = 0
  · have h2 : τ.2 ≠ 0 := fun h => hτ (Prod.ext h1 h)
    have h3 : ν.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at hd
      exact (mul_eq_zero.1 hd).resolve_left h2
    exact ⟨ν.2 / τ.2, Prod.ext (by simp [h1, h3]) (by simp [h2])⟩
  · refine ⟨ν.1 / τ.1, Prod.ext (by simp [h1]) ?_⟩
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
    linear_combination hd

lemma ccw_contDiff : ContDiff ℝ ∞ (ccwLoop 1) := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold ccwLoop; fun_prop

lemma ccw_norm (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

lemma ccw_periodic : Function.Periodic (ccwLoop 1) 1 := fun t => by
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ) : ℂ) * Complex.I) =
    ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_periodic]

/-- The unit phase of the cylindrical coordinates, to the power `m`. -/
noncomputable def ph (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((m * (-(2 * π * t)) : ℝ) * Complex.I)

lemma ph_contDiff (m : ℤ) : ContDiff ℝ ∞ (ph m) := by
  have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  unfold ph
  exact ((hr.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (m * (-(2 * π * t)) : ℝ))).mul
    contDiff_const).cexp

lemma ph_periodic (m : ℤ) : Function.Periodic (ph m) 1 := fun t => by
  simp only [ph]
  rw [show ((m * (-(2 * π * (t + 1))) : ℝ) : ℂ) * Complex.I =
    ((m * (-(2 * π * t)) : ℝ) : ℂ) * Complex.I - m * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

lemma cyl_sub (w : ℂ) (s t : ℝ) : cylEndAt w s t - w =
    (Real.exp (-(2 * π * s)) : ℂ) * Complex.exp (((-(2 * π * t) : ℝ) : ℂ) * Complex.I) := by
  simp only [cylEndAt, cwLoop, add_sub_cancel_left]
  push_cast; ring_nf

lemma cyl_norm (w : ℂ) (s t : ℝ) : ‖cylEndAt w s t - w‖ = Real.exp (-(2 * π * s)) := by
  rw [cyl_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma cyl_phase (w : ℂ) (m : ℤ) (s t : ℝ) :
    ((cylEndAt w s t - w) / (‖cylEndAt w s t - w‖ : ℂ)) ^ m = ph m t := by
  rw [cyl_norm, cyl_sub, mul_div_cancel_left₀ _
    (by exact_mod_cast (Real.exp_pos _).ne'), ← Complex.exp_int_mul, ph]
  congr 1; push_cast; ring

/-- The frame at a puncture. -/
theorem frame_end (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (Φ : V 1 → (ℂ × ℂ) →L[ℝ] V 1) (hΦ : ContDiffOn ℝ ∞ Φ {y | y ≠ 0})
    (hinj : ∀ y : V 1, y ≠ 0 → Function.Injective (Φ y))
    (hΦx : ∀ x ∈ energySurface H, Φ x (1 / 2, 0) = x)
    (hΦR : ∀ x ∈ energySurface H, Φ x (Complex.I, 0) = reeb H x)
    (Q : ReebOrbit H) (w : ℂ) (u : ℂ → V 1) (d c₁ b : ℝ) (hb : 0 < b)
    (hA : ExpDecayCInfty (fun p : ℝ × ℝ => endA H u (cylEndAt w) p + Q.T * p.1 - d) b)
    (hW : ExpDecayCInfty (fun p : ℝ × ℝ =>
      endW H u (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b)
    (ν : ℂ → ℂ × ℂ) (m : ℤ) (g : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (hg : ContDiffOn ℝ ∞ g (ball w r))
    (hgw : g w ≠ 0)
    (hν : ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → ν z = (0, g z * ((z - w) / (‖z - w‖ : ℂ)) ^ m)) :
    ∃ (b' : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b' ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endA H u (cylEndAt w) p + Q.T * p.1 - d) b' ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => endW H u (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b' ∧
      ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
      ExpDecayCInfty (fun p : ℝ × ℝ => Real.exp (-(2 * (d - Q.T * p.1))) •
        (Real.exp (2 * aCoord H (u (cylEndAt w p.1 p.2))) •
          (Φ (proj H (u (cylEndAt w p.1 p.2)))).comp (S (ν (cylEndAt w p.1 p.2)))) - M p.2) b' ∧
      ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
        M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0 := by
  set b' := min b (2 * π) with hb'
  have hb'0 : 0 < b' := lt_min hb (by positivity)
  have hA' := expDecayCInfty_mono hA (min_le_left b (2 * π))
  have hW' := expDecayCInfty_mono hW (min_le_left b (2 * π))
  have hg' := expDecayCInfty_mono (expDecayCInfty_comp_cylEndAt_sub g w r hr hg)
    (min_le_right b (2 * π))
  have h0 : ExpDecayCInfty (fun _ : ℝ × ℝ => (0 : ℂ)) b' :=
    expDecayCInfty_comp_left (fun _ : ℝ => (0 : ℂ)) 1 one_pos contDiffOn_const rfl _ b' hb'0 hA'
  let G : ℝ × V 1 × ℂ × ℂ → ℂ →L[ℝ] V 1 := fun q =>
    Real.exp (2 * q.1) • (Φ q.2.1).comp (S (0, q.2.2.1 * q.2.2.2))
  let U : Set (ℝ × V 1 × ℂ × ℂ) := {q | q.2.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_fst.comp continuous_snd)
  have hG : ContDiffOn ℝ ∞ G U := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × V 1 × ℂ × ℂ => Φ q.2.1) U :=
      hΦ.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun q hq => hq
    have h2 : ContDiff ℝ ∞ (fun q : ℝ × V 1 × ℂ × ℂ => S ((0 : ℂ), q.2.2.1 * q.2.2.2)) :=
      S.contDiff.comp (contDiff_const.prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).mul
          (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).contDiffOn.smul
      (h1.clm_comp h2.contDiffOn)
  let x : ℝ → V 1 := fun t => Q.x (-(Q.T * t) + c₁)
  have hxS : ∀ t, x t ∈ energySurface H := fun t => Q.mem _
  let g0 : ℝ → ℝ × V 1 × ℂ × ℂ := fun t => (0, x t, g w, ph m t)
  have hg0 : ContDiff ℝ ∞ g0 := by
    have hx : ContDiff ℝ ∞ x := (ReebOrbit.contDiff_x H hH Q).comp (by fun_prop)
    exact contDiff_const.prodMk (hx.prodMk (contDiff_const.prodMk (ph_contDiff m)))
  have hxp : Function.Periodic x 1 := fun t => by
    show Q.x (-(Q.T * (t + 1)) + c₁) = Q.x (-(Q.T * t) + c₁)
    rw [← Q.periodic]; congr 1; ring
  have hg0p : Function.Periodic g0 1 := fun t => by
    simp only [g0, hxp t, ph_periodic m t]
  have hg0U : ∀ t, g0 t ∈ U := fun t => ne_zero_of_mem hH (hxS t)
  let f : ℝ × ℝ → ℝ × V 1 × ℂ × ℂ := fun p => (endA H u (cylEndAt w) p + Q.T * p.1 - d,
    endW H u (cylEndAt w) p, g (cylEndAt w p.1 p.2), ph m p.2)
  have hf : ExpDecayCInfty (fun p : ℝ × ℝ => f p - g0 p.2) b' := by
    have h := expDecayCInfty_prodMk hA' (expDecayCInfty_prodMk hW' (expDecayCInfty_prodMk hg' h0))
    refine expDecayCInfty_congr (s₀ := 0) h fun s _ t => ?_
    simp only [f, g0, x, Prod.mk_sub_mk, sub_zero, sub_self]
  have hmain := expDecayCInfty_comp_sub G U hU hG b' hb'0 g0 hg0 hg0p hg0U f hf
  refine ⟨b', fun t => G (g0 t), hb'0, hA', hW', hG.comp_contDiff hg0 hg0U,
    fun t => by simp only [hg0p t], ?_, ?_⟩
  · refine expDecayCInfty_congr (s₀ := -Real.log r / (2 * π)) hmain fun s hs t => ?_
    have hlt : ‖cylEndAt w s t - w‖ < r := by
      rw [cyl_norm, ← Real.lt_log_iff_exp_lt hr]
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hs
      linarith
    have hpos : 0 < ‖cylEndAt w s t - w‖ := by rw [cyl_norm]; exact Real.exp_pos _
    simp only [f, G, endA, endW]
    rw [hν _ hpos hlt, cyl_phase, smul_smul, ← Real.exp_add]
    congr 3; ring
  · intro t p q β h
    have hMt : G (g0 t) β = Φ (x t) (β • ((0 : ℂ), g w * ph m t)) := by
      simp [G, g0, S_apply]
    have h' : Φ (x t) (p • ((1 / 2 : ℂ), (0 : ℂ)) + q • (Complex.I, (0 : ℂ)) +
        β • ((0 : ℂ), g w * ph m t)) = Φ (x t) 0 := by
      rw [map_add, map_add, map_smul, map_smul, hΦx _ (hxS t), hΦR _ (hxS t), ← hMt, map_zero]
      exact h
    have h2 := hinj _ (ne_zero_of_mem hH (hxS t)) h'
    have e1 := congrArg Prod.fst h2
    have e2 := congrArg Prod.snd h2
    have er := congrArg Complex.re e1
    have ei := congrArg Complex.im e1
    simp at er ei e2
    have hph : ph m t ≠ 0 := Complex.exp_ne_zero _
    exact ⟨er, ei, by tauto⟩

end TUBF

open TUBF in
theorem exists_normalFrame_of_hasExpAsymptoticsEnd_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      Function.Injective (fderivWithin ℝ u₀ (closedBall 0 1) z))
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (N : ℂ → ℂ →L[ℝ] V 1) (c v : ℝ → ℂ),
      ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v ∧ Function.Periodic c 1 ∧ Function.Periodic v 1 ∧
      (∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
        N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t)) ∧
      ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
        ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
        ExpDecayCInfty (fun p : ℝ × ℝ =>
          Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
        ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
          M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0 := by
  obtain ⟨hΓ, hus, hu0, hhol, -, c, hc⟩ := id hu₀
  obtain ⟨heC, -, -, -, -⟩ := id he
  obtain ⟨hAC, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  obtain ⟨Φ, Ψ, hΦ, hΨ, hΨΦ, hΦΨ, hΦJ, hfr⟩ := exists_jtilde_complex_frame_reeb H hH J hJ
  set D : Set ℂ := closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ) with hD
  have hΓo : IsOpen (Γ₀ : Set ℂ)ᶜ := Γ₀.finite_toSet.isClosed.isOpen_compl
  have hmem : ∀ t, ccwLoop 1 t ∈ D := fun t =>
    ⟨by rw [mem_closedBall_zero_iff, ccw_norm], fun h => by
      have := hΓ h; rw [mem_ball_zero_iff, ccw_norm] at this; exact lt_irrefl _ this⟩
  obtain ⟨hcs, hcp, hbd⟩ := contDiff_and_transverse_boundary_of_isDiskCurve H hH e ρ he z₀ hz₀ J hJ
    Γ₀ u₀ hu₀ (fun t => himm _ (hmem t)) c hc
  have hCx := fderivWithin_I_mul_eq_of_isJHolomorphicOn_diff (Jtilde H J) Γ₀ u₀
    (hus.of_le (by simp))
    (fun z hz => hAC.2.1.continuousOn.continuousAt (hAC.1.mem_nhds (hu0 z hz)))
    (fun z hz => hAC.2.2 _ (hu0 z hz)) hhol
  set T : ℂ → ℂ →L[ℝ] V 1 := fun z => fderivWithin ℝ u₀ (closedBall 0 1) z with hT
  have huD : UniqueDiffOn ℝ D := by
    rw [hD, diff_eq]
    exact (uniqueDiffOn_convex (convex_closedBall _ _)
      (by rw [interior_closedBall _ one_ne_zero]; exact ⟨0, by simp⟩)).inter hΓo
  have hTs : ContDiffOn ℝ ∞ T D := by
    refine (hus.fderivWithin huD (m := ∞) (by simp)).congr fun z hz => ?_
    show fderivWithin ℝ u₀ (closedBall 0 1) z = fderivWithin ℝ u₀ D z
    rw [hD, diff_eq, fderivWithin_inter (hΓo.mem_nhds hz.2)]
  set a : ℂ → ℝ := fun z => aCoord H (u₀ z) with ha
  set W : ℂ → V 1 := fun z => proj H (u₀ z) with hW
  have has : ContDiffOn ℝ ∞ a D := fun z hz =>
    (contDiffAt_aCoord_proj H hH _ (hu0 z hz)).1.comp_contDiffWithinAt z (hus z hz)
  have hWs : ContDiffOn ℝ ∞ W D := fun z hz =>
    (contDiffAt_aCoord_proj H hH _ (hu0 z hz)).2.comp_contDiffWithinAt z (hus z hz)
  have hWS : ∀ z ∈ D, W z ∈ energySurface H := fun z hz =>
    proj_mem_energySurface H hH _ (hu0 z hz)
  have hW0 : ∀ z ∈ D, W z ≠ 0 := fun z hz => ne_zero_of_mem hH (hWS z hz)
  have hΦW : ContDiffOn ℝ ∞ (fun z => Φ (W z)) D := hΦ.comp hWs hW0
  have hΨW : ContDiffOn ℝ ∞ (fun z => Ψ (W z)) D := hΨ.comp hWs hW0
  have hAs : ContDiffOn ℝ ∞ (fun z => Real.exp (-(2 * a z))) D :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul has).neg
  have hEs : ContDiffOn ℝ ∞ (fun z => Real.exp (2 * a z)) D :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul has)
  have hAE : ∀ z, Real.exp (2 * a z) * Real.exp (-(2 * a z)) = 1 := fun z => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  set τ : ℂ → ℂ × ℂ := fun z => Ψ (W z) (Real.exp (-(2 * a z)) • T z 1) with hτ
  have hτs : ContDiffOn ℝ ∞ τ D := hΨW.clm_apply (hAs.smul (hTs.clm_apply contDiffOn_const))
  have hJW : ∀ z ∈ D, Jtilde H J (u₀ z) = Jtilde H J (W z) := fun z _ => by
    have h := jtilde_smul_of_pos H hH J (W z) (Real.exp_pos (2 * a z))
    rwa [show Real.exp (2 * a z) • W z = u₀ z from exp_smul_proj H _] at h
  have hTΦ : ∀ z ∈ D, ∀ β : ℂ, Real.exp (-(2 * a z)) • T z β = Φ (W z) (β • τ z) := by
    intro z hz β
    have h1 : Φ (W z) (τ z) = Real.exp (-(2 * a z)) • T z 1 := hΦΨ _ (hW0 z hz) _
    have h2 : T z Complex.I = Jtilde H J (W z) (T z 1) := by
      have := hCx z hz 1
      rw [mul_one, hJW z hz] at this; exact this
    have h3 : T z β = β.re • T z 1 + β.im • T z Complex.I := by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1
      conv_lhs => rw [← Complex.re_add_im β]
      simp
    have h4 : β • τ z = β.re • τ z + β.im • (Complex.I • τ z) := by
      conv_lhs => rw [← Complex.re_add_im β, add_smul, mul_smul]
      simp only [Complex.coe_smul]
    rw [h4, map_add, map_smul (Φ (W z)) β.re, map_smul (Φ (W z)) β.im, hΦJ _ (hW0 z hz), h1, h3, h2,
      map_smul, smul_add, smul_comm (Real.exp _) β.re, smul_comm (Real.exp _) β.im]
  have hτ0 : ∀ z ∈ D, τ z ≠ 0 := by
    intro z hz h
    have h1 := hTΦ z hz 1
    rw [h, smul_zero, map_zero, smul_eq_zero] at h1
    have h2 := himm z hz ((h1.resolve_left (Real.exp_pos _).ne').trans (map_zero (T z)).symm)
    exact one_ne_zero h2
  -- the sign at the punctures
  have hsgn : ∀ w ∈ Γ₀, ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
      0 < ((z - w) * (τ z).1).re := by
    intro w hw
    obtain ⟨Q, b, hb, d, c₁, hA, hWd⟩ := hend₀ w hw
    have hnh : ball (0 : ℂ) 1 ∩ ((Γ₀ : Set ℂ) \ {w})ᶜ ∈ 𝓝 w :=
      (isOpen_ball.inter (Γ₀.finite_toSet.subset diff_subset).isClosed.isOpen_compl).mem_nhds
        ⟨hΓ hw, by simp⟩
    obtain ⟨r₁, hr₁, hsub⟩ := Metric.mem_nhds_iff.1 hnh
    have hzD : ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r₁ → z ∈ ball (0 : ℂ) 1 ∧ z ∈ D := by
      intro z h1 h2
      obtain ⟨h3, h4⟩ := hsub (by rwa [mem_ball, dist_eq_norm] : z ∈ ball w r₁)
      exact ⟨h3, ball_subset_closedBall h3, fun h5 =>
        h4 ⟨h5, fun h6 => by rw [mem_singleton_iff.1 h6] at h1; simp at h1⟩⟩
    have hfd : ∀ z : ℂ, z ∈ ball (0 : ℂ) 1 → T z = fderiv ℝ u₀ z := fun z hz =>
      fderivWithin_of_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    obtain ⟨r, hr, h⟩ := exists_re_frame_fderiv_pos_of_expDecay H hH u₀ w r₁ hr₁
      (fun z h1 h2 => by
        obtain ⟨h3, h4⟩ := hzD z h1 h2
        refine ⟨((hus z h4).contDiffAt ?_).differentiableAt (by simp), hu0 z h4⟩
        rw [hD, diff_eq]
        exact inter_mem (mem_of_superset (isOpen_ball.mem_nhds h3) ball_subset_closedBall)
          (hΓo.mem_nhds h4.2))
      Q.T d b Q.T_pos hb (fun t => Q.x (-1 * Q.T * t + c₁))
      (by
        refine expDecayCInfty_congr (s₀ := 0) hA fun s _ t => ?_
        simp only []; ring)
      hWd Ψ (hΨ.continuousOn.mono fun x hx => ne_zero_of_mem hH hx)
      (fun x hx => by rw [(hfr x hx).1])
    refine ⟨min r r₁, lt_min hr hr₁, fun z h1 h2 => ?_⟩
    obtain ⟨h3, h4⟩ := hzD z h1 (h2.trans_le (min_le_right _ _))
    have h5 := h z h1 (h2.trans_le (min_le_left _ _))
    have h6 : Ψ (W z) (Real.exp (-(2 * a z)) • T z (z - w)) = (z - w) • τ z := by
      rw [hTΦ z h4, hΨΦ _ (hW0 z h4)]
    rw [hfd z h3] at h6
    have h7 := congrArg (fun q : ℂ × ℂ => q.1.re) h6
    simp only [Prod.smul_fst, smul_eq_mul] at h7
    rw [← h7]; exact h5
  -- the boundary values
  set v : ℝ → ℂ := fun t => Complex.I * deriv c t with hv
  have hc's : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hcs).2
  have hvs : ContDiff ℝ ∞ v := contDiff_const.mul hc's
  have hc'p : Function.Periodic (deriv c) 1 := fun t => by
    rw [← deriv_comp_add_const]; congr 1; exact funext hcp
  have hvp : Function.Periodic v 1 := fun t => by simp only [hv, hc'p t]
  set vf : ℝ → ℂ × ℂ := fun t => Ψ (W (ccwLoop 1 t))
    (Real.exp (-(2 * a (ccwLoop 1 t))) • fderiv ℝ e (c t) (v t)) with hvf
  have hvfs : ContDiff ℝ ∞ vf := by
    have h1 : ContDiff ℝ ∞ (fun t => fderiv ℝ e (c t)) :=
      (heC.fderiv_right (m := ∞) (by simp)).comp hcs
    exact (hΨW.comp_contDiff ccw_contDiff hmem).clm_apply
      ((hAs.comp_contDiff ccw_contDiff hmem).smul (h1.clm_apply hvs))
  have hvfp : Function.Periodic vf 1 := fun t => by
    simp only [hvf, ccw_periodic t, hcp t, hvp t]
  have hdet : ∀ t : ℝ, (τ (ccwLoop 1 t)).1 * (vf t).2 - (τ (ccwLoop 1 t)).2 * (vf t).1 ≠ 0 := by
    intro t h
    obtain ⟨β, hβ⟩ := exists_smul_of_det _ _ (hτ0 _ (hmem t)) h
    have h1 := hTΦ _ (hmem t) β
    rw [← hβ, hΦΨ _ (hW0 _ (hmem t))] at h1
    exact (hbd t).2 ⟨β, smul_right_injective _ (Real.exp_pos _).ne' h1⟩
  obtain ⟨ν, hνs, hνd, hνb, hνe⟩ := exists_contDiffOn_det_ne_zero_closedBall_diff Γ₀ hΓ hΓ₀ τ hτs
    hτ0 hsgn vf hvfs hvfp hdet
  refine ⟨fun z => Real.exp (2 * a z) • (Φ (W z)).comp (S (ν z)), c, v,
    hEs.smul (hΦW.clm_comp (S.contDiff.comp_contDiffOn hνs)), ?_, hcs, hvs, hcp, hvp, ?_, ?_⟩
  · intro z hz α β h
    have h1 : T z α = Real.exp (2 * a z) • Φ (W z) (α • τ z) := by
      rw [← hTΦ z hz, smul_smul, hAE, one_smul]
    have h2 : Real.exp (2 * a z) • Φ (W z) (α • τ z + β • ν z) = 0 := by
      rw [map_add, smul_add, ← h1]; exact h
    have h3 := (smul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
    have h4 := hΨΦ _ (hW0 z hz) (α • τ z + β • ν z)
    rw [h3, map_zero] at h4
    exact eq_zero_of_det _ _ _ _ (hνd z hz) h4.symm
  · intro t
    refine ⟨(hc.1 t).1, (hc.1 t).2, ?_⟩
    show Real.exp (2 * a (ccwLoop 1 t)) • Φ (W (ccwLoop 1 t)) ((1 : ℂ) • ν (ccwLoop 1 t)) = _
    rw [one_smul, hνb t, hΦΨ _ (hW0 _ (hmem t)), smul_smul, hAE, one_smul]
  · intro w hw
    obtain ⟨Q, b, hb, d, c₁, hA, hWd⟩ := hend₀ w hw
    obtain ⟨m, g, r, hr, hg, hgw, hνw⟩ := hνe w hw
    obtain ⟨b', M, h⟩ := frame_end H hH Φ hΦ
      (fun y hy p q hpq => by rw [← hΨΦ y hy p, ← hΨΦ y hy q, hpq])
      (fun x hx => by rw [← (hfr x hx).1, hΦΨ _ (ne_zero_of_mem hH hx)])
      (fun x hx => by rw [← (hfr x hx).2, hΦΨ _ (ne_zero_of_mem hH hx)])
      Q w u₀ d c₁ b hb
      (by
        refine expDecayCInfty_congr (s₀ := 0) hA fun s _ t => ?_
        simp only []; ring)
      (by
        refine expDecayCInfty_congr (s₀ := 0) hWd fun s _ t => ?_
        simp only [neg_mul, one_mul])
      ν m g r hr hg hgw hνw
    exact ⟨Q, d, c₁, b', M, h⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J : V 1 → V 1 →L[ℝ] V 1)
    (hJ : IsCompatibleXiStructure H J) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H J e z₀ (ball 0 ρ) Γ₀ u₀)
    (himm : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      Function.Injective (fderivWithin ℝ u₀ (closedBall 0 1) z))
    (hend₀ : ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (b : ℝ), 0 < b ∧
      HasExpAsymptoticsEnd H u₀ (cylEndAt w) Q (-1) b) :
    ∃ (N : ℂ → ℂ →L[ℝ] V 1) (c v : ℝ → ℂ),
      ContDiffOn ℝ ∞ N (closedBall 0 1 \ (Γ₀ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ∀ a b : ℂ,
        fderivWithin ℝ u₀ (closedBall 0 1) z a + N z b = 0 → a = 0 ∧ b = 0) ∧
      ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ v ∧ Function.Periodic c 1 ∧ Function.Periodic v 1 ∧
      (∀ t : ℝ, c t ∈ ball (0 : ℂ) ρ ∧ u₀ (ccwLoop 1 t) = e (c t) ∧
        N (ccwLoop 1 t) 1 = fderiv ℝ e (c t) (v t)) ∧
      ∀ w ∈ Γ₀, ∃ (Q : ReebOrbit H) (d c₁ b : ℝ) (M : ℝ → ℂ →L[ℝ] V 1), 0 < b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endA H u₀ (cylEndAt w) p + Q.T * p.1 - d) b ∧
        ExpDecayCInfty (fun p : ℝ × ℝ => endW H u₀ (cylEndAt w) p - Q.x (-(Q.T * p.2) + c₁)) b ∧
        ContDiff ℝ ∞ M ∧ Function.Periodic M 1 ∧
        ExpDecayCInfty (fun p : ℝ × ℝ =>
          Real.exp (-(2 * (d - Q.T * p.1))) • N (cylEndAt w p.1 p.2) - M p.2) b ∧
        ∀ (t p q : ℝ) (β : ℂ), p • Q.x (-(Q.T * t) + c₁) + q • reeb H (Q.x (-(Q.T * t) + c₁)) +
          M t β = 0 → p = 0 ∧ q = 0 ∧ β = 0 :=
  exists_normalFrame_of_hasExpAsymptoticsEnd_aux H hH e ρ he z₀ hz₀ J hJ Γ₀ u₀ hΓ₀ hu₀ himm hend₀
