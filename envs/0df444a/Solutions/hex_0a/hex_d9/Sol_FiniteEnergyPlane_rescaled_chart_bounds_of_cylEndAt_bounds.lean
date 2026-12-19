-- Prove2me | solution 1 for FiniteEnergyPlane.rescaled_chart_bounds_of_cylEndAt_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-18T19:59:56.491519+00:00
-- url     : https://prove2.me/submissions/e4e954a9-475a-4ebc-9d5a-479a41930eec

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Theorems.hex_5f.hex_bb.Thm_DbarRegularity_exists_bound_iteratedFDeriv_prodMk_of_isCompact
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds



/-! # B c3d280b4 / HC, layer A: plumbing. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBC

lemma scaleToS_pos' (H : V 1 → ℝ) (y : V 1) : 0 < scaleToS H y := by
  unfold scaleToS; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact one_pos

/-- `y = e^{2a} x` for `(a, x) = symplCoord H y`, for every `y`. -/
lemma exp_smul_symplCoord (H : V 1 → ℝ) (y : V 1) :
    Real.exp (2 * (symplCoord H y).1) • (symplCoord H y).2 = y := by
  have hr := scaleToS_pos' H y
  simp only [symplCoord, aCoord, proj]
  rw [show 2 * (-Real.log (scaleToS H y) / 2) = -Real.log (scaleToS H y) by ring,
    Real.exp_neg, Real.exp_log hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- Faà di Bruno bound on open sets, in terms of global iterated derivatives. -/
lemma fdb {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {X : E → F} {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f V) (hX : ContDiffOn ℝ ∞ X U) (hmaps : MapsTo X U V) {q : E}
    (hq : q ∈ U) {k : ℕ} {C D : ℝ} (hC : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f (X q)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i X q‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => f (X y)) q‖ ≤ k ! * C * D ^ k := by
  have key := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := k) (N := ∞) hf hX
    (by exact_mod_cast le_top) hV.uniqueDiffOn hU.uniqueDiffOn hmaps hq (C := C) (D := D)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i hV (hmaps hq)]; exact hC i hi)
    (fun i hi1 hi => by rw [iteratedFDerivWithin_of_isOpen i hU hq]; exact hD i hi1 hi)
  rwa [iteratedFDerivWithin_of_isOpen k hU hq] at key

/-- If `f (x + v) = f x + w` near nothing special, the positive-order derivatives are
`v`-invariant. -/
lemma iteratedFDeriv_succ_add_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {v : E} {w : F}
    (h : ∀ x, f (x + v) = f x + w) {x : E} (hf : ContDiffAt ℝ ∞ f x) (i : ℕ) :
    iteratedFDeriv ℝ (i + 1) f (x + v) = iteratedFDeriv ℝ (i + 1) f x := by
  rw [← iteratedFDeriv_comp_add_right, show (fun z => f (z + v)) = f + fun _ => w from
    funext fun z => h z, iteratedFDeriv_add_apply (hf.of_le (by exact_mod_cast le_top))
    contDiffAt_const, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero]

/-- A function continuous on `Icc a b × ℝ × closedBall 0 r`, `1`-periodic in the middle variable,
is bounded there. -/
lemma exists_bound_periodic {X : Type*} [NormedAddCommGroup X] (g : ℝ × ℝ × ℂ → X)
    (a b r : ℝ) (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 1 ×ˢ closedBall 0 r))
    (hper : ∀ s t z, g (s, t + 1, z) = g (s, t, z)) :
    ∃ K, ∀ s ∈ Icc a b, ∀ t : ℝ, ∀ z ∈ closedBall (0 : ℂ) r, ‖g (s, t, z)‖ ≤ K := by
  have hK : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) r) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨K, hK⟩ := (hK.image_of_continuousOn (hg.norm)).bddAbove
  refine ⟨K, fun s hs t z hz => ?_⟩
  have hp : Function.Periodic (fun t => g (s, t, z)) 1 := fun t => hper s t z
  obtain ⟨y, hy, hyt⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [show g (s, t, z) = g (s, y, z) from hyt]
  exact hK ⟨(s, y, z), ⟨hs, Ico_subset_Icc_self hy, hz⟩, rfl⟩

end KBC

end

end FiniteEnergyPlane

/-! # CV, layer A: the transition map from rescaled disk to cylindrical coordinates. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBV

lemma cyl_exp (w₀ ζ : ℂ) :
    cylEndAt w₀ ζ.re ζ.im = w₀ + Complex.exp (-(2 * π : ℂ) * ζ) := by
  simp only [cylEndAt, cwLoop]
  congr 1
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  conv_rhs => rw [← Complex.re_add_im ζ]
  push_cast
  ring

/-- The parametrized transition map `(λ, q) ↦ (-Re log(1 + λ q₁)/2π, -Im log(1 + λ q₁)/2π, q₂)`. -/
def Jf (p : ℂ × (ℂ × ℂ)) : ℝ × ℝ × ℂ :=
  (-(2 * π)⁻¹ * (Complex.log (1 + p.1 * p.2.1)).re,
    -(2 * π)⁻¹ * (Complex.log (1 + p.1 * p.2.1)).im, p.2.2)

def UJ : Set (ℂ × (ℂ × ℂ)) := {p | ‖p.1 * p.2.1‖ < 1 / 2}

lemma isOpen_UJ : IsOpen UJ :=
  isOpen_lt (continuous_norm.comp (continuous_fst.mul (continuous_fst.comp continuous_snd)))
    continuous_const

lemma one_add_mem_slitPlane {u : ℂ} (hu : ‖u‖ < 1 / 2) : 1 + u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have := Complex.abs_re_le_norm u
  rw [Complex.add_re, Complex.one_re]
  linarith [neg_abs_le u.re]

lemma contDiffAt_Jf {p : ℂ × (ℂ × ℂ)} (hp : p ∈ UJ) : ContDiffAt ℝ ∞ Jf p := by
  have hs := one_add_mem_slitPlane (u := p.1 * p.2.1) hp
  have hlog : ContDiffAt ℝ ∞ (fun p : ℂ × (ℂ × ℂ) => Complex.log (1 + p.1 * p.2.1)) p :=
    ((Complex.contDiffAt_log hs).restrict_scalars ℝ).comp p
      (contDiffAt_const.add (contDiffAt_fst.mul (contDiffAt_fst.comp p contDiffAt_snd)))
  unfold Jf
  exact ((contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp p hlog)).prodMk
    ((contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p hlog)).prodMk
      (contDiff_snd.comp contDiff_snd).contDiffAt))

lemma Jf_add (l : ℂ) (y : ℂ × ℂ) (b : ℂ) : Jf (l, y + (0, b)) = Jf (l, y) + (0, 0, b) := by
  simp [Jf]

/-- Uniform bounds on the derivatives of the transition maps for `|λ| ≤ K`. -/
lemma exists_bound_Jf (K : ℝ) (n : ℕ) :
    ∃ M : ℝ, ∀ l ∈ closedBall (0 : ℂ) K, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m (fun y => Jf (l, y)) 0‖ ≤ M := by
  obtain ⟨δ, hδ, M, hM⟩ := DbarRegularity.exists_bound_iteratedFDeriv_prodMk_of_isCompact UJ
    isOpen_UJ n Jf (fun p hp => (contDiffAt_Jf hp).contDiffWithinAt.of_le
      (by exact_mod_cast le_top)) (closedBall (0 : ℂ) K) (isCompact_closedBall _ _) 0
    (fun l _ => by simp [UJ])
  exact ⟨M, fun l hl m hm => hM l hl 0 (mem_ball_self hδ) m hm⟩

lemma contDiffAt_Jf_slice (l : ℂ) {y : ℂ × ℂ} (hy : ‖l * y.1‖ < 1 / 2) :
    ContDiffAt ℝ ∞ (fun y => Jf (l, y)) y :=
  (contDiffAt_Jf (p := (l, y)) hy).comp y (contDiffAt_const.prodMk contDiffAt_id)

/-- Positive-order derivatives of the slice at `(0, b)` equal those at `0`. -/
lemma iteratedFDeriv_Jf_slice (l b : ℂ) (j : ℕ) :
    iteratedFDeriv ℝ (j + 1) (fun y => Jf (l, y)) (0, b) =
      iteratedFDeriv ℝ (j + 1) (fun y => Jf (l, y)) 0 := by
  have := KBC.iteratedFDeriv_succ_add_eq (f := fun y => Jf (l, y)) (v := ((0, b) : ℂ × ℂ))
    (w := ((0, 0, b) : ℝ × ℝ × ℂ)) (fun x => Jf_add l x b)
    (contDiffAt_Jf_slice l (by simp)) j (x := 0)
  simpa using this

/-- The derivative of the slice at `(0, b)`. -/
lemma hasFDerivAt_Jf_slice (l b : ℂ) :
    ∃ L : ℂ × ℂ →L[ℝ] ℝ × ℝ × ℂ, HasFDerivAt (fun y => Jf (l, y)) L (0, b) ∧
      ∀ v : ℂ × ℂ, L v = (-(2 * π)⁻¹ * (l * v.1).re, -(2 * π)⁻¹ * (l * v.1).im, v.2) := by
  have h1 : HasDerivAt (fun u : ℂ => 1 + l * u) l 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul l).const_add 1
  have h2 : HasDerivAt (fun u : ℂ => Complex.log (1 + l * u)) l 0 := by
    simpa using h1.clog (by simp)
  have h3 := (h2.hasFDerivAt.restrictScalars ℝ).comp ((0, b) : ℂ × ℂ)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0, b) : ℂ × ℂ)))
  have h4 := ((Complex.reCLM.hasFDerivAt.comp _ h3).const_mul (-(2 * π)⁻¹)).prodMk
    (((Complex.imCLM.hasFDerivAt.comp _ h3).const_mul (-(2 * π)⁻¹)).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0, b) : ℂ × ℂ))))
  refine ⟨_, h4, fun v => ?_⟩
  simp [mul_comm]

end KBV

end

end FiniteEnergyPlane

/-! # CV `rescaled_chart_bounds_of_cylEndAt_bounds` 0ad9f5f9: main assembly. -/

namespace FiniteEnergyPlane

open Filter Topology Metric Set
open scoped ContDiff Nat Real

noncomputable section

namespace KBV

theorem cv_main {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ℂ × ℂ → E) (w : ℂ → ℝ) (w₀ : ℂ) (S r : ℝ) (hr : 0 < r)
    (hF : ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖)
    (ε₀ K : ℝ) (hε₀ : 0 < ε₀) (hK : 0 < K)
    (hw : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε₀ →
      K⁻¹ * ‖z - w₀‖ ≤ w z ∧ w z ≤ K * ‖z - w₀‖) :
    ∃ ε > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε → ∀ b ∈ ball (0 : ℂ) r,
      ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
      C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
      ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) v‖ := by
  set F : ℝ × ℝ × ℂ → E := fun q => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2) with hFdef
  refine ⟨min ε₀ (Real.exp (-(2 * π * (S + 1)))), lt_min hε₀ (Real.exp_pos _), fun n => ?_⟩
  obtain ⟨C, hC⟩ := hF n
  obtain ⟨MJ, hMJ⟩ := exists_bound_Jf K n
  set D : ℝ := 1 + |MJ| with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg MJ; linarith
  set c₁ : ℝ := 1 + 4 * π * K with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hpi := Real.pi_pos
  refine ⟨n ! * C * D ^ n + C * c₁ + C, fun z h0 hz b hb => ?_⟩
  have hzε₀ : ‖z - w₀‖ < ε₀ := hz.trans_le (min_le_left _ _)
  have hzS : ‖z - w₀‖ < Real.exp (-(2 * π * (S + 1))) := hz.trans_le (min_le_right _ _)
  obtain ⟨hwl, hwu⟩ := hw z h0 hzε₀
  have hz0 : z - w₀ ≠ 0 := norm_pos_iff.1 h0
  set l : ℂ := (w z : ℂ) / (z - w₀) with hldef
  have hl_mul : l * (z - w₀) = (w z : ℂ) := div_mul_cancel₀ _ hz0
  have hwpos : 0 < w z := lt_of_lt_of_le (by positivity) hwl
  have hnl : ‖l‖ = w z / ‖z - w₀‖ := by
    rw [hldef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwpos]
  have hlK : ‖l‖ ≤ K := by rw [hnl, div_le_iff₀ h0]; exact hwu
  have hlK' : K⁻¹ ≤ ‖l‖ := by rw [hnl, le_div_iff₀ h0]; exact hwl
  set ζ₀ : ℂ := -Complex.log (z - w₀) / ((2 * π : ℝ) : ℂ) with hζ₀
  set X : ℂ × ℂ → ℝ × ℝ × ℂ := fun q => (ζ₀.re, ζ₀.im, 0) + Jf (l, q) with hXdef
  have hXcyl : ∀ q : ℂ × ℂ, ‖l * q.1‖ < 1 / 2 →
      cylEndAt w₀ (X q).1 (X q).2.1 = z + (w z : ℂ) * q.1 ∧ (X q).2.2 = q.2 := by
    intro q hq
    refine ⟨?_, by simp [hXdef, Jf]⟩
    set ζ : ℂ := ζ₀ - Complex.log (1 + l * q.1) / ((2 * π : ℝ) : ℂ) with hζ
    have h1 : (X q).1 = ζ.re := by
      simp only [hXdef, Jf, hζ, Prod.fst_add, Complex.sub_re, Complex.div_ofReal_re]; ring
    have h2 : (X q).2.1 = ζ.im := by
      simp only [hXdef, Jf, hζ, Prod.snd_add, Prod.fst_add, Complex.sub_im,
        Complex.div_ofReal_im]; ring
    rw [h1, h2, cyl_exp]
    have hne : 1 + l * q.1 ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hq)
    have h3 : -(2 * π : ℂ) * ζ = Complex.log (z - w₀) + Complex.log (1 + l * q.1) := by
      have : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
      rw [hζ, hζ₀]
      field_simp
      push_cast
      ring
    rw [h3, Complex.exp_add, Complex.exp_log hz0, Complex.exp_log hne, ← hl_mul]
    ring
  have hX0 : X (0, b) = (ζ₀.re, ζ₀.im, b) := by simp [hXdef, Jf]
  have hcz : cylEndAt w₀ ζ₀.re ζ₀.im = z := by
    have := (hXcyl (0, 0) (by simp)).1
    simpa [hXdef, Jf] using this
  have hs₀ : S + 1 ≤ ζ₀.re := by
    have hre : ζ₀.re = -Real.log ‖z - w₀‖ / (2 * π) := by
      rw [hζ₀, Complex.div_ofReal_re, Complex.neg_re, Complex.log_re]
    have hlog : Real.log ‖z - w₀‖ < -(2 * π * (S + 1)) := (Real.log_lt_iff_lt_exp h0).2 hzS
    rw [hre, le_div_iff₀ (by positivity)]
    linarith
  set N : ℝ := ‖Φ (z, 0)‖ with hNdef
  obtain ⟨hne0, -, hbd0, -, -⟩ := hC ζ₀.re (by linarith) ζ₀.im 0 (mem_ball_self hr)
  obtain ⟨-, hcdb, hbdb, hratb, hlowb⟩ := hC ζ₀.re (by linarith) ζ₀.im b hb
  rw [hcz] at hne0 hbd0 hbdb hratb hlowb
  have hNpos : 0 < N := norm_pos_iff.2 hne0
  have hC1 : 1 ≤ C := by
    have := hbd0 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at this
    have h' : 1 * N ≤ C * N := by simpa [hFdef, hcz] using this
    exact le_of_mul_le_mul_right h' hNpos
  -- the open sets
  set U : Set (ℂ × ℂ) := {q | ‖l * q.1‖ < 1 / 2} ∩ {q | q.2 ∈ ball (0 : ℂ) r} with hUdef
  have hUo : IsOpen U :=
    (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_fst)) continuous_const).inter
      (isOpen_ball.preimage continuous_snd)
  set V : Set (ℝ × ℝ × ℂ) := {p | S < p.1} ∩ {p | p.2.2 ∈ ball (0 : ℂ) r} with hVdef
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ball.preimage (continuous_snd.comp continuous_snd))
  have hFV : ContDiffOn ℝ ∞ F V := by
    rintro ⟨s, t, c⟩ hp
    exact (hC s hp.1.le t c hp.2).2.1.contDiffWithinAt
  have hXcd : ∀ q ∈ U, ContDiffAt ℝ ∞ X q := fun q hq =>
    contDiffAt_const.add (contDiffAt_Jf_slice l hq.1)
  have hmaps : MapsTo X U V := by
    intro q hq
    have hq1 : ‖l * q.1‖ < 1 / 2 := hq.1
    refine ⟨?_, by show (X q).2.2 ∈ ball (0 : ℂ) r; rw [(hXcyl q hq1).2]; exact hq.2⟩
    have hne : 1 + l * q.1 ≠ 0 := Complex.slitPlane_ne_zero (one_add_mem_slitPlane hq.1)
    have hx : (Complex.log (1 + l * q.1)).re ≤ 1 / 2 := by
      rw [Complex.log_re]
      have h1 := Real.log_le_sub_one_of_pos (norm_pos_iff.2 hne)
      have h2 : ‖1 + l * q.1‖ ≤ 1 + ‖l * q.1‖ := (norm_add_le _ _).trans (by simp)
      linarith [hq1]
    have hinv : (2 * π)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.pi_gt_three])
    have hinv0 : 0 ≤ (2 * π)⁻¹ := by positivity
    have : (2 * π)⁻¹ * (Complex.log (1 + l * q.1)).re ≤ (2 * π)⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hx hinv0
    show S < ζ₀.re + -(2 * π)⁻¹ * (Complex.log (1 + l * q.1)).re
    nlinarith
  have h0b : ((0, b) : ℂ × ℂ) ∈ U := ⟨by simp, hb⟩
  have hev : (fun q : ℂ × ℂ => N⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) =ᶠ[𝓝 (0, b)]
      fun q => N⁻¹ • F (X q) := by
    filter_upwards [hUo.mem_nhds h0b] with q hq
    obtain ⟨e1, e2⟩ := hXcyl q hq.1
    simp only [hFdef, e1, e2]
  have hFX0 : ContDiffAt ℝ ∞ F (X (0, b)) := by rw [hX0]; exact hcdb
  have hFX : ContDiffAt ℝ ∞ (fun q => F (X q)) (0, b) := hFX0.comp (0, b) (hXcd _ h0b)
  refine ⟨(hFX.const_smul N⁻¹).congr_of_eventuallyEq hev, fun k hk => ?_, ?_, fun v => ?_⟩
  · -- derivative bounds
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) k).self_of_nhds,
      show (fun q => N⁻¹ • F (X q)) = N⁻¹ • (fun q => F (X q)) from rfl,
      iteratedFDeriv_const_smul_apply (hFX.of_le (by exact_mod_cast le_top)), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
    have hCk : ∀ i ≤ k, ‖iteratedFDeriv ℝ i F (X (0, b))‖ ≤ C * N := by
      intro i hi; rw [hX0]; exact hbdb i (hi.trans hk)
    have hDk : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i X (0, b)‖ ≤ D ^ i := by
      intro i hi1 hik
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hsplit : iteratedFDeriv ℝ (j + 1) X (0, b) =
          iteratedFDeriv ℝ (j + 1) (fun y => Jf (l, y)) (0, b) := by
        rw [show X = (fun _ => ((ζ₀.re, ζ₀.im, 0) : ℝ × ℝ × ℂ)) + fun y => Jf (l, y) from rfl,
          iteratedFDeriv_add_apply contDiffAt_const
            ((contDiffAt_Jf_slice l (by simp)).of_le (by exact_mod_cast le_top)),
          iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
      rw [hsplit, iteratedFDeriv_Jf_slice]
      calc _ ≤ MJ := hMJ l (mem_closedBall_zero_iff.2 hlK) (j + 1) (hik.trans hk)
        _ ≤ D := by linarith [le_abs_self MJ]
        _ ≤ D ^ (j + 1) := le_self_pow₀ hD1 (by omega)
    have key := KBC.fdb hUo hVo hFV (fun q hq => (hXcd q hq).contDiffWithinAt) hmaps h0b hCk hDk
    have hfac : (k ! : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_le hk
    have hpow : D ^ k ≤ D ^ n := pow_le_pow_right₀ hD1 hk
    have hC0 : 0 ≤ C := by linarith
    calc N⁻¹ * ‖iteratedFDeriv ℝ k (fun q => F (X q)) (0, b)‖
        ≤ N⁻¹ * (k ! * (C * N) * D ^ k) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = k ! * C * D ^ k := by field_simp
      _ ≤ n ! * C * D ^ n := by gcongr
      _ ≤ n ! * C * D ^ n + C * c₁ + C := by nlinarith
  · -- the lower bound on the value
    have hC0 : 0 < C := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
    calc (n ! * C * D ^ n + C * c₁ + C)⁻¹ ≤ C⁻¹ :=
          inv_anti₀ hC0 (by nlinarith [show 0 ≤ (n ! : ℝ) * C * D ^ n by positivity])
      _ ≤ N⁻¹ * ‖Φ (z, b)‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ hNpos, inv_mul_le_iff₀ hC0]; exact hratb
  · -- the inverse bound
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_Jf_slice l b
    have hXL : HasFDerivAt X L (0, b) := hL.const_add _
    have hFd : DifferentiableAt ℝ F (X (0, b)) := hFX0.differentiableAt (by simp)
    have hDΦ : fderiv ℝ (fun q : ℂ × ℂ => N⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) v =
        N⁻¹ • fderiv ℝ F (ζ₀.re, ζ₀.im, b) (L v) := by
      have hH : HasFDerivAt (fun q => N⁻¹ • F (X q))
          (N⁻¹ • (fderiv ℝ F (X (0, b))).comp L) (0, b) :=
        (hFd.hasFDerivAt.comp (0, b) hXL).const_smul N⁻¹
      rw [hev.fderiv_eq, hH.fderiv, hX0]
      rfl
    have hlow := hlowb (L v)
    have h1 : ‖L v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
        N⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) v‖ := by
      rw [hDΦ, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
      have : N * ‖L v‖ ≤ N * (C * (N⁻¹ * ‖fderiv ℝ F (ζ₀.re, ζ₀.im, b) (L v)‖)) := by
        calc N * ‖L v‖ ≤ C * ‖fderiv ℝ F (ζ₀.re, ζ₀.im, b) (L v)‖ := hlow
          _ = N * (C * (N⁻¹ * ‖fderiv ℝ F (ζ₀.re, ζ₀.im, b) (L v)‖)) := by field_simp
      exact le_of_mul_le_mul_left this hNpos
    have h2 : ‖v‖ ≤ c₁ * ‖L v‖ := by
      have hLn := hLv v
      have hu1 : (L v).1 = -(2 * π)⁻¹ * (l * v.1).re := by rw [hLn]
      have hu2 : (L v).2.1 = -(2 * π)⁻¹ * (l * v.1).im := by rw [hLn]
      have hu3 : (L v).2.2 = v.2 := by rw [hLn]
      have e1 : |(L v).1| ≤ ‖L v‖ := by
        simpa [Real.norm_eq_abs] using norm_fst_le (L v)
      have e2 : |(L v).2.1| ≤ ‖L v‖ := by
        simpa [Real.norm_eq_abs] using (norm_fst_le (L v).2).trans (norm_snd_le (L v))
      have e3 : ‖(L v).2.2‖ ≤ ‖L v‖ := (norm_snd_le (L v).2).trans (norm_snd_le (L v))
      rw [hu1] at e1
      rw [hu2] at e2
      rw [hu3] at e3
      have hre : |(l * v.1).re| ≤ 2 * π * ‖L v‖ := by
        rw [abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at e1
        rw [inv_mul_le_iff₀ (by positivity)] at e1; exact e1
      have him : |(l * v.1).im| ≤ 2 * π * ‖L v‖ := by
        rw [abs_mul, abs_neg, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at e2
        rw [inv_mul_le_iff₀ (by positivity)] at e2; exact e2
      have hlv : ‖l * v.1‖ ≤ 4 * π * ‖L v‖ := by
        have := Complex.norm_le_abs_re_add_abs_im (l * v.1)
        linarith
      have hv1 : ‖v.1‖ ≤ K * ‖l * v.1‖ := by
        rw [norm_mul]
        have : 1 ≤ K * ‖l‖ := by
          rw [inv_le_iff_one_le_mul₀' hK] at hlK'; linarith
        nlinarith [norm_nonneg v.1]
      have hLn0 : 0 ≤ ‖L v‖ := norm_nonneg _
      rw [norm_prod_le_iff]
      constructor
      · calc ‖v.1‖ ≤ K * (4 * π * ‖L v‖) := hv1.trans (mul_le_mul_of_nonneg_left hlv hK.le)
          _ = 4 * π * K * ‖L v‖ := by ring
          _ ≤ c₁ * ‖L v‖ := by
              rw [hc₁, add_mul, one_mul]; linarith
      · calc ‖v.2‖ ≤ ‖L v‖ := e3
          _ ≤ c₁ * ‖L v‖ := by
              rw [hc₁, add_mul, one_mul]; linarith [show 0 ≤ 4 * π * K * ‖L v‖ by positivity]
    have hC0 : 0 ≤ C := by linarith
    set G := ‖fderiv ℝ (fun q : ℂ × ℂ => N⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) v‖
    have hG0 : 0 ≤ G := norm_nonneg _
    calc ‖v‖ ≤ c₁ * ‖L v‖ := h2
      _ ≤ c₁ * (C * G) := mul_le_mul_of_nonneg_left h1 hc₁0
      _ = (C * c₁) * G := by ring
      _ ≤ (n ! * C * D ^ n + C * c₁ + C) * G := by
          apply mul_le_mul_of_nonneg_right _ hG0
          linarith [show 0 ≤ (n ! : ℝ) * C * D ^ n by positivity]

end KBV

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Set
open scoped ContDiff

theorem solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : ℂ × ℂ → E) (w : ℂ → ℝ) (w₀ : ℂ) (S r : ℝ) (hr : 0 < r)
    (hF : ∀ n : ℕ, ∃ C : ℝ, ∀ s ≥ S, ∀ t : ℝ, ∀ b ∈ ball (0 : ℂ) r,
      Φ (cylEndAt w₀ s t, b) ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2))
        (s, t, b)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, 0)‖) ∧
      ‖Φ (cylEndAt w₀ s t, 0)‖ ≤ C * ‖Φ (cylEndAt w₀ s t, b)‖ ∧
      ∀ v : ℝ × ℝ × ℂ, ‖Φ (cylEndAt w₀ s t, 0)‖ * ‖v‖ ≤
        C * ‖fderiv ℝ (fun q : ℝ × ℝ × ℂ => Φ (cylEndAt w₀ q.1 q.2.1, q.2.2)) (s, t, b) v‖)
    (ε₀ K : ℝ) (hε₀ : 0 < ε₀) (hK : 0 < K)
    (hw : ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε₀ →
      K⁻¹ * ‖z - w₀‖ ≤ w z ∧ w z ≤ K * ‖z - w₀‖) :
    ∃ ε > 0, ∀ n : ℕ, ∃ C : ℝ, ∀ z : ℂ, 0 < ‖z - w₀‖ → ‖z - w₀‖ < ε → ∀ b ∈ ball (0 : ℂ) r,
      ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) ∧
      (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b)‖ ≤ C) ∧
      C⁻¹ ≤ ‖‖Φ (z, 0)‖⁻¹ • Φ (z, b)‖ ∧
      ∀ v : ℂ × ℂ, ‖v‖ ≤ C * ‖fderiv ℝ (fun q : ℂ × ℂ =>
        ‖Φ (z, 0)‖⁻¹ • Φ (z + (w z : ℂ) * q.1, q.2)) (0, b) v‖ :=
  KBV.cv_main Φ w w₀ S r hr hF ε₀ K hε₀ hK hw
