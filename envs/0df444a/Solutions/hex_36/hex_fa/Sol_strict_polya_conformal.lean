-- Prove2me | solution 1 for strict_polya_conformal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:21:37.252132+00:00
-- url     : https://prove2.me/submissions/58d8ae81-ab36-4bf9-ac81-67f590dc9ae1

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_a0.hex_2e.Thm_isOpen_image_of_injOn_ball
public import Theorems.hex_f9.hex_1f.Thm_quantitative_analytic
public import Theorems.hex_f0.hex_8b.Thm_scale_hyps
public import Theorems.hex_ad.hex_79.Thm_scale_image_mono
public import Theorems.hex_7d.hex_90.Thm_scale_image_subset
public import Theorems.hex_c4.hex_9d.Thm_dirichletEigenvalue_eq_iInf_scale
public import Theorems.hex_af.hex_5b.Thm_tail_integral_scale_ge
public import Theorems.hex_2c.hex_90.Thm_dirichletEigenvalue_anti
public import Theorems.hex_91.hex_db.Thm_dirichletEigenvalue_pos


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric
theorem _root_.solution (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : InjOn G (ball 0 1)) (hbdd : Bornology.IsBounded (G '' ball 0 1)) (j : ℕ)
    (hj : 1 ≤ j) :
    ENNReal.ofReal (4 * π * j) < volume (G '' ball 0 1) * dirichletEigenvalue (G '' ball 0 1) j := by
  have hopen : IsOpen (G '' ball 0 1) := isOpen_image_of_injOn_ball hG hinj subset_rfl isOpen_ball
  have hvol : 0 < volume (G '' ball 0 1) :=
    hopen.measure_pos volume ⟨G 0, 0, mem_ball_self one_pos, rfl⟩
  have hvolfin : volume (G '' ball 0 1) ≠ ⊤ := hbdd.measure_lt_top.ne
  set lam := dirichletEigenvalue (G '' ball 0 1) j with hlam
  by_cases htop : lam = ⊤
  · rw [htop, ENNReal.mul_top hvol.ne']
    exact ENNReal.ofReal_lt_top
  have hpos : 0 < lam := dirichletEigenvalue_pos _ hbdd hj
  have hlr : 0 < lam.toReal := ENNReal.toReal_pos hpos.ne' htop
  set k := Real.sqrt lam.toReal with hkdef
  have hk0 : 0 < k := Real.sqrt_pos.2 hlr
  have hk2 : ENNReal.ofReal (k ^ 2) = lam := by
    rw [hkdef, Real.sq_sqrt hlr.le, ENNReal.ofReal_toReal htop]
  obtain ⟨c, hc, η, hη, htail⟩ := tail_integral_scale_ge k hG hinj hk0 j
  -- the eigenvalues of the rescaled domains
  set lamS : ℝ → ENNReal := fun s => dirichletEigenvalue ((fun z => G ((s : ℂ) * z)) '' ball 0 1) j
    with hlamS
  have hinf : lam = ⨅ s : Ioo (0 : ℝ) 1, lamS s := dirichletEigenvalue_eq_iInf_scale hG hinj j
  have hanti : ∀ a b : ℝ, 0 < a → a ≤ b → lamS b ≤ lamS a := fun a b ha hab =>
    dirichletEigenvalue_anti (scale_image_mono G ha hab) j
  have hge : ∀ s : ℝ, 0 < s → s < 1 → lam ≤ lamS s := fun s hs0 hs1 =>
    dirichletEigenvalue_anti (scale_image_subset G hs0 hs1) j
  -- choose `s₁` with `λ_j(G(s₁𝔻)) < (k + η/2)²`
  have hlt : lam < ENNReal.ofReal ((k + η / 2) ^ 2) := by
    rw [← hk2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by nlinarith)
  rw [hinf] at hlt
  obtain ⟨s₁, hs₁⟩ := iInf_lt_iff.1 hlt
  set s₂ : ℝ := max (s₁ : ℝ) (3 / 4) with hs₂
  have hs₂0 : 0 < s₂ := lt_max_of_lt_right (by norm_num)
  have hs₂1 : s₂ < 1 := max_lt s₁.2.2 (by norm_num)
  -- the uniform bound for `s ∈ [s₂, 1)`
  have key : ∀ s : ℝ, s₂ ≤ s → s < 1 →
      ENNReal.ofReal (4 * π * j) + 2 * ENNReal.ofReal c ≤ volume (G '' ball 0 1) * lamS s := by
    intro s hs hs1
    have hs34 : 3 / 4 ≤ s := (le_max_right _ _).trans hs
    have hs0 : 0 < s := by linarith
    have hss₁ : (s₁ : ℝ) ≤ s := (le_max_left _ _).trans hs
    have hlamS_lt : lamS s < ENNReal.ofReal ((k + η / 2) ^ 2) :=
      lt_of_le_of_lt (hanti _ _ s₁.2.1 hss₁) hs₁
    have hlamS_top : lamS s ≠ ⊤ := ne_top_of_lt hlamS_lt
    have hlamS_pos : lam ≤ lamS s := hge s hs0 hs1
    set ks := Real.sqrt (lamS s).toReal with hksdef
    have hks2 : ENNReal.ofReal (ks ^ 2) = lamS s := by
      rw [hksdef, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlamS_top]
    have hks_ge : k ≤ ks := by
      rw [hkdef, hksdef]
      exact Real.sqrt_le_sqrt (ENNReal.toReal_mono hlamS_top hlamS_pos)
    have hks_lt : ks < k + η / 2 := by
      have h1 : ks ^ 2 < (k + η / 2) ^ 2 := by
        rw [← hks2] at hlamS_lt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlamS_lt
      nlinarith [Real.sqrt_nonneg (lamS s).toReal]
    have hks0 : 0 < ks := lt_of_lt_of_le hk0 hks_ge
    have hksη : |ks - k| < η := by
      rw [abs_lt]; constructor <;> linarith
    obtain ⟨hD, hd, hi⟩ := scale_hyps hG hinj hs0 hs1
    obtain ⟨hq, -⟩ := quantitative_analytic (fun z => G ((s : ℂ) * z)) (ball 0 (1 / s))
      isOpen_ball hD hd hi hks0 hj (by rw [hks2])
    have hT := htail s hs34 hs1.le ks hksη
    calc ENNReal.ofReal (4 * π * j) + 2 * ENNReal.ofReal c
        ≤ ENNReal.ofReal (4 * π * j) + 2 * ∫⁻ r in Ico 0 1,
            spectralTail j (holL (fun z => G ((s : ℂ) * z)) ks r) := by gcongr
      _ ≤ ENNReal.ofReal (ks ^ 2) * volume ((fun z => G ((s : ℂ) * z)) '' ball 0 1) := hq
      _ ≤ ENNReal.ofReal (ks ^ 2) * volume (G '' ball 0 1) := by
          gcongr; exact scale_image_subset G hs0 hs1
      _ = volume (G '' ball 0 1) * lamS s := by rw [hks2, mul_comm]
  -- pass to the limit
  have hbound : ENNReal.ofReal (4 * π * j) + 2 * ENNReal.ofReal c ≤ volume (G '' ball 0 1) * lam := by
    rw [hinf, ENNReal.mul_iInf_of_ne hvol.ne' hvolfin]
    refine le_iInf fun s => ?_
    have hm1 : max (s : ℝ) s₂ < 1 := max_lt s.2.2 hs₂1
    refine (key (max (s : ℝ) s₂) (le_max_right _ _) hm1).trans ?_
    gcongr
    exact hanti _ _ s.2.1 (le_max_left _ _)
  refine lt_of_lt_of_le ?_ hbound
  exact ENNReal.lt_add_right ENNReal.ofReal_ne_top
    (mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 hc).ne')
