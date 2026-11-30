-- Prove2me | solution 1 for SYK.GaussianChaos.hermite_coefficient_ibp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:23.211065+00:00
-- url     : https://prove2.me/submissions/db7d89ca-2e91-478a-a9c4-68b836d3d2e5

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Theorems.hex_7a.hex_34.Thm_SYK_GaussianChaos_coordDeriv_eq_fderiv
public import Theorems.hex_d8.hex_42.Thm_SYK_GaussianChaos_coordDeriv_mul
public import Theorems.hex_dd.hex_ee.Thm_SYK_GaussianChaos_contDiff_coordDeriv
public import Theorems.hex_64.hex_2a.Thm_SYK_GaussianChaos_contDiff_coordDeriv_succ
public import Theorems.hex_a1.hex_d6.Thm_SYK_GaussianChaos_creation_ibp_of_expProductBounds
public import Theorems.hex_9c.hex_e0.Thm_SYK_GaussianChaos_multiIndexList_length
public import Theorems.hex_98.hex_a9.Thm_SYK_GaussianChaos_hermiteList_multiIndexList
public import Theorems.hex_50.hex_a8.Thm_SYK_GaussianChaos_multiIndexList_count
public import Theorems.hex_fb.hex_10.Thm_SYK_GaussianChaos_partialList_eq_partialMulti
section
public section
open MeasureTheory ProbabilityTheory
namespace SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem pow_le_exp_nat_mul (x : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    x ^ n ≤ Real.exp ((n : ℝ) * x) := by
  have h : x ≤ Real.exp x := by
    nlinarith [Real.add_one_le_exp x]
  calc
    x ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ hx h n
    _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
private theorem polynomial_aeval_exp_bound (p : Polynomial ℤ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧
      ∀ x : ℝ, |Polynomial.aeval x p| ≤ C * Real.exp (c * |x|) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨Cp, cp, hCp, hcp, hp⟩ := hp
      obtain ⟨Cq, cq, hCq, hcq, hq⟩ := hq
      refine ⟨Cp + Cq, max cp cq, by positivity, by positivity, ?_⟩
      intro x
      rw [map_add]
      have hpe : Real.exp (cp * |x|) ≤ Real.exp (max cp cq * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      have hqe : Real.exp (cq * |x|) ≤ Real.exp (max cp cq * |x|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
      have hp' := (hp x).trans (mul_le_mul_of_nonneg_left hpe hCp)
      have hq' := (hq x).trans (mul_le_mul_of_nonneg_left hqe hCq)
      nlinarith [abs_add_le (Polynomial.aeval x p) (Polynomial.aeval x q)]
  | monomial n a =>
      refine ⟨|a|, n, abs_nonneg _, by positivity, ?_⟩
      intro x
      simp only [Polynomial.aeval_monomial, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_exp_nat_mul |x| n (abs_nonneg _)) (abs_nonneg _)
omit [DecidableEq ι] in
/-- A single coordinate is bounded by the Euclidean norm. -/
private theorem abs_coord_le_euclidean_norm (g : ι → ℝ) (i : ι) :
    |g i| ≤ ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖ := by
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (WithLp.toLp 2 g : EuclideanSpace ℝ ι) i)
omit [DecidableEq ι] in
/-- A fixed Hermite factor has exponential growth in the disorder norm. -/
private theorem hermite_factor_exp_bound (i : ι) (n : ℕ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ g : ι → ℝ,
      |Polynomial.aeval (g i) (Polynomial.hermite n)| ≤
        C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  obtain ⟨C, c, hC, hc, hp⟩ := polynomial_aeval_exp_bound (Polynomial.hermite n)
  refine ⟨C, c, hC, hc, ?_⟩
  intro g
  exact (hp (g i)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_coord_le_euclidean_norm g i) hc)) hC)
private theorem contDiff_hermiteList (l : List ι) :
    ContDiff ℝ ⊤ (hermiteList l) := by
  induction l with
  | nil => simpa [hermiteList] using
      (contDiff_const : ContDiff ℝ ⊤ (fun _ : ι → ℝ => (1 : ℝ)))
  | cons i l ih =>
      have hcoord : ContDiff ℝ ⊤ (fun g : ι → ℝ => g i) := by fun_prop
      change ContDiff ℝ ⊤
        (fun g => g i * hermiteList l g - coordDeriv i (hermiteList l) g)
      exact (hcoord.mul ih).sub (contDiff_coordDeriv i ih)
private theorem hermiteList_ibp_of_expChain (l : List ι)
    {f : (ι → ℝ) → ℝ} (hfSmooth : ContDiff ℝ l.length f)
    (hf : ExpIBPChain l f) :
    (∫ g, hermiteList l g * f g
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, partialList l f g
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  induction l generalizing f with
  | nil => simp [hermiteList, partialList]
  | cons i l ih =>
      rcases hf with ⟨C, c, hc, hC, h0, h1, h2, htail⟩
      have hfOrder : ContDiff ℝ (l.length + 1) f := by
        simpa [List.length_cons] using hfSmooth
      have hψ : ContDiff ℝ 1 f := hfOrder.of_le (by norm_num)
      have hφ : ContDiff ℝ 1 (hermiteList l) :=
        (contDiff_hermiteList l).of_le (by norm_num)
      calc
        (∫ g, hermiteList (i :: l) g * f g
          ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
            ∫ g, hermiteList l g * coordDeriv i f g
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
                simpa [hermiteList] using
                  creation_ibp_of_expProductBounds i (hermiteList l) f
                    hφ hψ C c hc hC h0 h1 h2
        _ = ∫ g, partialList l (coordDeriv i f) g
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) :=
          ih (contDiff_coordDeriv_succ i l.length hfOrder) htail
        _ = ∫ g, partialList (i :: l) f g
              ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := rfl
private theorem hermiteMulti_ibp_of_expChain (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ}
    (hfSmooth : ContDiff ℝ (↑(∑ i : ι, α i)) f)
    (hf : ExpIBPChain (multiIndexList α) f) :
    (∫ g, (∏ i : ι, Polynomial.aeval (g i) (Polynomial.hermite (α i))) * f g
      ∂(Measure.pi fun _ : ι => gaussianReal 0 1)) =
      ∫ g, partialMulti α f g
        ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have horder : ContDiff ℝ (multiIndexList α).length f := by
    simpa only [multiIndexList_length] using hfSmooth
  simpa only [hermiteList_multiIndexList, hermiteMulti, partialMulti] using
    hermiteList_ibp_of_expChain (multiIndexList α) horder hf
omit [DecidableEq ι] in
private theorem PolyFunction.smooth {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) : ContDiff ℝ ⊤ f := by
  induction hf with
  | const => fun_prop
  | coord => fun_prop
  | sub _ _ hf hh => exact hf.sub hh
  | mul _ _ hf hh => exact hf.mul hh
omit [DecidableEq ι] in
private theorem PolyFunction.expBound {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) : ExpBound f := by
  induction hf with
  | const a => exact ExpBound.const a
  | coord i =>
      simpa [ExpBound, Polynomial.hermite_one] using hermite_factor_exp_bound (ι := ι) i 1
  | sub _ _ hf hh => exact hf.sub hh
  | mul _ _ hf hh => exact hf.mul hh
omit [Fintype ι] in
private theorem PolyFunction.deriv_closed [Finite ι] {f : (ι → ℝ) → ℝ}
    (hf : PolyFunction f) (i : ι) : PolyFunction (coordDeriv i f) := by
  have := Fintype.ofFinite ι
  induction hf with
  | const a =>
      change PolyFunction (fun g => deriv (fun _ : ℝ => a) (g i))
      simpa using (PolyFunction.const (ι := ι) 0)
  | coord j =>
      by_cases hij : j = i
      · subst j
        change PolyFunction (fun g => deriv (fun x => (Function.update g i x) i) (g i))
        simpa using (PolyFunction.const (ι := ι) 1)
      · change PolyFunction (fun g => deriv (fun x => (Function.update g i x) j) (g i))
        simpa [Function.update_of_ne hij] using (PolyFunction.const (ι := ι) 0)
  | @sub f h hf hh ihf ihh =>
      have he : coordDeriv i (fun g => f g - h g) =
          fun g => coordDeriv i f g - coordDeriv i h g := by
        funext g
        simp only [coordDeriv_eq_fderiv i ((hf.smooth.sub hh.smooth).of_le (by norm_num)),
          coordDeriv_eq_fderiv i (hf.smooth.of_le (by norm_num)),
          coordDeriv_eq_fderiv i (hh.smooth.of_le (by norm_num)),
          fderiv_fun_sub (hf.smooth.differentiable (by simp) g)
            (hh.smooth.differentiable (by simp) g), sub_apply]
      rw [he]
      exact ihf.sub ihh
  | @mul f h hf hh ihf ihh =>
      have he : coordDeriv i (fun g => f g * h g) =
          fun g => coordDeriv i f g * h g - (-(f g * coordDeriv i h g)) := by
        funext g
        rw [coordDeriv_mul i (hf.smooth.of_le (by norm_num))
          (hh.smooth.of_le (by norm_num))]
        ring
      rw [he]
      exact (ihf.mul hh).sub (by
        simpa using (PolyFunction.const 0).sub (hf.mul ihh))
omit [Fintype ι] in
private theorem polyFunction_hermiteList [Finite ι] (l : List ι) :
    PolyFunction (hermiteList l) := by
  have := Fintype.ofFinite ι
  induction l with
  | nil => exact PolyFunction.const 1
  | cons i l ih => exact ((PolyFunction.coord i).mul ih).sub (ih.deriv_closed i)
omit [DecidableEq ι] in
private theorem expBound_enlarge {f : (ι → ℝ) → ℝ} {C c D d : ℝ}
    (hC : 0 ≤ C) (hCD : C ≤ D) (hcd : c ≤ d)
    (hf : ∀ g, |f g| ≤ C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    ∀ g, |f g| ≤ D * Real.exp (d * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖) := by
  intro g
  exact (hf g).trans (mul_le_mul hCD
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (norm_nonneg _)))
    (Real.exp_nonneg _) (hC.trans hCD))
private theorem expIBPChain_of_prefix_bounds (l : List ι) {f : (ι → ℝ) → ℝ}
    (hb : ∀ p : List ι, p.IsPrefix l → ExpBound (partialList p f)) :
    ExpIBPChain l f := by
  induction l generalizing f with
  | nil => trivial
  | cons i l ih =>
      have hf : ExpBound f := hb [] (by simp)
      have hd : ExpBound (coordDeriv i f) := hb [i] (by simp)
      have hp := polyFunction_hermiteList l
      obtain ⟨C₀, c₀, hC₀, hc₀, h₀⟩ := hp.expBound.mul hf
      obtain ⟨C₁, c₁, hC₁, hc₁, h₁⟩ := (hp.deriv_closed i).expBound.mul hf
      obtain ⟨C₂, c₂, hC₂, hc₂, h₂⟩ := hp.expBound.mul hd
      refine ⟨C₀ + C₁ + C₂, c₀ + c₁ + c₂, by positivity, by positivity,
        expBound_enlarge hC₀ (by linarith) (by linarith) h₀,
        expBound_enlarge hC₁ (by linarith) (by linarith) h₁,
        expBound_enlarge hC₂ (by linarith) (by linarith) h₂, ?_⟩
      apply ih
      intro p hp
      exact hb (i :: p) (by simpa using hp)
end SYK.GaussianChaos
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace SYK.GaussianChaos
theorem _root_.solution (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(∑ i : ι, α i)) f)
    (hgrowth : ∀ η : ι → ℕ, η ≤ α → ∃ C : ℝ, 0 < C ∧ ∀ g,
      |partialMulti η f g| ≤
        C * Real.exp (C * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    (∫ g, hermiteMulti α g * f g ∂gaussianCouplings ι) =
      ∫ g, partialMulti α f g ∂gaussianCouplings ι := by
  simp only [hermiteMulti, gaussianCouplings]
  apply hermiteMulti_ibp_of_expChain α hf
  apply expIBPChain_of_prefix_bounds
  intro p hp
  have hcount : (fun i => p.count i) ≤ α := by
    intro i
    rw [← multiIndexList_count α i]
    exact hp.sublist.count_le i
  obtain ⟨C, hC, hb⟩ := hgrowth (fun i => p.count i) hcount
  have hsmooth : ContDiff ℝ p.length f := hf.of_le (by
    exact_mod_cast (hp.length_le.trans_eq (multiIndexList_length α)))
  rw [partialList_eq_partialMulti p hsmooth]
  exact ⟨C, C, hC.le, hC.le, hb⟩
end SYK.GaussianChaos
