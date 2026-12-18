-- Prove2me | solution 1 for PlanckThermal.eq_E8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:00:50.297869+00:00
-- url     : https://prove2.me/submissions/c73fa73c-9877-4f30-af49-c70ea9a8d0d7

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_35.hex_67.Def_PlanckThermal_Machine

open Matrix
open scoped ComplexOrder MatrixOrder

open PlanckThermal

namespace E8Aux

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `U diag(f) U†`. -/
noncomputable def cd (U : Matrix d d ℂ) (f : d → ℂ) : Matrix d d ℂ := U * diagonal f * Uᴴ

lemma unitary_mul_conj {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : U * Uᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma conj_mul_unitary {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hU
  simpa [Matrix.star_eq_conjTranspose] using this

lemma cd_mul {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f g : d → ℂ) :
    cd U f * cd U g = cd U (fun i => f i * g i) := by
  unfold cd
  calc U * diagonal f * Uᴴ * (U * diagonal g * Uᴴ)
      = U * diagonal f * (Uᴴ * U) * diagonal g * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => f i * g i) * Uᴴ := by
        rw [conj_mul_unitary hU, Matrix.mul_one, Matrix.mul_assoc U (diagonal f),
          diagonal_mul_diagonal]

lemma cd_add (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f + cd U g = cd U (fun i => f i + g i) := by
  unfold cd
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

lemma cd_sub (U : Matrix d d ℂ) (f g : d → ℂ) :
    cd U f - cd U g = cd U (fun i => f i - g i) := by
  unfold cd
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]

lemma cd_smul (U : Matrix d d ℂ) (c : ℂ) (f : d → ℂ) :
    c • cd U f = cd U (fun i => c * f i) := by
  unfold cd
  have h : diagonal (fun i => c * f i) = c • diagonal f := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij]
  rw [h, Matrix.mul_smul, Matrix.smul_mul]

lemma cd_neg (U : Matrix d d ℂ) (f : d → ℂ) : -cd U f = cd U (fun i => -f i) := by
  unfold cd
  have h : diagonal (fun i => -f i) = -diagonal f := by
    rw [← diagonal_neg]
  rw [h, Matrix.mul_neg, Matrix.neg_mul]

lemma cd_conjTranspose (U : Matrix d d ℂ) (f : d → ℂ) :
    (cd U f)ᴴ = cd U (fun i => star (f i)) := by
  unfold cd
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
    Matrix.mul_assoc]
  rfl

lemma cd_trace {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    (cd U f).trace = ∑ i, f i := by
  unfold cd
  rw [Matrix.trace_mul_cycle, conj_mul_unitary hU, Matrix.one_mul, trace_diagonal]

lemma cd_exp {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (f : d → ℂ) :
    NormedSpace.exp (cd U f) = cd U (fun i => Complex.exp (f i)) := by
  unfold cd
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv (unitary_mul_conj hU)
  have hunit : IsUnit U := ⟨⟨U, Uᴴ, unitary_mul_conj hU, conj_mul_unitary hU⟩, rfl⟩
  rw [← hinv, Matrix.exp_conj U _ hunit, Matrix.exp_diagonal, Pi.exp_def]
  congr 2
  ext i
  rw [Complex.exp_eq_exp_ℂ]

lemma gibbs_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (β : ℝ) (g : d → ℝ) :
    gibbs β (cd U (fun i => (g i : ℂ))) =
      cd U (fun i => ((Real.exp (-β * g i) / ∑ j, Real.exp (-β * g j) : ℝ) : ℂ)) := by
  unfold gibbs
  have h1 : -((β : ℂ) • cd U (fun i => (g i : ℂ))) = cd U (fun i => ((-β * g i : ℝ) : ℂ)) := by
    rw [cd_smul, cd_neg]
    congr 1
    ext i
    push_cast
    ring
  rw [h1, cd_exp hU, cd_trace hU, cd_smul]
  congr 1
  ext i
  push_cast
  rw [div_eq_inv_mul]

lemma cd_nonneg (U : Matrix d d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    0 ≤ cd U (fun i => (g i : ℂ)) := by
  rw [Matrix.nonneg_iff_posSemidef]
  unfold cd
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast hg i

lemma cd_sqrt {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (hg : ∀ i, 0 ≤ g i) :
    CFC.sqrt (cd U (fun i => (g i : ℂ))) = cd U (fun i => ((Real.sqrt (g i) : ℝ) : ℂ)) := by
  apply CFC.sqrt_unique
  · rw [cd_mul hU]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hg i)]
  · exact cd_nonneg U _ (fun i => Real.sqrt_nonneg _)

lemma traceNorm_cd {U : Matrix d d ℂ} (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ)
    (hg : ∀ i, 0 ≤ g i) :
    WildeQIT.traceNorm (cd U (fun i => (g i : ℂ))) = ∑ i, g i := by
  unfold WildeQIT.traceNorm
  rw [cd_conjTranspose, cd_mul hU]
  have h : (fun i => star ((g i : ℂ)) * (g i : ℂ)) = fun i => ((g i * g i : ℝ) : ℂ) := by
    ext i
    simp
  rw [h, cd_sqrt hU _ (fun i => mul_self_nonneg _), cd_trace hU]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_re, Real.sqrt_mul_self (hg i)]

lemma cd_isHermitian (U : Matrix d d ℂ) (g : d → ℝ) : (cd U (fun i => (g i : ℂ))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [cd_conjTranspose]
  congr 1
  ext i
  simp

lemma rayleigh_cd (U : Matrix d d ℂ) (g : d → ℝ) (v : d → ℂ) :
    (star v ⬝ᵥ (cd U (fun i => (g i : ℂ)) *ᵥ v)).re = ∑ i, g i * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
  unfold cd
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma cd_one (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) :
    cd U (fun _ => ((1 : ℝ) : ℂ)) = 1 := by
  unfold cd
  simp only [Complex.ofReal_one]
  rw [show (diagonal fun _ : d => (1 : ℂ)) = 1 from rfl, Matrix.mul_one, unitary_mul_conj hU]

lemma unit_sum (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (v : d → ℂ)
    (hv : star v ⬝ᵥ v = 1) : ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 = 1 := by
  have h := rayleigh_cd U (fun _ => 1) v
  rw [cd_one U hU, Matrix.one_mulVec, hv] at h
  simpa using h.symm

/-- The `i`-th column of `U`. -/
lemma col_props (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (i : d) :
    star (U *ᵥ Pi.single i 1) ⬝ᵥ (U *ᵥ Pi.single i 1) = 1 ∧
      Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
  have h2 : Uᴴ *ᵥ (U *ᵥ Pi.single i 1) = Pi.single i 1 := by
    rw [Matrix.mulVec_mulVec, conj_mul_unitary hU, Matrix.one_mulVec]
  refine ⟨?_, h2⟩
  rw [Matrix.dotProduct_mulVec]
  have h : star (U *ᵥ Pi.single i 1) ᵥ* U = star (Pi.single i (1 : ℂ)) := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, conj_mul_unitary hU, Matrix.vecMul_one]
  rw [h]
  simp [dotProduct, Pi.single_apply]

lemma rayleigh_col (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (g : d → ℝ) (i : d) :
    g i ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
  obtain ⟨h1, h2⟩ := col_props U hU i
  refine ⟨U *ᵥ Pi.single i 1, h1, ?_⟩
  rw [rayleigh_cd, h2]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma seminorm_ind (U : Matrix d d ℂ) (hU : U ∈ unitaryGroup d ℂ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (c : ℝ) :
    specSeminorm (cd U (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ))) = |c| := by
  obtain ⟨g, hg⟩ : ∃ g : d → ℝ, g = fun i => if i ∈ I₁ then c else 0 := ⟨_, rfl⟩
  rw [show (fun i => ((if i ∈ I₁ then c else 0 : ℝ) : ℂ)) = fun i => (g i : ℂ) by rw [hg]]
  have hval : ∀ r ∈ rayleighSet (cd U (fun i => (g i : ℂ))),
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ r = c * t := by
    rintro r ⟨v, hv, rfl⟩
    refine ⟨∑ i, (if i ∈ I₁ then 1 else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2, ?_, ?_, ?_⟩
    · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    · calc ∑ i, (if i ∈ I₁ then (1 : ℝ) else 0) * ‖(Uᴴ *ᵥ v) i‖ ^ 2
            ≤ ∑ i, ‖(Uᴴ *ᵥ v) i‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              by_cases hi : i ∈ I₁
              · rw [if_pos hi, one_mul]
              · rw [if_neg hi, zero_mul]; positivity
        _ = 1 := unit_sum U hU v hv
    · rw [rayleigh_cd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hg]
      beta_reduce
      split_ifs <;> ring
  obtain ⟨i₁, hi₁⟩ := hI₁
  obtain ⟨i₀, hi₀⟩ := hI₀
  have hm1 : c ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₁
    simpa [hg, hi₁] using this
  have hm0 : (0 : ℝ) ∈ rayleighSet (cd U (fun i => (g i : ℂ))) := by
    have := rayleigh_col U hU g i₀
    have hi₀' : i₀ ∉ I₁ := Finset.mem_compl.mp hi₀
    simpa [hg, hi₀'] using this
  unfold specSeminorm lamMax lamMin
  rcases le_total 0 c with hc | hc
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      positivity
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonneg hc, sub_zero]
  · have hmax : IsGreatest (rayleighSet (cd U (fun i => (g i : ℂ)))) 0 := by
      refine ⟨hm0, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    have hmin : IsLeast (rayleighSet (cd U (fun i => (g i : ℂ)))) c := by
      refine ⟨hm1, fun r hr => ?_⟩
      obtain ⟨t, ht0, ht1, rfl⟩ := hval r hr
      nlinarith
    rw [hmax.csSup_eq, hmin.csInf_eq, abs_of_nonpos hc, zero_sub]

lemma sqrt_exp_div (a Z : ℝ) (hZ : 0 < Z) :
    Real.sqrt (Real.exp a / Z) = Real.exp (a / 2) / Real.sqrt Z := by
  rw [Real.sqrt_div' _ hZ.le]
  congr 1
  rw [show Real.exp a = Real.exp (a / 2) * Real.exp (a / 2) by rw [← Real.exp_add]; ring_nf]
  exact Real.sqrt_mul_self (Real.exp_pos _).le

lemma sum_split (I₁ : Finset d) (w : d → ℝ) (c : ℝ) :
    ∑ i, w i * (if i ∈ I₁ then c else 1) = ∑ i ∈ I₁ᶜ, w i + (∑ i ∈ I₁, w i) * c := by
  rw [← Finset.sum_compl_add_sum I₁, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_neg (Finset.mem_compl.mp hi), mul_one]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [if_pos hi]

lemma real_part (q₀ q₁ X Y₁ Y₂ : ℝ) (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hY₁ : 0 < Y₁)
    (hY₂ : 0 < Y₂) :
    (q₀ + q₁ * X) / (Real.sqrt (q₀ + q₁ * Y₁) * Real.sqrt (q₀ + q₁ * Y₂)) =
      (q₀ / (q₀ + q₁) + (1 - q₀ / (q₀ + q₁)) * X) /
        (Real.sqrt (q₀ / (q₀ + q₁) + (1 - q₀ / (q₀ + q₁)) * Y₁) *
          Real.sqrt (q₀ / (q₀ + q₁) + (1 - q₀ / (q₀ + q₁)) * Y₂)) := by
  have hS : 0 < q₀ + q₁ := by linarith
  have h1 : ∀ Y : ℝ, q₀ / (q₀ + q₁) + (1 - q₀ / (q₀ + q₁)) * Y = (q₀ + q₁ * Y) / (q₀ + q₁) := by
    intro Y
    field_simp
    ring
  rw [h1, h1, h1, Real.sqrt_div' _ hS.le, Real.sqrt_div' _ hS.le]
  have hsS : Real.sqrt (q₀ + q₁) * Real.sqrt (q₀ + q₁) = q₀ + q₁ := Real.mul_self_sqrt hS.le
  have hS' : 0 < Real.sqrt (q₀ + q₁) := Real.sqrt_pos.mpr hS
  have hZ1 : 0 < Real.sqrt (q₀ + q₁ * Y₁) := Real.sqrt_pos.mpr (by positivity)
  have hZ2 : 0 < Real.sqrt (q₀ + q₁ * Y₂) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  rw [Real.sq_sqrt hS.le]

end E8Aux

open E8Aux in
theorem solution {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β) (Hbar : Matrix d d ℂ)
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : d → ℝ)
    (hH : Hbar = U * Matrix.diagonal (fun i => (E i : ℂ)) * Uᴴ) (I₁ : Finset d)
    (hI₁ : I₁.Nonempty) (hI₀ : I₁ᶜ.Nonempty) (δ : ℝ) (hδ : 0 < δ) (α : ℝ) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    let κ : Matrix d d ℂ :=
      (δ : ℂ) • (U * Matrix.diagonal (fun i => if i ∈ I₁ then (1 : ℂ) else 0) * Uᴴ)
    let H₁ := Hbar + (α : ℂ) • κ
    let H₂ := Hbar - ((1 - α : ℝ) : ℂ) • κ
    let q₀ := ∑ i ∈ I₁ᶜ, Real.exp (-β * E i)
    let q₁ := ∑ i ∈ I₁, Real.exp (-β * E i)
    let ps := q₀ / (q₀ + q₁)
    let F : ℝ := (ps + (1 - ps) * Real.exp ((1 - 2 * α) * β * δ / 2)) /
      (Real.sqrt (ps + (1 - ps) * Real.exp (-α * β * δ)) *
        Real.sqrt (ps + (1 - ps) * Real.exp ((1 - α) * β * δ)))
    (H₁ ∈ hermBall Hbar δ ∧ H₂ ∈ hermBall Hbar δ ∧ specSeminorm (H₁ - H₂) = δ) ∧
    Real.sqrt (WildeQIT.fidelity (gibbs β H₁) (gibbs β H₂)) = F ∧
    ∀ ε : ℝ, ((((1 / (β * δ)) * (2 * Real.arccos F - 4 * ε)) : ℝ) : EReal) ≤
      chiBall β Hbar δ ε := by
  intro κ H₁ H₂ q₀ q₁ ps F
  have hHbar : Hbar = cd U (fun i => ((E i : ℝ) : ℂ)) := hH
  have hκ : κ = cd U (fun i => ((if i ∈ I₁ then δ else 0 : ℝ) : ℂ)) := by
    show (δ : ℂ) • cd U (fun i => if i ∈ I₁ then (1 : ℂ) else 0) = _
    rw [cd_smul]
    congr 1
    ext i
    split_ifs <;> simp
  have hH₁ : H₁ = cd U (fun i => ((E i + (if i ∈ I₁ then α * δ else 0) : ℝ) : ℂ)) := by
    show Hbar + (α : ℂ) • κ = _
    rw [hHbar, hκ, cd_smul, cd_add]
    congr 1
    ext i
    split_ifs <;> push_cast <;> ring
  have hH₂ : H₂ = cd U (fun i => ((E i + (if i ∈ I₁ then -((1 - α) * δ) else 0) : ℝ) : ℂ)) := by
    show Hbar - ((1 - α : ℝ) : ℂ) • κ = _
    rw [hHbar, hκ, cd_smul, cd_sub]
    congr 1
    ext i
    split_ifs <;> push_cast <;> ring
  have hH₁m : H₁ - Hbar = cd U (fun i => ((if i ∈ I₁ then α * δ else 0 : ℝ) : ℂ)) := by
    rw [hH₁, hHbar, cd_sub]
    congr 1
    ext i
    split_ifs <;> push_cast <;> ring
  have hH₂m : H₂ - Hbar = cd U (fun i => ((if i ∈ I₁ then -((1 - α) * δ) else 0 : ℝ) : ℂ)) := by
    rw [hH₂, hHbar, cd_sub]
    congr 1
    ext i
    split_ifs <;> push_cast <;> ring
  have hH₁₂ : H₁ - H₂ = cd U (fun i => ((if i ∈ I₁ then δ else 0 : ℝ) : ℂ)) := by
    rw [hH₁, hH₂, cd_sub]
    congr 1
    ext i
    split_ifs <;> push_cast <;> ring
  -- part (a)
  have ha1 : H₁ ∈ hermBall Hbar δ := by
    refine ⟨?_, ?_⟩
    · rw [hH₁]; exact cd_isHermitian U _
    · rw [hH₁m, seminorm_ind U hU I₁ hI₁ hI₀, abs_of_nonneg (by positivity)]
      nlinarith
  have ha2 : H₂ ∈ hermBall Hbar δ := by
    refine ⟨?_, ?_⟩
    · rw [hH₂]; exact cd_isHermitian U _
    · rw [hH₂m, seminorm_ind U hU I₁ hI₁ hI₀, abs_of_nonpos (by nlinarith)]
      nlinarith
  have ha3 : specSeminorm (H₁ - H₂) = δ := by
    rw [hH₁₂, seminorm_ind U hU I₁ hI₁ hI₀, abs_of_pos hδ]
  -- part (b)
  have hq₀ : 0 < q₀ := Finset.sum_pos (fun i _ => Real.exp_pos _) hI₀
  have hq₁ : 0 < q₁ := Finset.sum_pos (fun i _ => Real.exp_pos _) hI₁
  have hexp1 : ∀ i, Real.exp (-β * (E i + (if i ∈ I₁ then α * δ else 0))) =
      Real.exp (-β * E i) * (if i ∈ I₁ then Real.exp (-α * β * δ) else 1) := by
    intro i
    split_ifs
    · rw [← Real.exp_add]; ring_nf
    · simp
  have hexp2 : ∀ i, Real.exp (-β * (E i + (if i ∈ I₁ then -((1 - α) * δ) else 0))) =
      Real.exp (-β * E i) * (if i ∈ I₁ then Real.exp ((1 - α) * β * δ) else 1) := by
    intro i
    split_ifs
    · rw [← Real.exp_add]; ring_nf
    · simp
  have hexp3 : ∀ i, Real.exp (-β * (E i + (if i ∈ I₁ then α * δ else 0)) / 2 +
      -β * (E i + (if i ∈ I₁ then -((1 - α) * δ) else 0)) / 2) =
      Real.exp (-β * E i) * (if i ∈ I₁ then Real.exp ((1 - 2 * α) * β * δ / 2) else 1) := by
    intro i
    split_ifs
    · rw [← Real.exp_add]; ring_nf
    · ring_nf
  have hZ1 : ∑ j, Real.exp (-β * (E j + (if j ∈ I₁ then α * δ else 0))) =
      q₀ + q₁ * Real.exp (-α * β * δ) := by
    simp only [hexp1]
    rw [sum_split]
  have hZ2 : ∑ j, Real.exp (-β * (E j + (if j ∈ I₁ then -((1 - α) * δ) else 0))) =
      q₀ + q₁ * Real.exp ((1 - α) * β * δ) := by
    simp only [hexp2]
    rw [sum_split]
  have hZ1pos : 0 < q₀ + q₁ * Real.exp (-α * β * δ) := by positivity
  have hZ2pos : 0 < q₀ + q₁ * Real.exp ((1 - α) * β * δ) := by positivity
  have hsq1 : CFC.sqrt (gibbs β H₁) = cd U (fun i => ((Real.sqrt
      (Real.exp (-β * (E i + (if i ∈ I₁ then α * δ else 0))) /
        (q₀ + q₁ * Real.exp (-α * β * δ))) : ℝ) : ℂ)) := by
    rw [hH₁, gibbs_cd hU, hZ1, cd_sqrt hU _ (fun i => by positivity)]
  have hsq2 : CFC.sqrt (gibbs β H₂) = cd U (fun i => ((Real.sqrt
      (Real.exp (-β * (E i + (if i ∈ I₁ then -((1 - α) * δ) else 0))) /
        (q₀ + q₁ * Real.exp ((1 - α) * β * δ))) : ℝ) : ℂ)) := by
    rw [hH₂, gibbs_cd hU, hZ2, cd_sqrt hU _ (fun i => by positivity)]
  have hroot : WildeQIT.rootFidelity (gibbs β H₁) (gibbs β H₂) =
      (q₀ + q₁ * Real.exp ((1 - 2 * α) * β * δ / 2)) /
        (Real.sqrt (q₀ + q₁ * Real.exp (-α * β * δ)) *
          Real.sqrt (q₀ + q₁ * Real.exp ((1 - α) * β * δ))) := by
    unfold WildeQIT.rootFidelity
    rw [hsq1, hsq2, cd_mul hU]
    simp only [← Complex.ofReal_mul]
    rw [traceNorm_cd hU _ (fun i => by positivity)]
    simp only [sqrt_exp_div _ _ hZ1pos, sqrt_exp_div _ _ hZ2pos]
    have : ∀ i, Real.exp (-β * (E i + (if i ∈ I₁ then α * δ else 0)) / 2) /
        Real.sqrt (q₀ + q₁ * Real.exp (-α * β * δ)) *
        (Real.exp (-β * (E i + (if i ∈ I₁ then -((1 - α) * δ) else 0)) / 2) /
          Real.sqrt (q₀ + q₁ * Real.exp ((1 - α) * β * δ))) =
        Real.exp (-β * E i) * (if i ∈ I₁ then Real.exp ((1 - 2 * α) * β * δ / 2) else 1) /
          (Real.sqrt (q₀ + q₁ * Real.exp (-α * β * δ)) *
            Real.sqrt (q₀ + q₁ * Real.exp ((1 - α) * β * δ))) := by
      intro i
      rw [← hexp3, Real.exp_add]
      ring
    simp only [this]
    rw [← Finset.sum_div, sum_split]
  have hb : Real.sqrt (WildeQIT.fidelity (gibbs β H₁) (gibbs β H₂)) = F := by
    rw [WildeQIT.fidelity, hroot, Real.sqrt_sq (by positivity)]
    exact real_part q₀ q₁ _ _ _ hq₀ hq₁ (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨⟨ha1, ha2, ha3⟩, hb, ?_⟩
  -- part (c)
  intro ε
  have hne : specSeminorm (H₁ - H₂) ≠ 0 := by rw [ha3]; exact hδ.ne'
  have hterm : ((((1 / (β * δ)) * (2 * Real.arccos F - 4 * ε)) : ℝ) : EReal) =
      (((2 * buresAngle (gibbs β H₁) (gibbs β H₂) - 4 * ε) /
        (β * specSeminorm (H₁ - H₂)) : ℝ) : EReal) := by
    congr 1
    rw [buresAngle, hb, ha3]
    field_simp
  rw [hterm]
  exact le_iSup₂_of_le H₁ ha1 (le_iSup₂_of_le H₂ ha2 (le_iSup_of_le hne le_rfl))
