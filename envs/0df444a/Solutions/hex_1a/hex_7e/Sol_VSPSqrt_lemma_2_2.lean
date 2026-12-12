-- Prove2me | solution 1 for VSPSqrt.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T22:20:14.00447+00:00
-- url     : https://prove2.me/submissions/2794ba5a-a1d1-4e4d-9d95-56fed2116ae4

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

namespace VSPSqrt.Lemma22Aux

open VSPSqrt

/-! ### Functions with all finite moments -/

/-- `f` has all (natural) moments. -/
def AM {X : Type*} [MeasurableSpace X] (ρ : Measure X) {E : Type*} [NormedAddCommGroup E]
    (f : X → E) : Prop :=
  ∀ p : ℕ, MemLp f p ρ

section AMsec
variable {X : Type*} [MeasurableSpace X] {ρ : Measure X}

instance holder2 (p : ℕ) :
    ENNReal.HolderTriple ((2 * p : ℕ) : ℝ≥0∞) ((2 * p : ℕ) : ℝ≥0∞) (p : ℝ≥0∞) := by
  constructor
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have h2 : ((2 * p : ℕ) : ℝ≥0∞) = 2 * (p : ℝ≥0∞) := by push_cast; ring
    rw [h2, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]

lemma AM.integrable {E : Type*} [NormedAddCommGroup E] {f : X → E} (h : AM ρ f) :
    Integrable f ρ := by
  have := h 1
  rw [Nat.cast_one] at this
  exact memLp_one_iff_integrable.1 this

lemma AM.mul {𝕜 : Type*} [NormedRing 𝕜] {f g : X → 𝕜} (hf : AM ρ f) (hg : AM ρ g) :
    AM ρ (fun x => f x * g x) := by
  intro p
  exact (hg (2 * p)).mul' (hf (2 * p))

lemma AM.add {E : Type*} [NormedAddCommGroup E] {f g : X → E} (hf : AM ρ f) (hg : AM ρ g) :
    AM ρ (fun x => f x + g x) := fun p => (hf p).add (hg p)

lemma AM.sub {E : Type*} [NormedAddCommGroup E] {f g : X → E} (hf : AM ρ f) (hg : AM ρ g) :
    AM ρ (fun x => f x - g x) := fun p => (hf p).sub (hg p)

lemma AM.const [IsFiniteMeasure ρ] {E : Type*} [NormedAddCommGroup E] (c : E) :
    AM ρ (fun _ : X => c) := fun _ => memLp_const c

lemma AM.const_mul [IsFiniteMeasure ρ] {𝕜 : Type*} [NormedRing 𝕜] {f : X → 𝕜} (c : 𝕜)
    (hf : AM ρ f) : AM ρ (fun x => c * f x) := (AM.const c).mul hf

lemma AM.sum {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure ρ] {ι : Type*} (s : Finset ι)
    {f : ι → X → E} (hf : ∀ i ∈ s, AM ρ (f i)) : AM ρ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AM.const (ρ := ρ) (0 : E)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AM.prod {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {ι : Type*} (s : Finset ι)
    {f : ι → X → 𝕜} (hf : ∀ i ∈ s, AM ρ (f i)) : AM ρ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AM.const (ρ := ρ) (1 : 𝕜)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AM.mprod {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {ι : Type*} (A : Multiset ι)
    {f : ι → X → 𝕜} (hf : ∀ i, AM ρ (f i)) : AM ρ (fun x => (A.map (fun i => f i x)).prod) := by
  induction A using Multiset.induction_on with
  | empty => simpa using AM.const (ρ := ρ) (1 : 𝕜)
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf a).mul ih

lemma AM.pow {𝕜 : Type*} [NormedCommRing 𝕜] [IsFiniteMeasure ρ] {f : X → 𝕜} (hf : AM ρ f)
    (m : ℕ) : AM ρ (fun x => f x ^ m) := by
  have := AM.prod (Finset.range m) (f := fun _ => f) (fun _ _ => hf)
  simpa using this

lemma AM.ofReal {f : X → ℝ} (hf : AM ρ f) : AM ρ (fun x => (f x : ℂ)) := fun p => (hf p).ofReal

lemma AM.comp {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {E : Type*} [NormedAddCommGroup E]
    {f : X → E} (hf : AM ρ f) {g : Y → X} (hg : MeasurePreserving g ν ρ) :
    AM ν (fun y => f (g y)) := fun p => (hf p).comp_measurePreserving hg

/-- Evaluations of complex polynomials at coordinates with all moments have all moments. -/
lemma AM.eval [IsFiniteMeasure ρ] {ι : Type*} [Fintype ι] {x : ι → X → ℂ} (hx : ∀ i, AM ρ (x i))
    (P : MvPolynomial ι ℂ) : AM ρ (fun ω => MvPolynomial.eval (fun i => x i ω) P) := by
  simp_rw [MvPolynomial.eval_eq']
  exact AM.sum _ fun s _ => AM.const_mul _ (AM.prod _ fun i _ => (hx i).pow _)

end AMsec

/-! ### Rotation invariance -/

section Rot
variable {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω]

/-- Rotation of a pair by angle `θ`. -/
noncomputable def rot (θ : ℝ) (q : Ω × Ω) : Ω × Ω :=
  (Real.cos θ • q.1 - Real.sin θ • q.2, Real.sin θ • q.1 + Real.cos θ • q.2)

/-- `μ ⊗ μ` is invariant under all rotations. -/
def RotInv [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ θ : ℝ, MeasurePreserving (rot θ) (μ.prod μ) (μ.prod μ)

end Rot

lemma rotInv_gaussianReal : RotInv (gaussianReal 0 1) := by
  intro θ
  let ψ : ℝ × ℝ ≃ᵐ ℂ := Complex.measurableEquivRealProd.symm
  have hψ : MeasurePreserving ψ ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (stdGaussian ℂ) := by
    refine ⟨ψ.measurable, ?_⟩
    rw [stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
    have h2 := measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)
    rw [← h2.map_eq, Measure.map_map ψ.measurable h2.measurable]
    congr 1
    funext x
    apply Complex.ext <;> simp [ψ, Fin.sum_univ_two, Complex.measurableEquivRealProd_symm_apply]
  have hR : MeasurePreserving (fun z : ℂ => Complex.exp (θ * I) * z) (stdGaussian ℂ)
      (stdGaussian ℂ) := by
    refine ⟨by fun_prop, ?_⟩
    have := stdGaussian_map (E := ℂ) (rotation (Circle.exp θ))
    convert this using 2
    funext z
    simp [rotation_apply, Circle.coe_exp]
  have hc : (rot θ : ℝ × ℝ → ℝ × ℝ) = ψ.symm ∘ (fun z : ℂ => Complex.exp (θ * I) * z) ∘ ψ := by
    funext q
    simp only [rot, Function.comp_apply, ψ, MeasurableEquiv.symm_symm,
      Complex.measurableEquivRealProd_apply, Complex.measurableEquivRealProd_symm_apply,
      smul_eq_mul]
    rw [Complex.exp_mul_I]
    ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin] <;> ring
  rw [hc]
  exact (hψ.symm ψ).comp (hR.comp hψ)

lemma rotInv_pi {Ω₀ : Type*} [AddCommGroup Ω₀] [Module ℝ Ω₀] [MeasurableSpace Ω₀]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀] (h : RotInv μ₀) (ι : Type*) [Fintype ι] :
    RotInv (Measure.pi fun _ : ι => μ₀) := by
  intro θ
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω₀ Ω₀ ι
  have he := measurePreserving_arrowProdEquivProdArrow Ω₀ Ω₀ ι (fun _ => μ₀) (fun _ => μ₀)
  have hF := measurePreserving_pi (fun _ : ι => μ₀.prod μ₀) (fun _ => μ₀.prod μ₀)
    (fun _ => h θ)
  have hc : (rot θ : (ι → Ω₀) × (ι → Ω₀) → _) = e ∘ (fun a i => rot θ (a i)) ∘ e.symm := by
    funext q; rfl
  rw [hc]
  exact he.comp (hF.comp (he.symm e))

lemma rotInv_map {Ω Ω' : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
    [AddCommGroup Ω'] [Module ℝ Ω'] [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : RotInv μ) (L : Ω →ₗ[ℝ] Ω') (hL : Measurable L)
    (hrot : ∀ θ, Measurable (rot θ : Ω' × Ω' → Ω' × Ω')) : RotInv (μ.map L) := by
  intro θ
  refine ⟨hrot θ, ?_⟩
  have hLL : Measurable (Prod.map L L) := hL.prodMap hL
  rw [Measure.map_prod_map μ μ hL hL, Measure.map_map (hrot θ) hLL]
  have hc : (rot θ) ∘ Prod.map L L = Prod.map L L ∘ rot θ := by
    funext q; simp [rot, Prod.map]
  rw [hc, ← Measure.map_map hLL (h θ).measurable, (h θ).map_eq]

lemma rotInv_gaussVec (n : ℕ) : RotInv (gaussVec n) := by
  unfold gaussVec
  rw [← map_pi_eq_stdGaussian]
  have := rotInv_map (rotInv_pi rotInv_gaussianReal (Fin n))
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap (by
      change Measurable (WithLp.toLp 2 : (Fin n → ℝ) → _); fun_prop)
    (by intro θ; unfold rot; fun_prop)
  exact this

/-- `symOfRaw` as a linear map. -/
noncomputable def symL (n : ℕ) : (Fin n → Fin n → ℝ) →ₗ[ℝ] Mat n where
  toFun := symOfRaw n
  map_add' g h := by
    funext i j; simp only [symOfRaw, Pi.add_apply, Matrix.add_apply]; split_ifs <;> ring
  map_smul' c g := by
    funext i j; simp only [symOfRaw, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply]; split_ifs <;> ring

lemma measurable_symOfRaw (n : ℕ) : Measurable (symOfRaw n) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [symOfRaw]
  split_ifs <;> fun_prop

lemma measurable_entry (n : ℕ) (i j : Fin n) : Measurable (fun G : Mat n => G i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_rot_mat (n : ℕ) (θ : ℝ) : Measurable (rot θ : Mat n × Mat n → _) := by
  refine Measurable.prodMk ?_ ?_ <;>
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  · change Measurable fun q : Mat n × Mat n => Real.cos θ * q.1 i j - Real.sin θ * q.2 i j
    exact (((measurable_entry n i j).comp measurable_fst).const_mul _).sub
      (((measurable_entry n i j).comp measurable_snd).const_mul _)
  · change Measurable fun q : Mat n × Mat n => Real.sin θ * q.1 i j + Real.cos θ * q.2 i j
    exact (((measurable_entry n i j).comp measurable_fst).const_mul _).add
      (((measurable_entry n i j).comp measurable_snd).const_mul _)

lemma rotInv_goe (n : ℕ) : RotInv (goe n) := by
  unfold goe
  have := rotInv_map (rotInv_pi (rotInv_pi rotInv_gaussianReal (Fin n)) (Fin n))
    (symL n) (measurable_symOfRaw n) (measurable_rot_mat n)
  exact this

/-! ### The orthogonality lemma -/

lemma prod_toMultiset_map {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (s : ι →₀ ℕ) : ((Finsupp.toMultiset s).map f).prod = ∏ i, f i ^ s i := by
  rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp_rw [Finsupp.count_toMultiset]
  exact Finset.prod_subset (Finset.subset_univ _)
    (fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

section GLsec
variable {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} (x : ι → Ω →ₗ[ℝ] ℝ)

/-- `w_i = x_i(Y) + i x_i(Z)`. -/
def wc (i : ι) (q : Ω × Ω) : ℂ := (x i q.1 : ℂ) + I * (x i q.2 : ℂ)
/-- `w̄_i = x_i(Y) - i x_i(Z)`. -/
def wb (i : ι) (q : Ω × Ω) : ℂ := (x i q.1 : ℂ) - I * (x i q.2 : ℂ)
/-- `x_i(Y)`. -/
def yc (i : ι) (q : Ω × Ω) : ℂ := (x i q.1 : ℂ)

/-- The monomial `w^A w̄^B Y^C`. -/
def mon (A B C : Multiset ι) (q : Ω × Ω) : ℂ :=
  (A.map (fun i => wc x i q)).prod * (B.map (fun i => wb x i q)).prod *
    (C.map (fun i => yc x i q)).prod

variable {x}

lemma AM_fst {i : ι} (hm : AM μ (x i)) : AM (μ.prod μ) (fun q : Ω × Ω => (x i q.1 : ℂ)) :=
  (hm.comp (measurePreserving_fst (μ := μ) (ν := μ))).ofReal

lemma AM_snd {i : ι} (hm : AM μ (x i)) : AM (μ.prod μ) (fun q : Ω × Ω => (x i q.2 : ℂ)) :=
  (hm.comp (measurePreserving_snd (μ := μ) (ν := μ))).ofReal

lemma AM_wc (hm : ∀ i, AM μ (x i)) (i : ι) : AM (μ.prod μ) (wc x i) :=
  (AM_fst (hm i)).add ((AM_snd (hm i)).const_mul I)

lemma AM_mon (hm : ∀ i, AM μ (x i)) (A B C : Multiset ι) : AM (μ.prod μ) (mon x A B C) := by
  unfold mon
  refine ((AM.mprod A fun i => ?_).mul (AM.mprod B fun i => ?_)).mul (AM.mprod C fun i => ?_)
  · exact (AM_fst (hm i)).add ((AM_snd (hm i)).const_mul I)
  · exact (AM_fst (hm i)).sub ((AM_snd (hm i)).const_mul I)
  · exact AM_fst (hm i)

lemma wc_rot (θ : ℝ) (i : ι) (q : Ω × Ω) :
    wc x i (rot θ q) = ((Real.cos θ : ℂ) + Real.sin θ * I) * wc x i q := by
  simp only [wc, rot, map_sub, map_add, map_smul, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; rw [I_sq]; ring

lemma wb_rot (θ : ℝ) (i : ι) (q : Ω × Ω) :
    wb x i (rot θ q) = ((Real.cos θ : ℂ) - Real.sin θ * I) * wb x i q := by
  simp only [wb, rot, map_sub, map_add, map_smul, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_mul]
  ring_nf; rw [I_sq]; ring

lemma rot_factor (a b : ℕ) (h : b < a) :
    let θ : ℝ := Real.pi / ((a - b : ℕ) : ℝ)
    ((Real.cos θ : ℂ) + Real.sin θ * I) ^ a * ((Real.cos θ : ℂ) - Real.sin θ * I) ^ b = -1 := by
  intro θ
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  have hd : d ≠ 0 := by omega
  have hab : b + d - b = d := by omega
  have h1 : ((Real.cos θ : ℂ) + Real.sin θ * I) * ((Real.cos θ : ℂ) - Real.sin θ * I) = 1 := by
    have : ((Real.cos θ : ℂ) + Real.sin θ * I) * ((Real.cos θ : ℂ) - Real.sin θ * I)
        = ((Real.cos θ ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; rw [I_sq]; ring
    rw [this, Real.cos_sq_add_sin_sq]; simp
  rw [pow_add, mul_assoc, mul_comm (_ ^ d), ← mul_assoc, ← mul_pow, h1, one_pow, one_mul]
  rw [Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos_add_sin_mul_I_pow]
  have : (d : ℂ) * (θ : ℂ) = (Real.pi : ℂ) := by
    simp only [θ, hab]
    push_cast
    field_simp
  rw [this, Complex.cos_pi, Complex.sin_pi]; simp

variable (hrot : RotInv μ) (hm : ∀ i, AM μ (x i))
include hrot hm

lemma integral_mon_base (A B : Multiset ι) (h : B.card < A.card) :
    ∫ q, mon x A B 0 q ∂(μ.prod μ) = 0 := by
  set θ : ℝ := Real.pi / ((A.card - B.card : ℕ) : ℝ)
  have hint := (AM_mon hm A B 0).integrable
  have h1 : ∫ q, mon x A B 0 q ∂(μ.prod μ) = ∫ q, mon x A B 0 (rot θ q) ∂(μ.prod μ) := by
    conv_lhs => rw [← (hrot θ).map_eq]
    rw [integral_map (hrot θ).measurable.aemeasurable]
    rw [(hrot θ).map_eq]; exact hint.aestronglyMeasurable
  have h2 : ∀ q, mon x A B 0 (rot θ q) = -mon x A B 0 q := by
    intro q
    simp only [mon, wc_rot, wb_rot, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, Multiset.map_zero, Multiset.prod_zero, mul_one]
    have := rot_factor A.card B.card h
    simp only at this
    linear_combination (A.map fun i => wc x i q).prod * (B.map fun i => wb x i q).prod * this
  have h3 : ∫ q, mon x A B 0 q ∂(μ.prod μ) = -∫ q, mon x A B 0 q ∂(μ.prod μ) := by
    calc _ = ∫ q, mon x A B 0 (rot θ q) ∂(μ.prod μ) := h1
      _ = ∫ q, -mon x A B 0 q ∂(μ.prod μ) := by simp_rw [h2]
      _ = _ := integral_neg _
  linear_combination h3 / 2

lemma integral_mon (C : Multiset ι) : ∀ A B : Multiset ι, (C.card : ℤ) < A.card - B.card →
    ∫ q, mon x A B C q ∂(μ.prod μ) = 0 := by
  induction C using Multiset.induction_on with
  | empty =>
    intro A B h
    exact integral_mon_base hrot hm A B (by simp at h; omega)
  | cons c C ih =>
    intro A B h
    have hpt : ∀ q, mon x A B (c ::ₘ C) q =
        (1/2 : ℂ) * mon x (c ::ₘ A) B C q + (1/2 : ℂ) * mon x A (c ::ₘ B) C q := by
      intro q
      simp only [mon, Multiset.map_cons, Multiset.prod_cons, yc, wc, wb]
      ring
    simp_rw [hpt]
    rw [integral_add ((AM_mon hm _ _ _).const_mul _).integrable
        ((AM_mon hm _ _ _).const_mul _).integrable,
      integral_const_mul, integral_const_mul, ih _ _ (by simp at h ⊢; omega),
      ih _ _ (by simp at h ⊢; omega)]
    simp

/-- The general orthogonality lemma: `𝔼[w^A P(Y)] = 0` if `deg P < |A|`. -/
lemma orth [Fintype ι] (A : Multiset ι) (P : MvPolynomial ι ℂ) (hP : P.totalDegree < A.card) :
    ∫ q, (A.map (fun i => wc x i q)).prod * MvPolynomial.eval (fun i => yc x i q) P
      ∂(μ.prod μ) = 0 := by
  classical
  simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun s hs => ?_
    have hpt : ∀ q, (A.map (fun i => wc x i q)).prod *
        (MvPolynomial.coeff s P * ∏ i, yc x i q ^ s i)
        = MvPolynomial.coeff s P * mon x A 0 (Finsupp.toMultiset s) q := by
      intro q
      simp only [mon, prod_toMultiset_map, Multiset.map_zero, Multiset.prod_zero, mul_one]
      ring
    simp_rw [hpt]
    rw [integral_const_mul, integral_mon hrot hm, mul_zero]
    have := MvPolynomial.le_totalDegree hs
    rw [Finsupp.card_toMultiset]
    simp only [Multiset.card_zero, Nat.cast_zero, sub_zero]
    have h2 : (s.sum fun _ e => e) = s.sum (fun _ => id) := rfl
    omega
  · intro s _
    exact ((AM.mprod A fun i => AM_wc hm i).mul
      (AM.const_mul _ (AM.prod _ fun i _ => (AM_fst (hm i)).pow _))).integrable

end GLsec

/-! ### Polynomial representation of Hermite-type integrals -/

lemma totalDegree_map_le {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (p : MvPolynomial σ R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset _ _)

lemma ofReal_eval {σ : Type*} (f : σ → ℝ) (p : MvPolynomial σ ℝ) :
    ((MvPolynomial.eval f p : ℝ) : ℂ) =
      MvPolynomial.eval (fun i => (f i : ℂ)) (MvPolynomial.map Complex.ofRealHom p) := by
  rw [MvPolynomial.eval_map]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma poly_rep {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {ι J : Type*} [Fintype J] (xr : ι → X → ℝ) (hxr : ∀ i, AM ν (xr i)) (idx : J → ι) :
    ∃ P : MvPolynomial ι ℂ, P.totalDegree ≤ Fintype.card J ∧
      ∀ u : ι → ℝ, ∫ ω, ∏ j, ((u (idx j) : ℂ) + I * (xr (idx j) ω : ℂ)) ∂ν =
        MvPolynomial.eval (fun i => (u i : ℂ)) P := by
  classical
  refine ⟨∑ S ∈ (Finset.univ : Finset J).powerset,
      MvPolynomial.C (∫ ω, ∏ j ∈ Finset.univ \ S, (I * (xr (idx j) ω : ℂ)) ∂ν) *
        ∏ j ∈ S, MvPolynomial.X (idx j), ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun S _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j ∈ S, (MvPolynomial.X (idx j) : MvPolynomial ι ℂ).totalDegree
        = ∑ j ∈ S, 1 := Finset.sum_congr rfl fun j _ => by rw [MvPolynomial.totalDegree_X]
      _ = S.card := by simp
      _ ≤ Fintype.card J := Finset.card_le_univ S
  · intro u
    simp_rw [Finset.prod_add]
    rw [integral_finsetSum]
    · simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [integral_const_mul]; ring
    · intro S _
      exact AM.integrable (AM.const_mul _ (AM.prod _ fun j _ => (hxr (idx j)).ofReal.const_mul I))

section App
variable {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {x : ι → Ω →ₗ[ℝ] ℝ}
  (hrot : RotInv μ) (hm : ∀ i, AM μ (x i))
include hm

lemma AM_ofReal_eval (p : MvPolynomial ι ℝ) :
    AM μ (fun ω => ((MvPolynomial.eval (fun i => x i ω) p : ℝ) : ℂ)) := by
  simp_rw [ofReal_eval]
  exact AM.eval (fun i => (hm i).ofReal) _

lemma app_integrable_prod {J : Type*} [Fintype J] (idx : J → ι) (p : MvPolynomial ι ℝ) :
    Integrable (fun q : Ω × Ω => (∏ j, ((x (idx j) q.1 : ℂ) + I * (x (idx j) q.2 : ℂ))) *
      ((MvPolynomial.eval (fun i => x i q.1) p : ℝ) : ℂ)) (μ.prod μ) :=
  ((AM.prod _ fun j _ => AM_wc hm (idx j)).mul
    ((AM_ofReal_eval hm p).comp (measurePreserving_fst (μ := μ) (ν := μ)))).integrable

lemma app_integrable {J : Type*} [Fintype J] (idx : J → ι) (p : MvPolynomial ι ℝ) :
    Integrable (fun ω => (∫ ω', ∏ j, ((x (idx j) ω : ℂ) + I * (x (idx j) ω' : ℂ)) ∂μ) *
      ((MvPolynomial.eval (fun i => x i ω) p : ℝ) : ℂ)) μ := by
  have := (app_integrable_prod hm idx p).integral_prod_left
  simp only at this
  simp_rw [integral_mul_const] at this
  exact this

include hrot in
lemma app_orth {J : Type*} [Fintype J] (idx : J → ι) (p : MvPolynomial ι ℝ)
    (hp : p.totalDegree < Fintype.card J) :
    ∫ ω, (∫ ω', ∏ j, ((x (idx j) ω : ℂ) + I * (x (idx j) ω' : ℂ)) ∂μ) *
      ((MvPolynomial.eval (fun i => x i ω) p : ℝ) : ℂ) ∂μ = 0 := by
  simp_rw [← integral_mul_const]
  rw [← integral_prod _ (app_integrable_prod hm idx p)]
  have h := orth hrot hm ((Finset.univ : Finset J).val.map idx)
    (MvPolynomial.map Complex.ofRealHom p)
    (lt_of_le_of_lt (totalDegree_map_le _ _) (by simpa using hp))
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  simp only [ofReal_eval, Multiset.map_map, Function.comp_def, ← Finset.prod_eq_multiset_prod]
  rfl

end App

/-! ### Negation invariance and realness -/

lemma neg_preserving {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h : RotInv μ) :
    MeasurePreserving (fun ω : Ω => -ω) μ μ := by
  have hfst : ∀ q : Ω × Ω, (rot Real.pi q).1 = -q.1 := by intro q; simp [rot]
  have hmeas : Measurable (fun ω : Ω => -ω) := by
    have : (fun ω : Ω => -ω) = (fun q => (rot Real.pi q).1) ∘ (fun ω : Ω => (ω, (0 : Ω))) := by
      funext ω; simp [hfst]
    rw [this]
    exact (measurable_fst.comp (h Real.pi).measurable).comp (measurable_id.prodMk measurable_const)
  refine ⟨hmeas, ?_⟩
  have h1 := congrArg (Measure.map Prod.fst) (h Real.pi).map_eq
  rw [Measure.map_map measurable_fst (h Real.pi).measurable, Measure.map_fst_prod] at h1
  have h2 : (Prod.fst ∘ rot Real.pi : Ω × Ω → Ω) = (fun ω : Ω => -ω) ∘ Prod.fst := by
    funext q; simp [hfst]
  rw [h2, ← Measure.map_map hmeas measurable_fst, Measure.map_fst_prod] at h1
  simpa using h1

section Real
variable {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} {x : ι → Ω →ₗ[ℝ] ℝ}
  (hrot : RotInv μ) (hm : ∀ i, AM μ (x i))
include hrot hm

lemma conj_herm {J : Type*} [Fintype J] (u : ι → ℝ) (idx : J → ι) :
    starRingEnd ℂ (∫ ω, ∏ j, ((u (idx j) : ℂ) + I * (x (idx j) ω : ℂ)) ∂μ) =
      ∫ ω, ∏ j, ((u (idx j) : ℂ) + I * (x (idx j) ω : ℂ)) ∂μ := by
  have hneg := neg_preserving hrot
  have hAM : AM μ (fun ω => ∏ j, ((u (idx j) : ℂ) + I * (x (idx j) ω : ℂ))) :=
    AM.prod _ fun j _ => (AM.const _).add (((hm (idx j)).ofReal).const_mul I)
  rw [← integral_conj]
  conv_rhs => rw [← hneg.map_eq]
  rw [integral_map hneg.measurable.aemeasurable (by rw [hneg.map_eq]; exact (hAM 1).1)]
  congr 1
  funext ω
  simp only [map_prod, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_neg,
    Complex.ofReal_neg]
  refine Finset.prod_congr rfl fun j _ => by ring

end Real

/-! ### Concrete coordinates -/

instance (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by unfold gaussVec; infer_instance

instance (n : ℕ) : IsProbabilityMeasure (goe n) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw n).aemeasurable

/-- The coordinate functional `y ↦ y a` on `Vec n`. -/
noncomputable def xv (n : ℕ) (a : Fin n) : Vec n →ₗ[ℝ] ℝ where
  toFun y := y a
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The entry functional `G ↦ G a b` on `Mat n`. -/
def xm (n : ℕ) (ij : Fin n × Fin n) : Mat n →ₗ[ℝ] ℝ where
  toFun G := G ij.1 ij.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma AM_xv (n : ℕ) (a : Fin n) : AM (gaussVec n) (xv n a) := by
  intro p
  have : IsGaussian (gaussVec n) := by unfold gaussVec; infer_instance
  exact IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj a) p (by simp)

lemma AM_xm (n : ℕ) (ij : Fin n × Fin n) : AM (goe n) (xm n ij) := by
  intro p
  unfold goe
  change MemLp (fun G : Mat n => G ij.1 ij.2) p _
  rw [memLp_map_measure_iff (measurable_entry n ij.1 ij.2).aestronglyMeasurable
    (measurable_symOfRaw n).aemeasurable]
  have hc : ∀ a b : Fin n, MemLp (fun g : Fin n → Fin n → ℝ => g a b) p
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
    intro a b
    have h1 := measurePreserving_eval (fun _ : Fin n => Measure.pi fun _ : Fin n =>
      gaussianReal 0 1) a
    have h2 := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) b
    exact ((memLp_id_gaussianReal' p (by simp)).comp_measurePreserving h2).comp_measurePreserving h1
  change MemLp (fun g => symOfRaw n g ij.1 ij.2) p _
  simp only [symOfRaw]
  split_ifs
  · exact (hc _ _).const_mul _
  · exact hc _ _
  · exact hc _ _

/-! ### The seven conjuncts -/

lemma conj_He (n r : ℕ) (y : Vec n) (i : Fin r → Fin n) :
    starRingEnd ℂ (hermiteTensor n r y i) = hermiteTensor n r y i :=
  conj_herm (x := xv n) (rotInv_gaussVec n) (AM_xv n) (fun a => y a) i

lemma conj_gHe (n k : ℕ) (G : Mat n) (idx : Fin k → Fin n × Fin n) :
    starRingEnd ℂ (goeHermiteTensor n k G idx) = goeHermiteTensor n k G idx :=
  conj_herm (x := xm n) (rotInv_goe n) (AM_xm n) (fun ij => G ij.1 ij.2) idx

lemma part2 (n k : ℕ) (y : Vec n) (G : Mat n) : (Fk k n y G).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  simp only [Fk, Jsym, map_sum, map_mul, map_inv₀, map_natCast, conj_He, conj_gHe]

lemma part3 (n k : ℕ) (G : Mat n) : ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ 2 * k ∧
    ∀ y : Vec n, Fk k n y G = MvPolynomial.eval (fun i => (y i : ℂ)) P := by
  have h := fun i : Fin (2 * k) → Fin n =>
    poly_rep (ν := gaussVec n) (fun a (z : Vec n) => z a) (AM_xv n) i
  choose P hPdeg hP using h
  refine ⟨∑ i, P i * MvPolynomial.C (Jsym n k (goeHermiteTensor n k G) i), ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, add_zero]; simpa using hPdeg i
  · intro y
    simp only [Fk, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hP i (fun a => y a)]; rfl

lemma part5 (n k : ℕ) (y : Vec n) : ∃ P : MvPolynomial (Fin n × Fin n) ℂ, P.totalDegree ≤ k ∧
    ∀ G : Mat n, Fk k n y G = MvPolynomial.eval (fun ij => (G ij.1 ij.2 : ℂ)) P := by
  have h := fun idx : Fin k → Fin n × Fin n =>
    poly_rep (ν := goe n) (fun ij (G' : Mat n) => G' ij.1 ij.2) (AM_xm n) idx
  choose Q hQdeg hQ using h
  refine ⟨∑ i : Fin (2 * k) → Fin n, ∑ σ : Equiv.Perm (Fin (2 * k)),
    MvPolynomial.C (hermiteTensor n (2 * k) y i * (((2 * k).factorial : ℕ) : ℂ)⁻¹) *
      Q (pairIdx (i ∘ σ)), ?_, ?_⟩
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun σ _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]; simpa using hQdeg _
  · intro G
    simp only [Fk, Jsym, map_sum, map_mul, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← hQ _ (fun ij => G ij.1 ij.2)]
    simp only [goeHermiteTensor]
    ring

lemma part4 (n k : ℕ) (G : Mat n) (p : MvPolynomial (Fin n) ℝ) (hp : p.totalDegree < 2 * k) :
    ∫ y, Fk k n y G * (MvPolynomial.eval (fun i => y i) p : ℂ) ∂(gaussVec n) = 0 := by
  have key : ∀ i : Fin (2 * k) → Fin n, ∫ y, hermiteTensor n (2 * k) y i *
      (MvPolynomial.eval (fun a => y a) p : ℂ) ∂(gaussVec n) = 0 :=
    fun i => app_orth (x := xv n) (rotInv_gaussVec n) (AM_xv n) i p (by simpa using hp)
  have hint : ∀ i : Fin (2 * k) → Fin n, Integrable (fun y => hermiteTensor n (2 * k) y i *
      (MvPolynomial.eval (fun a => y a) p : ℂ)) (gaussVec n) :=
    fun i => app_integrable (x := xv n) (AM_xv n) i p
  have hpt : ∀ y : Vec n, Fk k n y G * (MvPolynomial.eval (fun i => y i) p : ℂ) =
      ∑ i, Jsym n k (goeHermiteTensor n k G) i *
        (hermiteTensor n (2 * k) y i * (MvPolynomial.eval (fun a => y a) p : ℂ)) := by
    intro y
    rw [Fk, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
  exact Finset.sum_eq_zero fun i _ => by rw [integral_const_mul, key i, mul_zero]

lemma part6 (n k : ℕ) (y : Vec n) (p : MvPolynomial (Fin n × Fin n) ℝ) (hp : p.totalDegree < k) :
    ∫ G, Fk k n y G * (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ) ∂(goe n) = 0 := by
  have key : ∀ idx : Fin k → Fin n × Fin n, ∫ G, goeHermiteTensor n k G idx *
      (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ) ∂(goe n) = 0 :=
    fun idx => app_orth (x := xm n) (rotInv_goe n) (AM_xm n) idx p (by simpa using hp)
  have hint : ∀ idx : Fin k → Fin n × Fin n, Integrable (fun G => goeHermiteTensor n k G idx *
      (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ)) (goe n) :=
    fun idx => app_integrable (x := xm n) (AM_xm n) idx p
  have hpt : ∀ G : Mat n, Fk k n y G * (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ) =
      ∑ i : Fin (2 * k) → Fin n, ∑ σ : Equiv.Perm (Fin (2 * k)),
        (hermiteTensor n (2 * k) y i * (((2 * k).factorial : ℕ) : ℂ)⁻¹) *
        (goeHermiteTensor n k G (pairIdx (i ∘ σ)) *
          (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ)) := by
    intro G
    rw [Fk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Jsym, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun σ _ => (hint _).const_mul _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun σ _ => (hint _).const_mul _]
  exact Finset.sum_eq_zero fun σ _ => by rw [integral_const_mul, key, mul_zero]

lemma part7 (n k : ℕ) (hk : 1 ≤ k) : ∫ p, Fk k n p.1 p.2 ∂(gaussPair n) = 0 := by
  unfold gaussPair
  by_cases hint : Integrable (fun p : Vec n × Mat n => Fk k n p.1 p.2) ((gaussVec n).prod (goe n))
  · rw [integral_prod_symm _ hint]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun G => ?_)
    have := part4 n k G 1 (by simp; omega)
    simpa using this
  · exact integral_undef hint

/-! ### The lift identity -/

/-- `(j, b) ↦ 2j + b`. -/
def finPairEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv m := by ext; simp; omega

lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (k : ℕ) (g : Fin (2 * k) → M) :
    ∏ m, g m = ∏ j : Fin k, g ⟨2 * j.1, by omega⟩ * g ⟨2 * j.1 + 1, by omega⟩ := by
  rw [← (finPairEquiv k).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  rfl

/-- Multi-indices of order `2k` as `k` pairs. -/
def pairEquiv (n k : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun := pairIdx
  invFun f m := if m.1 % 2 = 0 then (f ⟨m.1 / 2, by omega⟩).1 else (f ⟨m.1 / 2, by omega⟩).2
  left_inv i := by
    funext m
    simp only [pairIdx]
    split_ifs with h
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
  right_inv f := by
    funext j
    have h1 : (2 * j.1) % 2 = 0 := by omega
    have h2 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
    have e1 : (⟨2 * j.1 / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp)
    have e2 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
    simp only [pairIdx, h1, h2, if_true, if_false, e1, e2]

lemma bilin_pow (n k : ℕ) (w : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    bilin M w w ^ k = ∑ i : Fin (2 * k) → Fin n,
      (∏ m, w (i m)) * ∏ j, M (pairIdx i j).1 (pairIdx i j).2 := by
  have h1 : bilin M w w = ∑ p : Fin n × Fin n, w p.1 * M p.1 p.2 * w p.2 := by
    rw [bilin, Fintype.sum_prod_type]
  rw [h1, ← Fin.prod_const, Fintype.prod_sum]
  rw [← (pairEquiv n k).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_fin_two_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [pairEquiv, Equiv.coe_fn_mk, pairIdx]
  ring

lemma He_comp (n r : ℕ) (y : Vec n) (i : Fin r → Fin n) (σ : Equiv.Perm (Fin r)) :
    hermiteTensor n r y (i ∘ σ) = hermiteTensor n r y i := by
  unfold hermiteTensor
  congr 1; funext z
  exact Equiv.prod_comp σ (fun j => ((y (i j) : ℂ) + I * (z (i j) : ℂ)))

lemma Fk_eq (n k : ℕ) (y : Vec n) (G : Mat n) :
    Fk k n y G = ∑ i : Fin (2 * k) → Fin n,
      hermiteTensor n (2 * k) y i * goeHermiteTensor n k G (pairIdx i) := by
  have hσ : ∀ σ : Equiv.Perm (Fin (2 * k)), ∑ i : Fin (2 * k) → Fin n,
      hermiteTensor n (2 * k) y i * goeHermiteTensor n k G (pairIdx (i ∘ σ)) =
      ∑ i, hermiteTensor n (2 * k) y i * goeHermiteTensor n k G (pairIdx i) := by
    intro σ
    let e : (Fin (2 * k) → Fin n) ≃ (Fin (2 * k) → Fin n) :=
      { toFun := fun i => i ∘ σ, invFun := fun i => i ∘ σ.symm,
        left_inv := fun i => by funext j; simp, right_inv := fun i => by funext j; simp }
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = hermiteTensor n (2 * k) y (i ∘ σ) * _
    rw [He_comp]
    rfl
  have hc : ((((2 * k).factorial : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have hi : ∀ i : Fin (2 * k) → Fin n, hermiteTensor n (2 * k) y i *
      Jsym n k (goeHermiteTensor n k G) i = (((2 * k).factorial : ℕ) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin (2 * k)),
        hermiteTensor n (2 * k) y i * goeHermiteTensor n k G (pairIdx (i ∘ σ)) := by
    intro i
    rw [Jsym, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [Fk, Finset.sum_congr rfl fun i _ => hi i, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma part1 (n k : ℕ) (y : Vec n) (G : Mat n) :
    Fk k n y G = ∫ q, bilin (cMat G q.2) (cplx y q.1) (cplx y q.1) ^ k
      ∂((gaussVec n).prod (goe n)) := by
  rw [Fk_eq]
  have hA : ∀ i : Fin (2 * k) → Fin n, AM (gaussVec n)
      (fun z : Vec n => ∏ m, ((y (i m) : ℂ) + I * (z (i m) : ℂ))) :=
    fun i => AM.prod _ fun m _ => (AM.const _).add ((AM_xv n (i m)).ofReal.const_mul I)
  have hB : ∀ idx : Fin k → Fin n × Fin n, AM (goe n) (fun G' : Mat n =>
      ∏ j, ((G (idx j).1 (idx j).2 : ℂ) + I * (G' (idx j).1 (idx j).2 : ℂ))) :=
    fun idx => AM.prod _ fun j _ => (AM.const _).add ((AM_xm n (idx j)).ofReal.const_mul I)
  have hterm : ∀ i : Fin (2 * k) → Fin n,
      hermiteTensor n (2 * k) y i * goeHermiteTensor n k G (pairIdx i) =
      ∫ q, (∏ m, ((y (i m) : ℂ) + I * (q.1 (i m) : ℂ))) *
        ∏ j, ((G (pairIdx i j).1 (pairIdx i j).2 : ℂ) +
          I * (q.2 (pairIdx i j).1 (pairIdx i j).2 : ℂ)) ∂((gaussVec n).prod (goe n)) := by
    intro i
    exact (integral_prod_mul (μ := gaussVec n) (ν := goe n)
      (fun z : Vec n => ∏ m, ((y (i m) : ℂ) + I * (z (i m) : ℂ)))
      (fun G' : Mat n => ∏ j, ((G (pairIdx i j).1 (pairIdx i j).2 : ℂ) +
          I * (G' (pairIdx i j).1 (pairIdx i j).2 : ℂ)))).symm
  simp_rw [hterm]
  rw [← integral_finsetSum]
  · congr 1; funext q
    rw [bilin_pow]
    rfl
  · intro i _
    exact (((hA i).comp measurePreserving_fst).mul ((hB _).comp measurePreserving_snd)).integrable

end VSPSqrt.Lemma22Aux

open VSPSqrt VSPSqrt.Lemma22Aux in
theorem solution (n k : ℕ) (hk : 1 ≤ k) :
    (∀ (y : Vec n) (G : Mat n), Fk k n y G =
      ∫ q, bilin (cMat G q.2) (cplx y q.1) (cplx y q.1) ^ k ∂((gaussVec n).prod (goe n))) ∧
    (∀ (y : Vec n) (G : Mat n), (Fk k n y G).im = 0) ∧
    (∀ G : Mat n, ∃ P : MvPolynomial (Fin n) ℂ, P.totalDegree ≤ 2 * k ∧
      ∀ y : Vec n, Fk k n y G = MvPolynomial.eval (fun i => (y i : ℂ)) P) ∧
    (∀ (G : Mat n) (p : MvPolynomial (Fin n) ℝ), p.totalDegree < 2 * k →
      ∫ y, Fk k n y G * (MvPolynomial.eval (fun i => y i) p : ℂ) ∂(gaussVec n) = 0) ∧
    (∀ y : Vec n, ∃ P : MvPolynomial (Fin n × Fin n) ℂ, P.totalDegree ≤ k ∧
      ∀ G : Mat n, Fk k n y G = MvPolynomial.eval (fun ij => (G ij.1 ij.2 : ℂ)) P) ∧
    (∀ (y : Vec n) (p : MvPolynomial (Fin n × Fin n) ℝ), p.totalDegree < k →
      ∫ G, Fk k n y G * (MvPolynomial.eval (fun ij => G ij.1 ij.2) p : ℂ) ∂(goe n) = 0) ∧
    ∫ p, Fk k n p.1 p.2 ∂(gaussPair n) = 0 :=
  ⟨part1 n k, part2 n k, part3 n k, part4 n k, part5 n k, part6 n k, part7 n k hk⟩
