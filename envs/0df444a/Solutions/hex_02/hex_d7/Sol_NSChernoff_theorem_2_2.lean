-- Prove2me | solution 1 for NSChernoff.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T18:00:28.970759+00:00
-- url     : https://prove2.me/submissions/614582d7-0fe9-4386-93ac-efac75161fe2

import Mathlib
import Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum
import Theorems.hex_6f.hex_51.Thm_NSChernoff_eq_7
import Theorems.hex_b9.hex_9a.Thm_NSChernoff_theorem_2_1
import Theorems.hex_78.hex_c1.Thm_NSChernoff_eq_12_13
import Theorems.hex_a4.hex_75.Thm_NSChernoff_ns_trace_identity

open MeasureTheory Filter Topology NSChernoff
open scoped ENNReal InnerProductSpace ComplexOrder Matrix

private lemma inner_eq_sum {κ : Type*} [Fintype κ] (u v : EuclideanSpace ℂ κ) :
    ⟪u, v⟫_ℂ = ∑ a, star (u a) * v a := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma sum_ketBra_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : OrthonormalBasis κ ℂ (EuclideanSpace ℂ κ)) :
    ∑ i, ketBra (x i) = (1 : Matrix κ κ ℂ) := by
  ext a b
  let e : EuclideanSpace ℂ κ := WithLp.toLp 2 (Pi.single b (1 : ℂ))
  have hrep := congr_fun (congr_arg WithLp.ofLp (x.sum_repr' e)) a
  have hinner : ∀ i : κ, ⟪x i, e⟫_ℂ = star (x i b) := by
    intro i
    rw [inner_eq_sum]
    simp [e, Pi.single_apply]
  simp only [hinner] at hrep
  simpa [e, Matrix.sum_apply, ketBra, Matrix.one_apply, Pi.single_apply, mul_comm] using hrep

private lemma isHermitian_isSpectralDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hH : ρ.IsHermitian) :
    IsSpectralDecomp ρ hH.eigenvectorBasis hH.eigenvalues := by
  let x := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  rw [IsSpectralDecomp]
  calc
    ρ = ρ * ∑ k, ketBra (x k) := by rw [sum_ketBra_eq_one x, Matrix.mul_one]
    _ = ∑ k, ρ * ketBra (x k) := Matrix.mul_sum _ _ _
    _ = ∑ k, (ev k : ℂ) • ketBra (x k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      ext a b
      have hmv := hH.mulVec_eigenvectorBasis k
      have hmva : (ρ.mulVec (x k)) a = (ev k : ℂ) * x k a := by
        have := congr_fun hmv a
        simpa [Pi.smul_apply, smul_eq_mul] using this
      simp only [Matrix.mul_apply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        ∑ c, ρ a c * (x k c * star (x k b))
            = (∑ c, ρ a c * x k c) * star (x k b) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ => ?_
                ring
        _ = (ρ.mulVec (x k) a) * star (x k b) := rfl
        _ = (ev k : ℂ) * (x k a * star (x k b)) := by rw [hmva]; ring

private noncomputable def tensorVec {ι : Type*} [Fintype ι]
    (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (n : ℕ) (f : Fin n → ι) :
    EuclideanSpace ℂ (Fin n → ι) :=
  WithLp.toLp 2 (fun g : Fin n → ι => ∏ k, x (f k) (g k))

private lemma tensorVec_inner {ι : Type*} [Fintype ι]
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (n : ℕ) (f g : Fin n → ι) :
    ⟪tensorVec x n f, tensorVec y n g⟫_ℂ = ∏ k, ⟪x (f k), y (g k)⟫_ℂ := by
  rw [inner_eq_sum]
  simp only [tensorVec, star_prod, ← Finset.prod_mul_distrib]
  have hps := (Fintype.prod_sum (fun (k : Fin n) (a : ι) =>
    star (x (f k) a) * y (g k) a)).symm
  rw [hps]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [inner_eq_sum]

private lemma tensorVec_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (n : ℕ) :
    Orthonormal ℂ (tensorVec x n) := by
  rw [orthonormal_iff_ite]
  intro f g
  rw [tensorVec_inner]
  simp_rw [orthonormal_iff_ite.mp x.orthonormal]
  by_cases hfg : f = g
  · subst hfg
    simp
  · rw [if_neg hfg]
    have hex : ∃ k, f k ≠ g k := Function.ne_iff.mp hfg
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private noncomputable def tensorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (n : ℕ) :
    OrthonormalBasis (Fin n → ι) ℂ (EuclideanSpace ℂ (Fin n → ι)) :=
  OrthonormalBasis.mk (tensorVec_orthonormal x n) <| by
    have hcard : Module.finrank ℂ (Submodule.span ℂ (Set.range (tensorVec x n))) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin n → ι)) := by
      rw [finrank_span_eq_card (tensorVec_orthonormal x n).linearIndependent,
        finrank_euclideanSpace]
    exact (Submodule.eq_top_of_finrank_eq hcard).ge

private lemma tensorBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (n : ℕ) (f : Fin n → ι) :
    tensorBasis x n f = tensorVec x n f := by
  simp [tensorBasis]

private lemma tensorPow_isSpectralDecomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hx : IsSpectralDecomp ρ x ev) (n : ℕ) :
    IsSpectralDecomp (tensorPow ρ n) (tensorBasis x n) (fun f => ∏ k, ev (f k)) := by
  rw [IsSpectralDecomp]
  ext g h
  simp only [tensorPow, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    ketBra, tensorBasis_apply, tensorVec, Complex.ofReal_prod, star_prod]
  have hfactor : ∀ f : Fin n → ι,
      (∏ k, (ev (f k) : ℂ)) * ((∏ k, x (f k) (g k)) * ∏ k, star (x (f k) (h k))) =
        ∏ k, (ev (f k) : ℂ) * (x (f k) (g k) * star (x (f k) (h k))) := by
    intro f
    simp only [← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  have hps := (Fintype.prod_sum (fun (k : Fin n) (i : ι) =>
    (ev i : ℂ) * (x i (g k) * star (x i (h k))))).symm
  rw [hps]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hρ := congr_fun (congr_fun hx (g k)) (h k)
  simpa [Matrix.sum_apply, Matrix.smul_apply, ketBra, smul_eq_mul] using hρ

private lemma ketBra_posSemidef {κ : Type*} [Fintype κ] (v : EuclideanSpace ℂ κ) :
    (ketBra v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext a b
    simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
  · intro w
    have h1 : star w ⬝ᵥ (ketBra v).mulVec w =
        star (∑ a, star (v a) * w a) * (∑ b, star (v b) * w b) := by
      simp only [dotProduct, Matrix.mulVec, ketBra, Matrix.of_apply, star_sum, star_mul',
        star_star, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [h1]
    exact star_mul_self_nonneg _

private lemma spectralDecomp_posSemidef {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} {x : OrthonormalBasis κ ℂ (EuclideanSpace ℂ κ)} {ev : κ → ℝ}
    (hx : IsSpectralDecomp ρ x ev) (hev : ∀ i, 0 ≤ ev i) :
    ρ.PosSemidef := by
  rw [hx]
  refine Finset.sum_induction (fun i => (ev i : ℂ) • ketBra (x i))
    (fun M : Matrix κ κ ℂ => M.PosSemidef)
    (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun i _ => ?_
  have hsmul : (ev i : ℂ) • ketBra (x i) = (ev i) • ketBra (x i) := rfl
  rw [hsmul]
  exact (ketBra_posSemidef (x i)).smul (hev i)

private lemma tensorPow_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} {x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {ev : ι → ℝ}
    (hx : IsSpectralDecomp ρ x ev)
    (hev : ∀ i, 0 ≤ ev i) (hsum : ∑ i, ev i = 1) (n : ℕ) :
    IsDensityMatrix (tensorPow ρ n) := by
  have hspec := tensorPow_isSpectralDecomp hx n
  refine ⟨spectralDecomp_posSemidef hspec (fun f => Finset.prod_nonneg fun k _ => hev (f k)), ?_⟩
  rw [hspec, Matrix.trace_sum]
  have htr : ∀ f : Fin n → ι,
      (((∏ k, ev (f k) : ℝ) : ℂ) • ketBra (tensorBasis x n f)).trace =
        ∏ k, (ev (f k) : ℂ) := by
    intro f
    rw [Matrix.trace_smul, smul_eq_mul, Complex.ofReal_prod]
    have hkb : (ketBra (tensorBasis x n f)).trace = 1 := by
      have h1 : (ketBra (tensorBasis x n f)).trace =
          ⟪tensorBasis x n f, tensorBasis x n f⟫_ℂ := by
        rw [Matrix.trace, inner_eq_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [Matrix.diag_apply, ketBra, mul_comm]
      rw [h1, orthonormal_iff_ite.mp (tensorBasis x n).orthonormal f f, if_pos rfl]
    rw [hkb, mul_one]
  simp_rw [htr]
  have hps := (Fintype.prod_sum (fun (_ : Fin n) (i : ι) => (ev i : ℂ))).symm
  rw [hps]
  have hsumC : ∑ i, (ev i : ℂ) = 1 := by
    rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
  simp [hsumC]

private lemma tensorBasis_overlap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (n : ℕ) (f g : Fin n → ι) :
    overlap (tensorBasis x n) (tensorBasis y n) f g = ∏ k, overlap x y (f k) (g k) := by
  simp only [overlap, tensorBasis_apply, tensorVec_inner, norm_prod, Finset.prod_pow]

private lemma nsP_tensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev0 : ι → ℝ) (n : ℕ)
    (f g : Fin n → ι) :
    nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n) (f, g) =
      ∏ k, nsP ev0 x y (f k, g k) := by
  simp only [nsP, tensorBasis_overlap, Finset.prod_mul_distrib]

private lemma nsQ_tensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (ev1 : ι → ℝ) (n : ℕ)
    (f g : Fin n → ι) :
    nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n) (f, g) =
      ∏ k, nsQ ev1 x y (f k, g k) := by
  simp only [nsQ, tensorBasis_overlap, Finset.prod_mul_distrib]

private lemma prodMeasure_dirac_withDensity {X : Type*} [Fintype X]
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) (n : ℕ) :
    letI : MeasurableSpace X := ⊤
    let P : Measure X := ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
    prodMeasure P n = Measure.count.withDensity
      (fun ω : Fin n → X => ∏ k, ENNReal.ofReal (p (ω k))) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  have _ : MeasurableSingletonClass (Fin n → X) := inferInstance
  let P : Measure X := ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp x), hsum, ENNReal.ofReal_one]
  have hP_sing : ∀ x : X, P {x} = ENNReal.ofReal (p x) := by
    intro x
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton x)]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [hyx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hprod_sing : ∀ ω : Fin n → X,
      prodMeasure P n {ω} = ∏ k, ENNReal.ofReal (p (ω k)) := by
    intro ω
    have hset : ({ω} : Set (Fin n → X)) = Set.univ.pi (fun k => {ω k}) := by
      ext ω'
      simp [funext_iff]
    rw [hset, prodMeasure, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => hP_sing (ω k)
  ext s hs
  have hdecomp : s = ⋃ ω ∈ s.toFinset, ({ω} : Set (Fin n → X)) := by
    ext ω
    simp
  have hdisj : Set.PairwiseDisjoint (s.toFinset : Set (Fin n → X))
      (fun ω => ({ω} : Set (Fin n → X))) := by
    intro a _ b _ hab
    exact Set.disjoint_singleton.mpr hab
  have h1 : prodMeasure P n s = ∑ ω ∈ s.toFinset, prodMeasure P n {ω} := by
    conv_lhs => rw [hdecomp]
    rw [measure_biUnion_finset hdisj (fun ω _ => MeasurableSet.singleton ω)]
  have h2 : (Measure.count.withDensity
      (fun ω : Fin n → X => ∏ k, ENNReal.ofReal (p (ω k)))) s =
      ∑ ω ∈ s.toFinset, ∏ k, ENNReal.ofReal (p (ω k)) := by
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count, tsum_fintype]
    simp only [Set.indicator_apply, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp
  rw [h1, h2]
  refine Finset.sum_congr rfl fun ω _ => hprod_sing ω

private lemma affinity_discrete_eq {X : Type*} [Fintype X]
    (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp_sum : ∑ x, p x = 1) (hq_sum : ∑ x, q x = 1)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    letI : MeasurableSpace X := ⊤
    let P : Measure X := ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
    let Q : Measure X := ∑ x, ENNReal.ofReal (q x) • Measure.dirac x
    affinity P Q s = ENNReal.ofReal (∑ x, p x ^ (1 - s) * q x ^ s) := by
  let _ : MeasurableSpace X := ⊤
  have _ : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  let P : Measure X := ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
  let Q : Measure X := ∑ x, ENNReal.ofReal (q x) • Measure.dirac x
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp x), hp_sum, ENNReal.ofReal_one]
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hq x), hq_sum, ENNReal.ofReal_one]
  have hP_sing : ∀ x : X, P {x} = ENNReal.ofReal (p x) := by
    intro x
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton x)]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [hyx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hQ_sing : ∀ x : X, Q {x} = ENNReal.ofReal (q x) := by
    intro x
    simp only [Q, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (MeasurableSet.singleton x)]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [hyx]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  have hPQ_ac0 : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hPQ_ac1 : Q ≪ P + Q := by
    rw [add_comm]
    exact Measure.AbsolutelyContinuous.rfl.add_right P
  have hP_wd : (P + Q).withDensity (dens0 P Q) = P := Measure.withDensity_rnDeriv_eq P (P + Q) hPQ_ac0
  have hQ_wd : (P + Q).withDensity (dens1 P Q) = Q := Measure.withDensity_rnDeriv_eq Q (P + Q) hPQ_ac1
  have hlint : ∀ f : X → ℝ≥0∞, ∫⁻ x, f x ∂(P + Q) = ∑ x, f x * (P {x} + Q {x}) := by
    intro f
    have hPQ_sum : P + Q = ∑ x, (ENNReal.ofReal (p x) + ENNReal.ofReal (q x)) • Measure.dirac x := by
      simp only [P, Q, ← Finset.sum_add_distrib, ← add_smul]
    rw [hPQ_sum, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable f),
      hP_sing, hQ_sing, smul_eq_mul, mul_comm]
  dsimp only
  unfold affinity
  rw [hlint]
  have hterm_nonneg : ∀ x, 0 ≤ p x ^ (1 - s) * q x ^ s := fun x =>
    mul_nonneg (Real.rpow_nonneg (hp x) _) (Real.rpow_nonneg (hq x) _)
  rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hterm_nonneg x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpx_eq : ENNReal.ofReal (p x) = dens0 P Q x * (ENNReal.ofReal (p x) + ENNReal.ofReal (q x)) := by
    have h1 := congr_arg (fun μ : Measure X => μ {x}) hP_wd
    rw [withDensity_apply _ (MeasurableSet.singleton x), hP_sing] at h1
    have h2 : ∫⁻ y in ({x} : Set X), dens0 P Q y ∂(P + Q) =
        dens0 P Q x * (P {x} + Q {x}) := by
      rw [← lintegral_indicator (MeasurableSet.singleton x), hlint, Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [hyx]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    rw [h2, hP_sing, hQ_sing] at h1
    exact h1.symm
  have hqx_eq : ENNReal.ofReal (q x) = dens1 P Q x * (ENNReal.ofReal (p x) + ENNReal.ofReal (q x)) := by
    have h1 := congr_arg (fun μ : Measure X => μ {x}) hQ_wd
    rw [withDensity_apply _ (MeasurableSet.singleton x), hQ_sing] at h1
    have h2 : ∫⁻ y in ({x} : Set X), dens1 P Q y ∂(P + Q) =
        dens1 P Q x * (P {x} + Q {x}) := by
      rw [← lintegral_indicator (MeasurableSet.singleton x), hlint, Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        simp [hyx]
      · intro hx
        exact absurd (Finset.mem_univ x) hx
    rw [h2, hP_sing, hQ_sing] at h1
    exact h1.symm
  rw [hP_sing, hQ_sing]
  set a : ℝ≥0∞ := ENNReal.ofReal (p x)
  set b : ℝ≥0∞ := ENNReal.ofReal (q x)
  have hab_top : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  by_cases hab0 : a + b = 0
  · rw [hab0, mul_zero]
    have ha0 : a = 0 := (add_eq_zero.mp hab0).1
    have hb0 : b = 0 := (add_eq_zero.mp hab0).2
    have hpx0 : p x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp ha0) (hp x)
    have hqx0 : q x = 0 := le_antisymm (ENNReal.ofReal_eq_zero.mp hb0) (hq x)
    rw [hpx0, hqx0]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · rw [Real.zero_rpow (ne_of_gt hs_pos), mul_zero, ENNReal.ofReal_zero]
  · have hd0 : dens0 P Q x = a / (a + b) := by
      calc
        dens0 P Q x = dens0 P Q x * (a + b) / (a + b) :=
          (ENNReal.mul_div_cancel_right hab0 hab_top).symm
        _ = a / (a + b) := by rw [← hpx_eq]
    have hd1 : dens1 P Q x = b / (a + b) := by
      calc
        dens1 P Q x = dens1 P Q x * (a + b) / (a + b) :=
          (ENNReal.mul_div_cancel_right hab0 hab_top).symm
        _ = b / (a + b) := by rw [← hqx_eq]
    rw [hd0, hd1, ENNReal.div_rpow_of_nonneg _ _ hs.1,
      ENNReal.div_rpow_of_nonneg _ _ (sub_nonneg.mpr hs.2)]
    have hdenom : (a + b) ^ s * (a + b) ^ (1 - s) = a + b := by
      rw [← ENNReal.rpow_add _ _ hab0 hab_top, add_sub_cancel, ENNReal.rpow_one]
    have hs_ne0 : (a + b) ^ s ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hab0) hab_top).ne'
    have hs_ne_top : (a + b) ^ s ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs.1 hab_top
    have hcalc : (b ^ s / (a + b) ^ s) * (a ^ (1 - s) / (a + b) ^ (1 - s)) * (a + b) =
        a ^ (1 - s) * b ^ s := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc
        b ^ s * ((a + b) ^ s)⁻¹ * (a ^ (1 - s) * ((a + b) ^ (1 - s))⁻¹) * (a + b)
            = a ^ (1 - s) * b ^ s * (((a + b) ^ s * (a + b) ^ (1 - s))⁻¹ * (a + b)) := by
                rw [ENNReal.mul_inv (Or.inl hs_ne0) (Or.inl hs_ne_top)]
                ring
        _ = a ^ (1 - s) * b ^ s * ((a + b)⁻¹ * (a + b)) := by rw [hdenom]
        _ = a ^ (1 - s) * b ^ s * 1 := by rw [ENNReal.inv_mul_cancel hab0 hab_top]
        _ = a ^ (1 - s) * b ^ s := mul_one _
    rw [hcalc, ENNReal.ofReal_mul (Real.rpow_nonneg (hp x) _),
      ENNReal.ofReal_rpow_of_nonneg (hp x) (sub_nonneg.mpr hs.2),
      ENNReal.ofReal_rpow_of_nonneg (hq x) hs.1]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ0 ρ1 : Matrix ι ι ℂ)
    (h0 : IsDensityMatrix ρ0) (h1 : IsDensityMatrix ρ1)
    (proj : ∀ n : ℕ, Matrix (Fin n → ι) (Fin n → ι) ℂ) (hproj : ∀ n, IsTestProjection (proj n)) :
    quantumChernoffExponent ρ0 ρ1 ≤
      liminf (fun n : ℕ =>
        (((n : ℝ)⁻¹ : ℝ) : EReal) * elog (qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n))) atTop := by
  have _ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have htr0 : ρ0.trace = 0 := by simp [Matrix.trace]
    rw [h0.2] at htr0
    exact one_ne_zero htr0
  let x := h0.1.isHermitian.eigenvectorBasis
  let ev0 := h0.1.isHermitian.eigenvalues
  let y := h1.1.isHermitian.eigenvectorBasis
  let ev1 := h1.1.isHermitian.eigenvalues
  have hx : IsSpectralDecomp ρ0 x ev0 := isHermitian_isSpectralDecomp h0.1.isHermitian
  have hy : IsSpectralDecomp ρ1 y ev1 := isHermitian_isSpectralDecomp h1.1.isHermitian
  have hev0 : ∀ i, 0 ≤ ev0 i := fun i => h0.1.eigenvalues_nonneg i
  have hev1 : ∀ j, 0 ≤ ev1 j := fun j => h1.1.eigenvalues_nonneg j
  have hsum0 : ∑ i, ev0 i = 1 := by
    have h1 : (1 : ℂ) = ∑ i, (ev0 i : ℂ) :=
      h0.2.symm.trans h0.1.isHermitian.trace_eq_sum_eigenvalues
    exact_mod_cast h1.symm
  have hsum1 : ∑ j, ev1 j = 1 := by
    have h1 : (1 : ℂ) = ∑ j, (ev1 j : ℂ) :=
      h1.2.symm.trans h1.1.isHermitian.trace_eq_sum_eigenvalues
    exact_mod_cast h1.symm
  have hbase := NSChernoff.eq_12_13 ρ0 ρ1 h0 h1 x y ev0 ev1 hx hy 0
    ⟨Matrix.isHermitian_zero, by simp⟩
  have hP_nonneg : ∀ ij, 0 ≤ nsP ev0 x y ij := hbase.2.2.1.1
  have hP_sum : ∑ ij : ι × ι, nsP ev0 x y ij = 1 := hbase.2.2.1.2
  have hQ_nonneg : ∀ ij, 0 ≤ nsQ ev1 x y ij := hbase.2.2.2.1.1
  have hQ_sum : ∑ ij : ι × ι, nsQ ev1 x y ij = 1 := hbase.2.2.2.1.2
  let _ : MeasurableSpace (ι × ι) := ⊤
  have _ : DiscreteMeasurableSpace (ι × ι) := ⟨fun _ => trivial⟩
  let P : Measure (ι × ι) := ∑ ij, ENNReal.ofReal (nsP ev0 x y ij) • Measure.dirac ij
  let Q : Measure (ι × ι) := ∑ ij, ENNReal.ofReal (nsQ ev1 x y ij) • Measure.dirac ij
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => hP_nonneg ij), hP_sum, ENNReal.ofReal_one]
  have hQ_prob : IsProbabilityMeasure Q := by
    constructor
    simp only [Q, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ij _ => hQ_nonneg ij), hQ_sum, ENNReal.ofReal_one]
  -- Step 1: Identify quantumChernoffExponent ρ0 ρ1 = chernoffExponent P Q
  have hexp_eq : quantumChernoffExponent ρ0 ρ1 = chernoffExponent P Q := by
    simp only [quantumChernoffExponent, chernoffExponent, elog]
    refine iInf_congr fun s => iInf_congr fun hs => ?_
    congr 1
    have htr := NSChernoff.ns_trace_identity ρ0 ρ1 h0 h1 x y ev0 ev1 hx hy s hs
    have haff := affinity_discrete_eq (nsP ev0 x y) (nsQ ev1 x y) hP_nonneg hQ_nonneg
      hP_sum hQ_sum s hs
    rw [haff, htr.1, htr.2]
  rw [hexp_eq]
  -- Step 2: For each n, relate qErr(ρ0^{⊗n}, ρ1^{⊗n}, proj n) to bayesErr(P^n, Q^n)
  have hstep : ∀ n : ℕ,
      (2 : ℝ≥0∞)⁻¹ * bayesErr (prodMeasure P n) (prodMeasure Q n) ≤
        ENNReal.ofReal (qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n)) := by
    intro n
    have h0n := tensorPow_isDensityMatrix hx hev0 hsum0 n
    have h1n := tensorPow_isDensityMatrix hy hev1 hsum1 n
    have hxn := tensorPow_isSpectralDecomp hx n
    have hyn := tensorPow_isSpectralDecomp hy n
    have h12 := NSChernoff.eq_12_13 (tensorPow ρ0 n) (tensorPow ρ1 n) h0n h1n
      (tensorBasis x n) (tensorBasis y n) (fun f => ∏ k, ev0 (f k)) (fun g => ∏ k, ev1 (g k))
      hxn hyn (proj n) (hproj n)
    have hq_lb : (1 / 4 : ℝ) * ∑ fg : (Fin n → ι) × (Fin n → ι),
        min (nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n) fg)
            (nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n) fg) ≤
        qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n) := by
      rw [← h12.2.1]
      exact h12.1
    -- Express bayesErr (prodMeasure P n) (prodMeasure Q n) via eq_7
    have hPn_wd := prodMeasure_dirac_withDensity (nsP ev0 x y) hP_nonneg hP_sum n
    have hQn_wd := prodMeasure_dirac_withDensity (nsQ ev1 x y) hQ_nonneg hQ_sum n
    have hp0_m : Measurable (fun ω : Fin n → ι × ι => ∏ k, ENNReal.ofReal (nsP ev0 x y (ω k))) :=
      Finset.measurable_prod _ fun k _ =>
        (measurable_of_countable (fun z : ι × ι => ENNReal.ofReal (nsP ev0 x y z))).comp
          (measurable_pi_apply k)
    have hp1_m : Measurable (fun ω : Fin n → ι × ι => ∏ k, ENNReal.ofReal (nsQ ev1 x y (ω k))) :=
      Finset.measurable_prod _ fun k _ =>
        (measurable_of_countable (fun z : ι × ι => ENNReal.ofReal (nsQ ev1 x y z))).comp
          (measurable_pi_apply k)
    have heq7 := NSChernoff.eq_7 (prodMeasure P n) (prodMeasure Q n) Measure.count
      (fun ω => ∏ k, ENNReal.ofReal (nsP ev0 x y (ω k)))
      (fun ω => ∏ k, ENNReal.ofReal (nsQ ev1 x y (ω k)))
      hp0_m hp1_m hPn_wd hQn_wd
    have hbayes_eq : bayesErr (prodMeasure P n) (prodMeasure Q n) =
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑ fg : (Fin n → ι) × (Fin n → ι),
          min (nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n) fg)
              (nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n) fg)) := by
      rw [heq7.1, heq7.2, lintegral_count, tsum_fintype]
      have hmin_nonneg : ∀ fg : (Fin n → ι) × (Fin n → ι),
          0 ≤ min (nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n) fg)
                  (nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n) fg) := fun fg =>
        le_min (h12.2.2.1.1 fg) (h12.2.2.2.1.1 fg)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_sum_of_nonneg (fun fg _ => hmin_nonneg fg)]
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
      rw [hhalf]
      congr 1
      let e : (Fin n → ι × ι) ≃ (Fin n → ι) × (Fin n → ι) :=
        { toFun := fun ω => (fun k => (ω k).1, fun k => (ω k).2)
          invFun := fun fg k => (fg.1 k, fg.2 k)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.sum_equiv e _ _ ?_
      intro ω
      have hp_eq : ∏ k, ENNReal.ofReal (nsP ev0 x y (ω k)) =
          ENNReal.ofReal (nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n)
            (e ω)) := by
        have he : e ω = (fun k => (ω k).1, fun k => (ω k).2) := rfl
        rw [he, nsP_tensor]
        simp only [Prod.mk.eta]
        exact (ENNReal.ofReal_prod_of_nonneg (fun k _ => hP_nonneg (ω k))).symm
      have hq_eq : ∏ k, ENNReal.ofReal (nsQ ev1 x y (ω k)) =
          ENNReal.ofReal (nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n)
            (e ω)) := by
        have he : e ω = (fun k => (ω k).1, fun k => (ω k).2) := rfl
        rw [he, nsQ_tensor]
        simp only [Prod.mk.eta]
        exact (ENNReal.ofReal_prod_of_nonneg (fun k _ => hQ_nonneg (ω k))).symm
      rw [hp_eq, hq_eq]
      exact (Monotone.map_min (fun _ _ h => ENNReal.ofReal_le_ofReal h)).symm
    rw [hbayes_eq]
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hquarter : (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ∑ fg : (Fin n → ι) × (Fin n → ι),
        min (nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n) fg)
            (nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n) fg)) =
        (1 / 4 : ℝ) * ∑ fg : (Fin n → ι) × (Fin n → ι),
        min (nsP (fun f => ∏ k, ev0 (f k)) (tensorBasis x n) (tensorBasis y n) fg)
            (nsQ (fun g => ∏ k, ev1 (g k)) (tensorBasis x n) (tensorBasis y n) fg) := by ring
    rw [hquarter]
    exact hq_lb
  -- Step 3: Pass to normalized log and liminf using Theorem 2.1
  have hlog2 : ENNReal.log (2 : ℝ≥0∞)⁻¹ = ((Real.log (1 / 2 : ℝ) : ℝ) : EReal) := by
    have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hhalf, ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hbound : ∀ᶠ n : ℕ in atTop,
      (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞)⁻¹ +
        normLog n (bayesErr (prodMeasure P n) (prodMeasure Q n)) ≤
      (((n : ℝ)⁻¹ : ℝ) : EReal) *
        elog (qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog_le : ENNReal.log (2 : ℝ≥0∞)⁻¹ +
        ENNReal.log (bayesErr (prodMeasure P n) (prodMeasure Q n)) ≤
        elog (qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n)) := by
      rw [← ENNReal.log_mul_add]
      exact ENNReal.log_monotone (hstep n)
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hc_nonneg : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) := by exact_mod_cast hn_pos.le
    have hdist :
        (((n : ℝ)⁻¹ : ℝ) : EReal) *
          (ENNReal.log (2 : ℝ≥0∞)⁻¹ +
            ENNReal.log (bayesErr (prodMeasure P n) (prodMeasure Q n))) =
        (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞)⁻¹ +
          normLog n (bayesErr (prodMeasure P n) (prodMeasure Q n)) := by
      rw [hlog2, normLog]
      set b := ENNReal.log (bayesErr (prodMeasure P n) (prodMeasure Q n))
      induction b using EReal.rec with
      | bot =>
        rw [EReal.add_bot, EReal.mul_bot_of_pos (by exact_mod_cast hn_pos),
          ← EReal.coe_mul, EReal.add_bot]
      | top =>
        rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.mul_top_of_pos (by exact_mod_cast hn_pos),
          ← EReal.coe_mul, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      | coe r =>
        norm_cast
        ring
    rw [← hdist]
    exact mul_le_mul_of_nonneg_left hlog_le hc_nonneg
  have htend_main :
      Tendsto (fun n : ℕ => normLog n (bayesErr (prodMeasure P n) (prodMeasure Q n)))
        atTop (𝓝 (chernoffExponent P Q)) :=
    NSChernoff.theorem_2_1 P Q
  have htend_err :
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞)⁻¹)
        atTop (𝓝 0) := by
    simp_rw [hlog2, ← EReal.coe_mul]
    have hreal : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using hinv.mul_const (Real.log (1 / 2 : ℝ))
    exact (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
  have htend_sum :
      Tendsto (fun n : ℕ =>
          (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞)⁻¹ +
            normLog n (bayesErr (prodMeasure P n) (prodMeasure Q n)))
        atTop (𝓝 (chernoffExponent P Q)) := by
    have hcont : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (0, chernoffExponent P Q) :=
      EReal.continuousAt_add (Or.inl (by simp)) (Or.inl (by simp))
    have hcomp := hcont.tendsto.comp (htend_err.prodMk_nhds htend_main)
    simpa [Function.comp_def] using hcomp
  calc
    chernoffExponent P Q
        = liminf (fun n : ℕ =>
            (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (2 : ℝ≥0∞)⁻¹ +
              normLog n (bayesErr (prodMeasure P n) (prodMeasure Q n))) atTop :=
          htend_sum.liminf_eq.symm
    _ ≤ liminf (fun n : ℕ =>
            (((n : ℝ)⁻¹ : ℝ) : EReal) *
              elog (qErr (tensorPow ρ0 n) (tensorPow ρ1 n) (proj n))) atTop :=
          liminf_le_liminf hbound
