-- Prove2me | solution 1 for EisertEntQIT.SchmidtMeasure.lemma_2_18
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T00:18:26.590171+00:00
-- url     : https://prove2.me/submissions/9ca5feb3-9ba8-400e-93d5-98ceb06d1dcc

import Mathlib
import Definitions.hex_e2.hex_1c.Def_EisertEntQIT_SchmidtMeasure_Basic
import Definitions.hex_bb.hex_bc.Def_EisertEntQIT_SchmidtMeasure_TensorProducts

open Matrix
open scoped ComplexOrder
open Matrix
open scoped ComplexOrder
namespace EisertEntQIT.SchmidtMeasure


/-- the all-`c` configuration -/
def g18cst {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (c : ℕ) (hc : c < 2) : Config (fun k => Fin (d k)) :=
  fun k => ⟨c, by have := hd k; omega⟩

theorem g18_cst0 {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (hN : 2 ≤ N) :
    ghz d (g18cst d hd 0 (by norm_num)) = ((Real.sqrt 2)⁻¹ : ℂ) := by
  have h1 : ¬ ∀ k, ((g18cst d hd 0 (by norm_num) k : Fin (d k)) : ℕ) = 1 := by
    intro h; have := h ⟨0, by omega⟩; simp [g18cst] at this
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simp [ghz, g18cst]

theorem g18_cst1 {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (hN : 2 ≤ N) :
    ghz d (g18cst d hd 1 (by norm_num)) = ((Real.sqrt 2)⁻¹ : ℂ) := by
  have h1 : ¬ ∀ k, ((g18cst d hd 1 (by norm_num) k : Fin (d k)) : ℕ) = 0 := by
    intro h; have := h ⟨0, by omega⟩; simp [g18cst] at this
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  simp [ghz, g18cst]

theorem g18_zero {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (x : Config (fun k => Fin (d k)))
    (h0 : x ≠ g18cst d hd 0 (by norm_num)) (h1 : x ≠ g18cst d hd 1 (by norm_num)) :
    ghz d x = 0 := by
  have a0 : ¬ ∀ k, (x k : ℕ) = 0 := fun h => h0 (funext fun k => Fin.ext (by simp [g18cst, h k]))
  have a1 : ¬ ∀ k, (x k : ℕ) = 1 := fun h => h1 (funext fun k => Fin.ext (by simp [g18cst, h k]))
  simp [ghz, a0, a1]

theorem g18_cst_ne {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (hN : 2 ≤ N) :
    g18cst d hd 0 (by norm_num) ≠ g18cst d hd 1 (by norm_num) := by
  intro h; have := congrArg (fun x => ((x ⟨0, by omega⟩ : Fin _) : ℕ)) h; simp [g18cst] at this

theorem g18_unit {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (hN : 2 ≤ N) : IsUnitVec (ghz d) := by
  unfold IsUnitVec
  rw [Fintype.sum_eq_add (g18cst d hd 0 (by norm_num)) (g18cst d hd 1 (by norm_num))
    (g18_cst_ne d hd hN) (fun x hx => by rw [g18_zero d hd x hx.1 hx.2, map_zero])]
  rw [g18_cst0 d hd hN, g18_cst1 d hd hN, ← Complex.ofReal_inv, Complex.normSq_ofReal]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  linarith

/-- `c • ghz` is not a single product vector (needs `c ≠ 0`, `N ≥ 2`). -/
theorem g18_not_one {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (hN : 2 ≤ N) (c : ℂ) (hc : c ≠ 0) :
    ¬ HasProductDecomp (c • ghz d) 1 := by
  rintro ⟨α, φ, h⟩
  have hv : ∀ x, c * ghz d x = α 0 * ∏ k, φ 0 k (x k) := by
    intro x; have := congrFun h x
    simpa [productVec, Finset.sum_apply, Pi.smul_apply] using this
  have hs : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 := by
    apply inv_ne_zero; rw [Complex.ofReal_ne_zero]; positivity
  have e0 := hv (g18cst d hd 0 (by norm_num))
  have e1 := hv (g18cst d hd 1 (by norm_num))
  rw [g18_cst0 d hd hN] at e0; rw [g18_cst1 d hd hN] at e1
  have n0 : ∏ k, φ 0 k (g18cst d hd 0 (by norm_num) k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e0; exact mul_ne_zero hc hs e0
  have n1 : ∏ k, φ 0 k (g18cst d hd 1 (by norm_num) k) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at e1; exact mul_ne_zero hc hs e1
  have hα : α 0 ≠ 0 := by intro h0; rw [h0, zero_mul] at e0; exact mul_ne_zero hc hs e0
  rw [Finset.prod_ne_zero_iff] at n0 n1
  let k0 : Fin N := ⟨0, by omega⟩
  let m : Config (fun k => Fin (d k)) := fun k =>
    if k = k0 then g18cst d hd 1 (by norm_num) k else g18cst d hd 0 (by norm_num) k
  have hm : ghz d m = 0 := by
    apply g18_zero d hd m
    · intro h; have := congrArg (fun x => ((x k0 : Fin _) : ℕ)) h; simp [m, g18cst] at this
    · intro h
      have := congrArg (fun x => ((x ⟨1, by omega⟩ : Fin _) : ℕ)) h
      have hne : (⟨1, by omega⟩ : Fin N) ≠ k0 := by simp [k0, Fin.ext_iff]
      simp [m, g18cst, hne] at this
  have em := hv m
  rw [hm, mul_zero] at em
  have : ∏ k, φ 0 k (m k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    by_cases hk : k = k0
    · simp only [m, if_pos hk]; exact n1 k (Finset.mem_univ _)
    · simp only [m, if_neg hk]; exact n0 k (Finset.mem_univ _)
  exact mul_ne_zero hα this em.symm

theorem g18_rank {N : ℕ} (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) (hN : 2 ≤ N) (c : ℂ) (hc : c ≠ 0) :
    tensorRank (c • ghz d) = 2 := by
  have h2 : HasProductDecomp (c • ghz d) 2 := by
    refine ⟨fun _ => c * ((Real.sqrt 2)⁻¹ : ℂ),
      fun i k x => if (x : ℕ) = (i : ℕ) then 1 else 0, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_two, productVec,
      Finset.prod_ite_zero, Finset.prod_const_one, ghz]
    simp only [mul_add, mul_ite, mul_zero]
    simp
  have h0 : ¬ HasProductDecomp (c • ghz d) 0 := by
    rintro ⟨α, φ, h⟩
    have := congrFun h (g18cst d hd 0 (by norm_num))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Pi.zero_apply, Pi.smul_apply, smul_eq_mul,
      g18_cst0 d hd hN] at this
    have hs : ((Real.sqrt 2)⁻¹ : ℂ) ≠ 0 := by
      apply inv_ne_zero; rw [Complex.ofReal_ne_zero]; positivity
    exact mul_ne_zero hc hs this
  apply le_antisymm (Nat.sInf_le h2)
  apply le_csInf ⟨2, h2⟩
  intro R hR
  by_contra hlt
  interval_cases R
  · exact h0 hR
  · exact g18_not_one d hd hN c hc hR


theorem g18_quad {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] (ψ v : Vec ι) : star v ⬝ᵥ (proj ψ *ᵥ v) = star (star ψ ⬝ᵥ v) * (star ψ ⬝ᵥ v) := by
  simp only [proj, Matrix.mulVec, Matrix.vecMulVec, dotProduct, Matrix.of_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by ring))

theorem g18_unit_dot {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] (ψ : Vec ι) (h : IsUnitVec ψ) : star ψ ⬝ᵥ ψ = 1 := by
  unfold IsUnitVec at h
  simp only [dotProduct, Pi.star_apply]
  have : ∀ x, star (ψ x) * ψ x = ((Complex.normSq (ψ x) : ℝ) : ℂ) := by
    intro x; rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [this, ← Complex.ofReal_sum, h, Complex.ofReal_one]

/-- In a pure decomposition of `|ψ⟩⟨ψ|`, every component of positive weight is a nonzero
multiple of `ψ`. -/
theorem g18_rank_one {N : ℕ} {ι : Fin N → Type*} [∀ k, Fintype (ι k)] (ψ : Vec ι) (hψ : IsUnitVec ψ) {m : ℕ} (p : Fin m → ℝ) (φ : Fin m → Vec ι)
    (h : IsPureDecomp (proj ψ) p φ) (j : Fin m) (hj : 0 < p j) :
    ∃ c : ℂ, c ≠ 0 ∧ φ j = c • ψ := by
  obtain ⟨hp0, -, hunit, hσ⟩ := h
  set c := star ψ ⬝ᵥ φ j
  set v := φ j - c • ψ
  have hψv : star ψ ⬝ᵥ v = 0 := by
    simp only [v, dotProduct_sub, dotProduct_smul, smul_eq_mul, g18_unit_dot ψ hψ, mul_one, c,
      sub_self]
  have hsum := g18_quad ψ v
  rw [hψv, mul_zero, hσ, Matrix.sum_mulVec, dotProduct_sum] at hsum
  have hterm : ∀ i, star v ⬝ᵥ ((((p i : ℝ) : ℂ) • proj (φ i)) *ᵥ v) =
      (((p i * Complex.normSq (star (φ i) ⬝ᵥ v)) : ℝ) : ℂ) := by
    intro i
    rw [Matrix.smul_mulVec, dotProduct_smul, g18_quad, smul_eq_mul, Complex.ofReal_mul,
      Complex.normSq_eq_conj_mul_self]
    rfl
  simp only [hterm, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at hsum
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ p i * Complex.normSq (star (φ i) ⬝ᵥ v) :=
    fun i _ => mul_nonneg (hp0 i) (Complex.normSq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum j (Finset.mem_univ _)
  have hφv : star (φ j) ⬝ᵥ v = 0 := by
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd h hj.ne'
    · exact Complex.normSq_eq_zero.1 h
  have hvv : star v ⬝ᵥ v = 0 := by
    have : star v = star (φ j) - star (c • ψ) := star_sub _ _
    rw [this, sub_dotProduct, hφv, star_smul, smul_dotProduct, hψv, smul_zero, sub_zero]
  have hv0 : v = 0 := dotProduct_star_self_eq_zero.1 hvv
  refine ⟨c, ?_, sub_eq_zero.1 hv0⟩
  intro hc0
  have : φ j = 0 := by rw [sub_eq_zero.1 hv0, hc0, zero_smul]
  have hu := hunit j
  unfold IsUnitVec at hu
  simp [this] at hu


theorem g18_main {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) :
    schmidtMeasure (proj (ghz d)) = 1 := by
  have hu := g18_unit d hd hN
  have hpure : schmidtMeasurePure (ghz d) = 1 := by
    have := g18_rank d hd hN 1 one_ne_zero
    rw [one_smul] at this
    simp [schmidtMeasurePure, this]
  have hall : ∀ e ∈ {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec (fun k => Fin (d k))),
      IsPureDecomp (proj (ghz d)) p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)}, e = 1 := by
    rintro e ⟨m, p, φ, hdec, rfl⟩
    have hterm : ∀ j, p j * schmidtMeasurePure (φ j) = p j := by
      intro j
      rcases (hdec.1 j).lt_or_eq with hj | hj
      · obtain ⟨c, hc, hφ⟩ := g18_rank_one (ghz d) hu p φ hdec j hj
        rw [hφ, schmidtMeasurePure, g18_rank d hd hN c hc]
        simp
      · rw [← hj, zero_mul]
    simp only [hterm, hdec.2.1]
  have hmem : (1 : ℝ) ∈ {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec (fun k => Fin (d k))),
      IsPureDecomp (proj (ghz d)) p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)} := by
    refine ⟨1, fun _ => 1, fun _ => ghz d, ⟨fun _ => zero_le_one, by simp, fun _ => hu, by simp⟩, ?_⟩
    simp [hpure]
  unfold schmidtMeasure
  have hset : {e : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (φ : Fin m → Vec (fun k => Fin (d k))),
      IsPureDecomp (proj (ghz d)) p φ ∧ e = ∑ j, p j * schmidtMeasurePure (φ j)} = {1} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨hmem, hall⟩
  rw [hset, csInf_singleton]

end EisertEntQIT.SchmidtMeasure

theorem solution {N : ℕ} (hN : 2 ≤ N) (d : Fin N → ℕ) (hd : ∀ k, 2 ≤ d k) :
    EisertEntQIT.SchmidtMeasure.schmidtMeasure
      (EisertEntQIT.SchmidtMeasure.proj (EisertEntQIT.SchmidtMeasure.ghz d)) = 1 :=
  EisertEntQIT.SchmidtMeasure.g18_main hN d hd
