-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.lev_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:13:38.945401+00:00
-- url     : https://prove2.me/submissions/f2fdfc85-b1ec-41e3-96c4-5249ba022920

import Mathlib
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage

open Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.LEVAux

lemma decomp {ι : Type*} [Fintype ι] (K : Submodule ℝ (ι → ℝ)) (c : ι → ℝ) :
    ∃ y ∈ K, ∀ k ∈ K, (c - y) ⬝ᵥ k = 0 := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let K' : Submodule ℝ (EuclideanSpace ℝ ι) := K.comap e.toLinearMap
  obtain ⟨y, hy, z, hz, hc⟩ := K'.exists_add_mem_mem_orthogonal (WithLp.toLp 2 c)
  refine ⟨e y, hy, fun k hk => ?_⟩
  have hk' : WithLp.toLp 2 k ∈ K' := by simpa [K', e] using hk
  have h1 := (Submodule.mem_orthogonal K' z).1 hz _ hk'
  have h2 : c - e y = WithLp.ofLp z := by
    have := congrArg WithLp.ofLp hc
    simp [e] at this ⊢
    rw [this]; simp
  rw [h2]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa using h1

lemma sq_split {ι : Type*} [Fintype ι] (p c : ι → ℝ) (h : p ⬝ᵥ (c - p) = 0) :
    ∑ i, c i ^ 2 = ∑ i, p i ^ 2 + ∑ i, (c i - p i) ^ 2 := by
  have key : ∀ i, c i ^ 2 = p i ^ 2 + (c i - p i) ^ 2 + 2 * (p i * (c i - p i)) := by
    intro i; ring
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : ∑ i, p i * (c i - p i) = 0 := by simpa [dotProduct] using h
  rw [this]; ring

lemma sq_le_of_orth {ι : Type*} [Fintype ι] (p c : ι → ℝ) (h : p ⬝ᵥ (c - p) = 0) :
    ∑ i, p i ^ 2 ≤ ∑ i, c i ^ 2 := by
  rw [sq_split p c h]
  have : 0 ≤ ∑ i, (c i - p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma lev_eq_top {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ¬ ∃ c : ι → ℝ, ∑ i, c i • U i = v) : lev U v = ⊤ := by
  unfold lev
  simp only [iInf_eq_top]
  intro c hc
  exact absurd ⟨c, hc⟩ h

lemma exists_rep_of_lev_ne_top {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : lev U v ≠ ⊤) : ∃ c : ι → ℝ, ∑ i, c i • U i = v := by
  by_contra h'
  exact h (lev_eq_top U v h')

lemma lev_le_of_rep {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ) (c : ι → ℝ)
    (hc : ∑ i, c i • U i = v) : lev U v ≤ ENNReal.ofReal (∑ i, c i ^ 2) := by
  unfold lev
  exact iInf₂_le c hc

lemma lev_eq_of_min {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ) (c : ι → ℝ)
    (hc : ∑ i, c i • U i = v)
    (hmin : ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, c i ^ 2 ≤ ∑ i, c' i ^ 2) :
    lev U v = ENNReal.ofReal (∑ i, c i ^ 2) := by
  apply le_antisymm (lev_le_of_rep U v c hc)
  unfold lev
  exact le_iInf₂ fun c' hc' => ENNReal.ofReal_le_ofReal (hmin c' hc')

/-- Existence of a minimizer (general target type). -/
lemma exists_min {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ∃ c : ι → ℝ, ∑ i, c i • U i = v) :
    ∃ c : ι → ℝ, ∑ i, c i • U i = v ∧
      ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, c i ^ 2 ≤ ∑ i, c' i ^ 2 := by
  obtain ⟨c0, hc0⟩ := h
  let L : (ι → ℝ) →ₗ[ℝ] (m → ℝ) := Fintype.linearCombination ℝ U
  have hL : ∀ c, L c = ∑ i, c i • U i := fun c => Fintype.linearCombination_apply ℝ U c
  obtain ⟨y, hy, horth⟩ := decomp (LinearMap.ker L) c0
  have hy0 : ∑ i, y i • U i = 0 := by rw [← hL]; exact hy
  have hp : ∑ i, (c0 - y) i • U i = v := by
    rw [← hL, map_sub, hL, hL, hc0, hy0, sub_zero]
  refine ⟨c0 - y, hp, fun c' hc' => sq_le_of_orth _ _ (horth _ ?_)⟩
  rw [LinearMap.mem_ker, map_sub, hL, hL, hc', hp, sub_self]

lemma colMat_mulVec {ι d : Type*} [Fintype ι] (U : ι → d → ℝ) (c : ι → ℝ) :
    colMat U *ᵥ c = ∑ i, c i • U i := by
  funext r
  simp [colMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma tmul_dot {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ) (x : d → ℝ)
    (w : ι → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- Key lemma: a representable target has a representation in the row space. -/
lemma exists_rowspace_rep {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ)
    (v : d → ℝ) (h : ∃ c, M *ᵥ c = v) : ∃ x : d → ℝ, M *ᵥ (Mᵀ *ᵥ x) = v := by
  obtain ⟨c0, hc0⟩ := h
  obtain ⟨y, hy, horth⟩ := decomp (LinearMap.range Mᵀ.mulVecLin) c0
  obtain ⟨x, rfl⟩ := hy
  refine ⟨x, ?_⟩
  have hz : M *ᵥ (c0 - Mᵀ.mulVecLin x) = 0 := by
    have h1 := horth (Mᵀ *ᵥ (M *ᵥ (c0 - Mᵀ.mulVecLin x))) ⟨_, rfl⟩
    rw [dotProduct_comm, tmul_dot] at h1
    exact dotProduct_self_eq_zero.1 h1
  rw [mulVec_sub, sub_eq_zero] at hz
  rw [← hc0, hz]; rfl

/-- The row-space representation is a minimizer. -/
lemma rowspace_min {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ) (x : d → ℝ)
    (c : ι → ℝ) (hc : M *ᵥ c = M *ᵥ (Mᵀ *ᵥ x)) :
    (Mᵀ *ᵥ x) ⬝ᵥ (c - Mᵀ *ᵥ x) = 0 := by
  rw [tmul_dot, mulVec_sub, hc, sub_self, dotProduct_zero]


lemma qform {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ) (v x : d → ℝ) :
    x ⬝ᵥ ((M * Mᵀ - vecMulVec v v) *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) - (x ⬝ᵥ v) ^ 2 := by
  rw [sub_mulVec, ← mulVec_mulVec, dotProduct_sub, ← tmul_dot, vecMulVec_mulVec]
  simp [dotProduct_comm v x, sq]

lemma herm {ι d : Type*} [Fintype ι] (M : Matrix d ι ℝ) (v : d → ℝ) :
    (M * Mᵀ - vecMulVec v v).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.mul_apply, vecMulVec, mul_comm]

end WeightedSpectralSketch.LowerBound.LEVAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.LEVAux

theorem solution {ι d : Type*} [Fintype ι] [Fintype d] (U : ι → d → ℝ) (v : d → ℝ) :
    lev U v ≤ 1 ↔ (colMat U * (colMat U)ᵀ - vecMulVec v v).PosSemidef := by
  set M := colMat U with hM
  have hrep : ∀ c, (∑ i, c i • U i = v) ↔ M *ᵥ c = v := fun c => by rw [colMat_mulVec]
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hlev
    refine ⟨herm M v, fun x => ?_⟩
    have hne : lev U v ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hlev
    obtain ⟨c, hc⟩ := exists_rep_of_lev_ne_top U v hne
    obtain ⟨y, hy⟩ := exists_rowspace_rep M v ⟨c, (hrep c).1 hc⟩
    set p := Mᵀ *ᵥ y
    have hpmin : ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, p i ^ 2 ≤ ∑ i, c' i ^ 2 :=
      fun c' hc' => sq_le_of_orth _ _ (rowspace_min M y c' (by rw [(hrep c').1 hc', hy]))
    have hlevp := lev_eq_of_min U v p ((hrep p).2 hy) hpmin
    rw [hlevp] at hlev
    have hp1 : ∑ i, p i ^ 2 ≤ 1 := by
      have := (ENNReal.ofReal_le_one).1 hlev
      exact this
    simp only [star_trivial]
    rw [qform]
    have hxv : x ⬝ᵥ v = (Mᵀ *ᵥ x) ⬝ᵥ p := by rw [tmul_dot, hy]
    rw [hxv]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Mᵀ *ᵥ x) p
    have h0 : 0 ≤ ∑ i, (Mᵀ *ᵥ x) i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have e1 : (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) = ∑ i, (Mᵀ *ᵥ x) i ^ 2 := by simp [dotProduct, sq]
    have e2 : (Mᵀ *ᵥ x) ⬝ᵥ p = ∑ i, (Mᵀ *ᵥ x) i * p i := rfl
    rw [e1, e2]
    nlinarith
  · rintro ⟨-, hpsd⟩
    have hq : ∀ x, (x ⬝ᵥ v) ^ 2 ≤ (Mᵀ *ᵥ x) ⬝ᵥ (Mᵀ *ᵥ x) := by
      intro x
      have := hpsd x
      simp only [star_trivial] at this
      rw [qform] at this
      linarith
    -- representability
    obtain ⟨y, hy, horth⟩ := decomp (LinearMap.range M.mulVecLin) v
    obtain ⟨c, rfl⟩ := hy
    set z := v - M.mulVecLin c with hz
    have hMz : Mᵀ *ᵥ z = 0 := by
      have h1 := horth (M *ᵥ (Mᵀ *ᵥ z)) ⟨_, rfl⟩
      rw [← tmul_dot] at h1
      exact dotProduct_self_eq_zero.1 h1
    have hzv : z ⬝ᵥ v = 0 := by
      have := hq z
      rw [hMz, dotProduct_zero] at this
      nlinarith [sq_nonneg (z ⬝ᵥ v)]
    have hzz : z ⬝ᵥ z = 0 := by
      have e : v = M *ᵥ c + z := by rw [hz]; simp
      have h2 : z ⬝ᵥ (M *ᵥ c) = 0 := horth _ ⟨c, rfl⟩
      have := hzv
      rw [e, dotProduct_add, h2, zero_add] at this
      exact this
    have hz0 : z = 0 := dotProduct_self_eq_zero.1 hzz
    have hvc : M *ᵥ c = v := by
      have : v - M *ᵥ c = 0 := hz0
      exact (sub_eq_zero.1 this).symm
    obtain ⟨x, hx⟩ := exists_rowspace_rep M v ⟨c, hvc⟩
    set p := Mᵀ *ᵥ x
    have hpmin : ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, p i ^ 2 ≤ ∑ i, c' i ^ 2 :=
      fun c' hc' => sq_le_of_orth _ _ (rowspace_min M x c' (by rw [(hrep c').1 hc', hx]))
    rw [lev_eq_of_min U v p ((hrep p).2 hx) hpmin]
    have hxv : x ⬝ᵥ v = p ⬝ᵥ p := by rw [← hx, ← tmul_dot]
    have hS : p ⬝ᵥ p = ∑ i, p i ^ 2 := by simp [dotProduct, sq]
    have := hq x
    rw [hxv] at this
    have h0 : 0 ≤ p ⬝ᵥ p := by rw [hS]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← hS]
    apply ENNReal.ofReal_le_one.2
    nlinarith
