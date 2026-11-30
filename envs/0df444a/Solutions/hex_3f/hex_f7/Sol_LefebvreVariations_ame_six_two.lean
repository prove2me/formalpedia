-- Prove2me | solution 1 for LefebvreVariations.ame_six_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T15:28:54.272128+00:00
-- url     : https://prove2.me/submissions/9b71b066-924f-4289-b2b1-f2e2c72c85f1

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

/-! An AME(6,2) state from an integer vector `f`, checked by the kernel.

`ψ = M^(-1/2) · f` with `f w = (-1)^(Σ_(ab ∈ E) w_a w_b)` the graph state on
E = {01, 02, 03, 04, 05, 14, 15, 23, 25, 34}, and `M = Σ_w f(w)² = 64`.
For every permutation `π`, entry `(x, y)` of the reduced density matrix of `permuteState π ψ`
on the first 3 factors is `M⁻¹ · gram π x y`, with `gram π x y = Σ_z f(π·(x,z)) f(π·(y,z))`.
`gram_mul`: a permutation `τ` that keeps the blocks {0,1,2} and {3,4,5} only reindexes
`x`, `y` and `z`, so the identity `gram π x y = 8 · δ_xy` for `σ` gives it for `τ * σ`.
Every `π` is `τ * σ` with `σ` one of 20 coset representatives (one per 3-set `π⁻¹{0,1,2}`),
so the kernel checks the gram identity for 20 permutations instead of 720. -/

open OpenQuantumProblem35

namespace AMECert

def gram {n d : ℕ} (m : ℕ) (hm : m ≤ n) (f : Config n d → ℤ) (π : Equiv.Perm (Fin n))
    (x y : Config m d) : ℤ :=
  ∑ z : Config (n - m) d,
    f (permuteConfig π (combineFirst m hm x z)) * f (permuteConfig π (combineFirst m hm y z))

noncomputable def stateOf {n d : ℕ} (M : ℕ) (f : Config n d → ℤ) : StateVector n d :=
  mkStateVector fun w => ((Real.sqrt (M : ℝ)⁻¹ : ℝ) : ℂ) * (f w : ℂ)

lemma stateOf_apply {n d : ℕ} (M : ℕ) (f : Config n d → ℤ) (w : Config n d) :
    (stateOf M f) w = ((Real.sqrt (M : ℝ)⁻¹ : ℝ) : ℂ) * (f w : ℂ) := rfl

theorem existsAME_of {n d : ℕ} (f : Config n d → ℤ) (M K : ℕ) (hM : 0 < M)
    (hMK : M = K * d ^ (n / 2))
    (hnorm : ∑ w, f w ^ 2 = (M : ℤ))
    (hgram : ∀ π x y, gram (n / 2) (Nat.div_le_self n 2) f π x y = if x = y then (K : ℤ) else 0) :
    ExistsAME n d := by
  have hc : (Real.sqrt (M : ℝ)⁻¹) ^ 2 = (M : ℝ)⁻¹ := Real.sq_sqrt (by positivity)
  refine ⟨stateOf M f, ?_, ?_⟩
  · unfold IsNormalized
    rw [EuclideanSpace.norm_eq]
    have : ∑ w, ‖(stateOf M f) w‖ ^ 2 = 1 := by
      simp only [stateOf_apply, norm_mul, Complex.norm_real, Complex.norm_intCast, mul_pow,
        Real.norm_eq_abs, sq_abs, ← Finset.mul_sum]
      have h2 : (∑ w, ((f w : ℝ)) ^ 2) = (M : ℝ) := by exact_mod_cast hnorm
      rw [h2, hc]
      field_simp
    simpa using this
  · intro π
    unfold HasMaximallyMixedFirstReduction
    ext x y
    have hg := hgram π x y
    unfold gram at hg
    simp only [reducedDensityFirst, maximallyMixed, permuteState, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fun, Fintype.card_fin]
    have hK : (K : ℂ) ≠ 0 := by
      rintro h0; rw [Nat.cast_eq_zero] at h0; subst h0; simp at hMK; omega
    have e : ∀ z, (stateOf M f).ofLp (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
        star ((stateOf M f).ofLp (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z))) =
        (((Real.sqrt (M : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) * ((f (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
          f (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) : ℤ) : ℂ) := by
      intro z
      simp only [stateOf_apply, star_mul', RCLike.star_def, Complex.conj_ofReal, map_intCast]
      push_cast; ring
    rw [Finset.sum_congr rfl (fun z _ => e z), ← Finset.mul_sum, ← Int.cast_sum, hg, hc, hMK]
    split_ifs
    · push_cast; field_simp; simp
    · simp


/-- If `τ` maps the first `m` positions into themselves and the rest into the rest, the
gram identity for `σ` gives it for `τ * σ`: `τ` acts on `(x, z)` blockwise. -/
theorem gram_mul {n d : ℕ} (m : ℕ) (hm : m ≤ n) (f : Config n d → ℤ) (τ σ : Equiv.Perm (Fin n))
    (hL : ∀ i : Fin n, i.val < m → (τ i).val < m) (hR : ∀ i : Fin n, m ≤ i.val → m ≤ (τ i).val)
    (K : ℤ) (hσ : ∀ x y, gram m hm f σ x y = if x = y then K else 0) :
    ∀ x y, gram m hm f (τ * σ) x y = if x = y then K else 0 := by
  let τL : Fin m → Fin m := fun j => ⟨(τ (leftIndex hm j)).val, hL _ j.2⟩
  let τR : Fin (n - m) → Fin (n - m) := fun k =>
    ⟨(τ (rightIndex hm k)).val - m, by have := (τ (rightIndex hm k)).2; have := k.2; omega⟩
  have hLi : Function.Injective τL := by
    intro a b h
    have h0 := congrArg Fin.val h
    have h1 : τ (leftIndex hm a) = τ (leftIndex hm b) := Fin.ext h0
    have h2 := congrArg Fin.val (τ.injective h1)
    exact Fin.ext (by simpa [leftIndex] using h2)
  have hRi : Function.Injective τR := by
    intro a b h
    have ha := hR (rightIndex hm a) (by simp [rightIndex])
    have hb := hR (rightIndex hm b) (by simp [rightIndex])
    have h0 := congrArg Fin.val h
    simp only [τR] at h0
    have h1 : τ (rightIndex hm a) = τ (rightIndex hm b) := Fin.ext (by omega)
    have h2 := congrArg Fin.val (τ.injective h1)
    exact Fin.ext (by simp [rightIndex] at h2; omega)
  have hLb := Finite.injective_iff_bijective.mp hLi
  have hRb := Finite.injective_iff_bijective.mp hRi
  have key : ∀ (x : Config m d) (z : Config (n - m) d),
      permuteConfig (τ * σ) (combineFirst m hm x z) =
        permuteConfig σ (combineFirst m hm (x ∘ τL) (z ∘ τR)) := by
    intro x z
    funext i
    simp only [permuteConfig, Equiv.Perm.mul_apply]
    generalize σ i = j
    by_cases hj : j.val < m
    · have h := hL j hj
      simp only [combineFirst, h, hj, dite_true, Function.comp, τL]
      congr 2
    · have h := hR j (by omega)
      have h' : ¬ (τ j).val < m := by omega
      simp only [combineFirst, h', hj, dite_false, Function.comp, τR]
      congr 1
      have e : rightIndex hm ⟨j.val - m, by omega⟩ = j := Fin.ext (by simp [rightIndex]; omega)
      exact Fin.ext (by simp [e])
  have hz : Function.Bijective (fun z : Config (n - m) d => z ∘ τR) := by
    refine Finite.injective_iff_bijective.mp ?_
    intro a b h
    funext k
    obtain ⟨k', rfl⟩ := hRb.2 k
    exact congrFun h k'
  intro x y
  have hx : (x ∘ τL = y ∘ τL) ↔ x = y := by
    constructor
    · intro h; funext j; obtain ⟨j', rfl⟩ := hLb.2 j; exact congrFun h j'
    · rintro rfl; rfl
  have h := hσ (x ∘ τL) (y ∘ τL)
  simp only [hx] at h
  rw [← h]
  unfold gram
  simp only [key]
  exact hz.sum_comp (fun z => f (permuteConfig σ (combineFirst m hm (x ∘ τL) z)) *
    f (permuteConfig σ (combineFirst m hm (y ∘ τL) z)))

def f (w : Config 6 2) : ℤ :=
  if ((w 0).val * (w 1).val + (w 0).val * (w 2).val + (w 0).val * (w 3).val
      + (w 0).val * (w 4).val + (w 0).val * (w 5).val + (w 1).val * (w 4).val
      + (w 1).val * (w 5).val + (w 2).val * (w 3).val + (w 2).val * (w 5).val
      + (w 3).val * (w 4).val) % 2 = 0 then 1 else -1

/-- One permutation `σ` per 3-set `S = σ⁻¹ {0,1,2}`; `σ⁻¹` lists `S` then its complement. -/
def reps : Fin 20 → Equiv.Perm (Fin 6) := ![
    ⟨![0, 1, 2, 3, 4, 5], ![0, 1, 2, 3, 4, 5], by decide, by decide⟩,
    ⟨![0, 1, 3, 2, 4, 5], ![0, 1, 3, 2, 4, 5], by decide, by decide⟩,
    ⟨![0, 1, 3, 4, 2, 5], ![0, 1, 4, 2, 3, 5], by decide, by decide⟩,
    ⟨![0, 1, 3, 4, 5, 2], ![0, 1, 5, 2, 3, 4], by decide, by decide⟩,
    ⟨![0, 3, 1, 2, 4, 5], ![0, 2, 3, 1, 4, 5], by decide, by decide⟩,
    ⟨![0, 3, 1, 4, 2, 5], ![0, 2, 4, 1, 3, 5], by decide, by decide⟩,
    ⟨![0, 3, 1, 4, 5, 2], ![0, 2, 5, 1, 3, 4], by decide, by decide⟩,
    ⟨![0, 3, 4, 1, 2, 5], ![0, 3, 4, 1, 2, 5], by decide, by decide⟩,
    ⟨![0, 3, 4, 1, 5, 2], ![0, 3, 5, 1, 2, 4], by decide, by decide⟩,
    ⟨![0, 3, 4, 5, 1, 2], ![0, 4, 5, 1, 2, 3], by decide, by decide⟩,
    ⟨![3, 0, 1, 2, 4, 5], ![1, 2, 3, 0, 4, 5], by decide, by decide⟩,
    ⟨![3, 0, 1, 4, 2, 5], ![1, 2, 4, 0, 3, 5], by decide, by decide⟩,
    ⟨![3, 0, 1, 4, 5, 2], ![1, 2, 5, 0, 3, 4], by decide, by decide⟩,
    ⟨![3, 0, 4, 1, 2, 5], ![1, 3, 4, 0, 2, 5], by decide, by decide⟩,
    ⟨![3, 0, 4, 1, 5, 2], ![1, 3, 5, 0, 2, 4], by decide, by decide⟩,
    ⟨![3, 0, 4, 5, 1, 2], ![1, 4, 5, 0, 2, 3], by decide, by decide⟩,
    ⟨![3, 4, 0, 1, 2, 5], ![2, 3, 4, 0, 1, 5], by decide, by decide⟩,
    ⟨![3, 4, 0, 1, 5, 2], ![2, 3, 5, 0, 1, 4], by decide, by decide⟩,
    ⟨![3, 4, 0, 5, 1, 2], ![2, 4, 5, 0, 1, 3], by decide, by decide⟩,
    ⟨![3, 4, 5, 0, 1, 2], ![3, 4, 5, 0, 1, 2], by decide, by decide⟩]

theorem hnorm : ∑ w, f w ^ 2 = ((64 : ℕ) : ℤ) := by decide +kernel

theorem hreps : ∀ k x y,
    gram (6 / 2) (Nat.div_le_self 6 2) f (reps k) x y = if x = y then ((8 : ℕ) : ℤ) else 0 := by
  decide +kernel

theorem hcover : ∀ π : Equiv.Perm (Fin 6), ∃ k : Fin 20,
    (∀ i : Fin 6, i.val < 6 / 2 → ((π * (reps k)⁻¹) i).val < 6 / 2) ∧
    (∀ i : Fin 6, 6 / 2 ≤ i.val → 6 / 2 ≤ ((π * (reps k)⁻¹) i).val) := by
  decide +kernel

theorem hgram : ∀ π x y,
    gram (6 / 2) (Nat.div_le_self 6 2) f π x y = if x = y then ((8 : ℕ) : ℤ) else 0 := by
  intro π
  obtain ⟨k, hL, hR⟩ := hcover π
  have e : π = (π * (reps k)⁻¹) * reps k := by group
  rw [e]
  exact gram_mul _ _ f _ _ hL hR _ (hreps k)

end AMECert

theorem solution : ExistsAME 6 2 :=
  AMECert.existsAME_of AMECert.f 64 8 (by norm_num) (by norm_num) AMECert.hnorm AMECert.hgram
