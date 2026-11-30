-- Prove2me | solution 1 for LefebvreVariations.ame_five_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T20:15:53.056425+00:00
-- url     : https://prove2.me/submissions/fbe84d78-fc6b-4154-9b04-932390e75fc5

import Mathlib
import Definitions.hex_86.hex_2a.Def_AME125_Defs

/-! An AME(5,3) state: the qutrit five-cycle graph state `ψ w = 3^(-5/2) · ω^(q w)`,
`q w = Σ_i w_i w_{i+1}` (indices mod 5), `ω = e^(2πi/3)`.

`ω^k = A k + B k · ω` with integers `A k`, `B k` depending on `k % 3`, and
`ψ a · conj (ψ b) = 3^(-5) · ω^(q a + 2 q b)`. So entry `(x, y)` of the reduced density matrix
of `permuteState π ψ` is `3^(-5) · (G FA π x y + G FB π x y · ω)` with integer sums `G`.
`G_mul`: a permutation keeping the blocks {0,1} and {2,3,4} only reindexes `x`, `y`, `z`, so
the kernel checks `G FA = 27 · δ_xy`, `G FB = 0` on 10 coset representatives and that they
cover all `5!` permutations. -/

open OpenQuantumProblem35

namespace AMECert3

noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

lemma ω_sq : ω ^ 2 = -1 - ω := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext <;> simp [ω, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith [h]

lemma ω_cube : ω ^ 3 = 1 := by
  rw [pow_succ, ω_sq]; linear_combination (-1 : ℂ) * ω_sq

lemma star_ω : star ω = ω ^ 2 := by
  rw [ω_sq]; apply Complex.ext <;> simp [ω] <;> ring

def A (k : ℕ) : ℤ := if k % 3 = 0 then 1 else if k % 3 = 1 then 0 else -1
def B (k : ℕ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

lemma ω_pow (k : ℕ) : ω ^ k = (A k : ℂ) + (B k : ℂ) * ω := by
  rw [← Nat.mod_add_div k 3, pow_add, pow_mul, ω_cube, one_pow, mul_one]
  have hA : A k = A (k % 3) := by simp [A]
  have hB : B k = B (k % 3) := by simp [B]
  rw [Nat.mod_add_div, hA, hB]
  have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases (k % 3) <;> simp [A, B, ω_sq] <;> ring

def q (w : Config 5 3) : ℕ :=
  (w 0).val * (w 1).val + (w 1).val * (w 2).val + (w 2).val * (w 3).val
    + (w 3).val * (w 4).val + (w 4).val * (w 0).val

/-- Sum over the traced-out block of `F` at the two permuted configurations. -/
def G {n d : ℕ} (m : ℕ) (hm : m ≤ n) (F : Config n d → Config n d → ℤ) (π : Equiv.Perm (Fin n))
    (x y : Config m d) : ℤ :=
  ∑ z : Config (n - m) d,
    F (permuteConfig π (combineFirst m hm x z)) (permuteConfig π (combineFirst m hm y z))

/-- A permutation `τ` that keeps the blocks `{0..m-1}` and `{m..n-1}` only reindexes `x`, `y`, `z`. -/
theorem G_mul {n d : ℕ} (m : ℕ) (hm : m ≤ n) (τ σ : Equiv.Perm (Fin n))
    (hL : ∀ i : Fin n, i.val < m → (τ i).val < m) (hR : ∀ i : Fin n, m ≤ i.val → m ≤ (τ i).val) :
    ∃ τL : Fin m → Fin m, Function.Bijective τL ∧
      ∀ F (x y : Config m d), G m hm F (τ * σ) x y = G m hm F σ (x ∘ τL) (y ∘ τL) := by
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
  refine ⟨τL, Finite.injective_iff_bijective.mp hLi, fun F x y => ?_⟩
  unfold G
  simp only [key]
  exact (hz.sum_comp (fun z => F (permuteConfig σ (combineFirst m hm (x ∘ τL) z))
    (permuteConfig σ (combineFirst m hm (y ∘ τL) z))))

def FA (a b : Config 5 3) : ℤ := A (q a + 2 * q b)
def FB (a b : Config 5 3) : ℤ := B (q a + 2 * q b)

/-- One permutation `σ` per 2-set `S = σ⁻¹ {0,1}`; `σ⁻¹` lists `S` then its complement. -/
def reps : Fin 10 → Equiv.Perm (Fin 5) := ![
    ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![0, 2, 1, 3, 4], ![0, 2, 1, 3, 4], by decide, by decide⟩,
    ⟨![0, 2, 3, 1, 4], ![0, 3, 1, 2, 4], by decide, by decide⟩,
    ⟨![0, 2, 3, 4, 1], ![0, 4, 1, 2, 3], by decide, by decide⟩,
    ⟨![2, 0, 1, 3, 4], ![1, 2, 0, 3, 4], by decide, by decide⟩,
    ⟨![2, 0, 3, 1, 4], ![1, 3, 0, 2, 4], by decide, by decide⟩,
    ⟨![2, 0, 3, 4, 1], ![1, 4, 0, 2, 3], by decide, by decide⟩,
    ⟨![2, 3, 0, 1, 4], ![2, 3, 0, 1, 4], by decide, by decide⟩,
    ⟨![2, 3, 0, 4, 1], ![2, 4, 0, 1, 3], by decide, by decide⟩,
    ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩]

theorem hreps : ∀ k (x y : Config 2 3),
    G (5 / 2) (Nat.div_le_self 5 2) FA (reps k) x y = (if x = y then 27 else 0) ∧
      G (5 / 2) (Nat.div_le_self 5 2) FB (reps k) x y = 0 := by
  decide +kernel

theorem hcover : ∀ π : Equiv.Perm (Fin 5), ∃ k : Fin 10,
    (∀ i : Fin 5, i.val < 5 / 2 → ((π * (reps k)⁻¹) i).val < 5 / 2) ∧
    (∀ i : Fin 5, 5 / 2 ≤ i.val → 5 / 2 ≤ ((π * (reps k)⁻¹) i).val) := by
  decide +kernel

theorem hgram : ∀ π (x y : Config 2 3),
    G (5 / 2) (Nat.div_le_self 5 2) FA π x y = (if x = y then 27 else 0) ∧
      G (5 / 2) (Nat.div_le_self 5 2) FB π x y = 0 := by
  intro π x y
  obtain ⟨k, hL, hR⟩ := hcover π
  obtain ⟨τL, hb, hG⟩ := G_mul (d := 3) _ _ _ (reps k) hL hR
  have e : π = (π * (reps k)⁻¹) * reps k := by group
  have hx : (x ∘ τL = y ∘ τL) ↔ x = y := by
    constructor
    · intro h; funext j; obtain ⟨j', rfl⟩ := hb.2 j; exact congrFun h j'
    · rintro rfl; rfl
  have h := hreps k (x ∘ τL) (y ∘ τL)
  simp only [hx] at h
  rw [e, hG, hG]
  exact h

theorem hnorm_card : Fintype.card (Config 5 3) = 243 := by simp

noncomputable def c : ℂ := ((Real.sqrt ((243 : ℝ)⁻¹) : ℝ) : ℂ)

noncomputable def ψ : StateVector 5 3 := mkStateVector fun w => c * ω ^ q w

lemma c_sq : c * c = (243 : ℂ)⁻¹ := by
  rw [c, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

lemma norm_ω : ‖ω‖ = 1 := by
  have h := congrArg (‖·‖) ω_cube
  simp only [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h

theorem isAME : IsAME ψ := by
  refine ⟨?_, ?_⟩
  · unfold IsNormalized
    rw [EuclideanSpace.norm_eq]
    have : ∑ w, ‖ψ w‖ ^ 2 = 1 := by
      have hc : ‖c‖ ^ 2 = (243 : ℝ)⁻¹ := by
        rw [c, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
      simp only [ψ, norm_mul, norm_pow, norm_ω, one_pow, mul_one, hc, Finset.sum_const,
        Finset.card_univ, hnorm_card]
      norm_num
    simpa using this
  · intro π
    unfold HasMaximallyMixedFirstReduction
    ext x y
    obtain ⟨hA, hB⟩ := hgram π x y
    simp only [reducedDensityFirst, maximallyMixed, permuteState, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fun, Fintype.card_fin]
    have h : ∀ z, ψ.ofLp (permuteConfig π (combineFirst (5 / 2) (Nat.div_le_self 5 2) x z)) *
        star (ψ.ofLp (permuteConfig π (combineFirst (5 / 2) (Nat.div_le_self 5 2) y z))) =
        (243 : ℂ)⁻¹ * ((FA (permuteConfig π (combineFirst (5 / 2) (Nat.div_le_self 5 2) x z))
          (permuteConfig π (combineFirst (5 / 2) (Nat.div_le_self 5 2) y z)) : ℂ) +
        (FB (permuteConfig π (combineFirst (5 / 2) (Nat.div_le_self 5 2) x z))
          (permuteConfig π (combineFirst (5 / 2) (Nat.div_le_self 5 2) y z)) : ℂ) * ω) := by
      intro z
      rw [← c_sq]
      simp only [FA, FB, ← ω_pow]
      simp only [ψ, star_mul', star_pow, star_ω, c, Complex.star_def, Complex.conj_ofReal]
      rw [pow_add, pow_mul]; ring
    rw [Finset.sum_congr rfl (fun z _ => h z), ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Int.cast_sum, ← Int.cast_sum]
    change (243 : ℂ)⁻¹ * ((G (5 / 2) (Nat.div_le_self 5 2) FA π x y : ℂ) +
      (G (5 / 2) (Nat.div_le_self 5 2) FB π x y : ℂ) * ω) = _
    rw [hA, hB]
    split_ifs <;> norm_num

end AMECert3

theorem solution : ExistsAME 5 3 := ⟨AMECert3.ψ, AMECert3.isAME⟩
