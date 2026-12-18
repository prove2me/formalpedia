-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:23:34.513824+00:00
-- url     : https://prove2.me/submissions/43e737f2-23a9-447d-8703-969804fd8b65

import Definitions.hex_cb.hex_b7.Def_LabelSymmetricCollision215_Collision_Tensor

open LabelSymmetricCollision215.Collision
open scoped ComplexConjugate

namespace L35

attribute [local instance] Classical.propDecidable

lemma omega_prim (N : ℕ) [NeZero N] : IsPrimitiveRoot (omega N) N := by
  unfold omega; exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

lemma omega_pow_mod (N : ℕ) [NeZero N] (k : ℕ) : omega N ^ k = omega N ^ (k % N) := by
  have h := omega_prim N
  conv_lhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]

lemma omega_norm (N : ℕ) [NeZero N] : ‖omega N‖ = 1 :=
  (omega_prim N).norm'_eq_one (NeZero.ne N)

lemma conj_omega_pow (N : ℕ) [NeZero N] (k : ℕ) : conj (omega N ^ k) = (omega N ^ k)⁻¹ := by
  have h : ‖omega N ^ k‖ = 1 := by rw [norm_pow, omega_norm, one_pow]
  have hne : omega N ^ k ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  rw [Complex.inv_def, ← Complex.sq_norm, h]; simp

lemma phase_comm (N : ℕ) (p z : ZMod N) : phase p z = phase z p := by
  unfold phase; rw [mul_comm]

lemma phase_orth (N : ℕ) [NeZero N] (z z' : ZMod N) :
    ∑ p : ZMod N, phase p z' * conj (phase p z) = if z = z' then (N : ℂ) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  set ζ : ℂ := omega (n + 1) ^ z'.val * conj (omega (n + 1) ^ z.val) with hζ
  have hterm : ∀ p : ZMod (n + 1), phase p z' * conj (phase p z) = ζ ^ p.val := by
    intro p
    unfold phase
    simp only [hζ, mul_pow, map_pow, ← pow_mul]
    ring_nf
  simp_rw [hterm]
  have hsum : ∑ p : ZMod (n + 1), ζ ^ p.val = ∑ k ∈ Finset.range (n + 1), ζ ^ k :=
    Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) (n + 1)
  rw [hsum]
  have hω := omega_prim (n + 1)
  have hpow : ∀ k : ℕ, omega (n + 1) ^ (k * (n + 1)) = 1 := fun k => by
    rw [mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hζN : ζ ^ (n + 1) = 1 := by
    rw [hζ, conj_omega_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, hpow, hpow, inv_one, mul_one]
  by_cases hzz : z = z'
  · subst hzz
    have : ζ = 1 := by
      rw [hζ, conj_omega_pow, mul_inv_cancel₀]
      exact pow_ne_zero _ (hω.ne_zero (NeZero.ne _))
    rw [this]; simp
  · rw [if_neg hzz]
    have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ, conj_omega_pow, mul_inv_eq_one₀ (pow_ne_zero _ (hω.ne_zero (NeZero.ne _)))] at h1
      have := (hω.pow_inj (ZMod.val_lt z') (ZMod.val_lt z)) h1
      exact hzz (ZMod.val_injective _ this).symm
    rw [geom_sum_eq hne, hζN, sub_self, zero_div]

lemma mat_apply' {ι κ : Type} [Fintype ι] [Fintype κ] (a : Matrix ι κ ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma mat_apply_fun {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → κ → ℂ) (v : H κ) (i : ι) :
    mat a v i = ∑ j, a i j * v j := mat_apply' a v i

lemma sqrtN_ne (N : ℕ) [NeZero N] : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  exact_mod_cast this.ne'

lemma sqrtN_sq (N : ℕ) : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]; simp

lemma swap_none_none (N : ℕ) [NeZero N] : swapCell N none none = 0 := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma swap_none_some (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N none (some y) = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma swap_some_none (N : ℕ) [NeZero N] (y : ZMod N) :
    swapCell N (some y) none = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma swap_some_some (N : ℕ) [NeZero N] (y y' : ZMod N) :
    swapCell N (some y) (some y') = (if y = y' then 1 else 0) - 1 / (N : ℂ) := by
  simp only [swapCell, emptyAmplitude, uniformAmplitude, Option.some.injEq, reduceCtorEq,
    if_false, mul_zero, sub_zero, add_zero, zero_mul]
  rw [div_mul_div_comm, one_mul, sqrtN_sq]

lemma sum_agree {M : ℕ} {α : Type} [Fintype α] [DecidableEq α] (d : Fin M → α) (x0 : Fin M)
    (G : (Fin M → α) → ℂ) :
    ∑ d' : Fin M → α, (if ∀ j, j ≠ x0 → d j = d' j then G d' else 0) =
      ∑ c : α, G (Function.update d x0 c) := by
  classical
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (fun d' : Fin M → α => ∀ j, j ≠ x0 → d j = d' j) =
      Finset.univ.image (fun c => Function.update d x0 c) := by
    ext d'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨d' x0, ?_⟩
      funext j
      by_cases hj : j = x0
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact h j hj
    · rintro ⟨c, rfl⟩ j hj
      rw [Function.update_of_ne hj]
  rw [himg, Finset.sum_image]
  intro c₁ _ c₂ _ h
  exact Function.update_injective d x0 h

lemma swap_sq (N : ℕ) [NeZero N] : swapCell N * swapCell N = 1 := by
  classical
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have hsne := sqrtN_ne N
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.one_apply]
  rcases a with _ | y <;> rcases b with _ | y'
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_none, zero_add,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, if_true]
    rw [div_mul_div_comm, one_mul, hs]; field_simp
  · simp only [swap_none_none, zero_mul, swap_none_some, swap_some_some, zero_add,
      reduceCtorEq, if_false, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_none, mul_zero, swap_some_some, zero_add,
      reduceCtorEq, if_false, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp; ring
  · simp only [swap_some_none, swap_none_some, swap_some_some, Option.some.injEq]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [div_mul_div_comm, one_mul, hs]
    split_ifs <;> field_simp <;> ring

lemma phase_zero_right (N : ℕ) (q : ZMod N) : phase q 0 = 1 := by
  simp [phase]

lemma phase_sum_zero (N : ℕ) [NeZero N] (p : ZMod N) (hp : p ≠ 0) : ∑ y : ZMod N, phase p y = 0 := by
  have h := phase_orth N 0 p
  rw [if_neg (Ne.symm hp)] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [phase_zero_right, map_one, mul_one, phase_comm]

lemma phase_norm (N : ℕ) [NeZero N] (p y : ZMod N) : ‖phase p y‖ = 1 := by
  unfold phase; rw [norm_pow, omega_norm, one_pow]

lemma rec_some_none (N : ℕ) [NeZero N] (p : ZMod N) (hp : p ≠ 0) (y : ZMod N) :
    recordingCell N p (some y) none = phase p y / ((Real.sqrt N : ℝ) : ℂ) := by
  unfold recordingCell
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.mul_diagonal]
  simp only [swap_none_none, mul_zero, zero_add, swap_some_some, swap_some_none]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_ne N
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, ← Finset.mul_sum, phase_sum_zero N p hp]
  field_simp
  ring

lemma rec_some_some (N : ℕ) [NeZero N] (p : ZMod N) (hp : p ≠ 0) (y y' : ZMod N) (hne : y ≠ y') :
    recordingCell N p (some y) (some y') = (1 - phase p y - phase p y') / (N : ℂ) := by
  unfold recordingCell
  rw [Matrix.mul_apply, Fintype.sum_option]
  simp only [Matrix.mul_diagonal]
  simp only [swap_some_none, swap_none_some, swap_some_some]
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hs := sqrtN_sq N
  have key : ∑ e : ZMod N, ((if y = e then (1 : ℂ) else 0) - 1 / (N : ℂ)) * phase p e *
      ((if e = y' then (1 : ℂ) else 0) - 1 / (N : ℂ)) =
        - phase p y / N - phase p y' / N := by
    have e1 : ∀ e : ZMod N, ((if y = e then (1 : ℂ) else 0) - 1 / (N : ℂ)) * phase p e *
        ((if e = y' then (1 : ℂ) else 0) - 1 / (N : ℂ)) =
          (if y = e then (if e = y' then phase p e else 0) else 0) -
            (if y = e then phase p e else 0) / N - (if e = y' then phase p e else 0) / N +
              phase p e / (N * N) := by
      intro e
      split_ifs <;> field_simp <;> ring
    rw [Finset.sum_congr rfl fun e _ => e1 e]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_div, phase_sum_zero N p hp,
      zero_div, add_zero]
    rw [if_neg hne]
    ring
  rw [key, mul_one, div_mul_div_comm, one_mul, hs]
  ring

lemma rec_zero (N : ℕ) [NeZero N] : recordingCell N 0 = 1 := by
  ext a b
  unfold recordingCell
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  have h := congrFun (congrFun (swap_sq N) a) b
  rw [Matrix.mul_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun e _ => ?_
  rcases e with _ | e <;> simp [phase]

variable {N : ℕ} [NeZero N]

lemma recO_apply {M : ℕ} {W : Type} [Fintype W] (φ : H (Reg M N W × DB M N)) (r : Reg M N W)
    (d : DB M N) :
    recordingOracle M N W φ (r, d) =
      ∑ c, recordingCell N r.1.2 (d r.1.1) c * φ (r, Function.update d r.1.1 c) := by
  unfold recordingOracle
  rw [mat_apply_fun, Fintype.sum_prod_type]
  simp only [ite_and, ite_mul, zero_mul]
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [Ne.symm hr']) (by simp)]
  simp only [if_true]
  have hs := sum_agree d r.1.1 (fun d' => recordingCell N r.1.2 (d r.1.1) (d' r.1.1) * φ (r, d'))
  simp only at hs
  rw [hs]
  simp only [Function.update_self]

lemma split_sum {M : ℕ} (x : Fin M) (F : DB M N → ℝ) :
    ∑ d, F d = ∑ d0 ∈ Finset.univ.filter (fun d : DB M N => d x = none),
      ∑ a, F (Function.update d0 x a) := by
  rw [← Finset.sum_product' (f := fun d0 a => F (Function.update d0 x a))]
  refine Finset.sum_nbij' (fun d => (Function.update d x none, d x))
    (fun q => Function.update q.1 x q.2) ?_ ?_ ?_ ?_ ?_
  · intro d _
    simp
  · intro q _; exact Finset.mem_univ _
  · intro d _
    simp
  · rintro ⟨d0, a⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
    simp only [Function.update_idem, Function.update_self, Prod.mk.injEq, and_true]
    rw [← hq, Function.update_eq_self]
  · intro d _
    simp

lemma coll_update_of_coll {M : ℕ} (x : Fin M) (d0 : DB M N) (hx : d0 x = none)
    (h : HasCollision d0) (c : Option (ZMod N)) : HasCollision (Function.update d0 x c) := by
  obtain ⟨x₁, x₂, z, hlt, h1, h2⟩ := h
  have hx₁ : x₁ ≠ x := fun e => by rw [e, hx] at h1; exact absurd h1 (by simp)
  have hx₂ : x₂ ≠ x := fun e => by rw [e, hx] at h2; exact absurd h2 (by simp)
  exact ⟨x₁, x₂, z, hlt, by rw [Function.update_of_ne hx₁]; exact h1,
    by rw [Function.update_of_ne hx₂]; exact h2⟩

/-- The recorded values of a database. -/
noncomputable def vals {M : ℕ} (d0 : DB M N) : Finset (ZMod N) :=
  (occupied d0).image (fun j => (d0 j).getD 0)

lemma mem_vals {M : ℕ} (d0 : DB M N) (y : ZMod N) :
    y ∈ vals d0 ↔ ∃ j, d0 j = some y := by
  simp only [vals, Finset.mem_image, occupied, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hj
    exact ⟨j, by rw [hv]; rfl⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, by rw [hj]; simp, by rw [hj]; rfl⟩

lemma coll_update_vals {M : ℕ} (x : Fin M) (d0 : DB M N) (hx : d0 x = none)
    (hfree : ¬ HasCollision d0) (a : Option (ZMod N))
    (h : HasCollision (Function.update d0 x a)) : ∃ y ∈ vals d0, a = some y := by
  obtain ⟨x₁, x₂, z, hlt, h1, h2⟩ := h
  by_cases e₁ : x₁ = x
  · subst e₁
    have hx₂ : x₂ ≠ x₁ := ne_of_gt hlt
    rw [Function.update_self] at h1
    rw [Function.update_of_ne hx₂] at h2
    exact ⟨z, (mem_vals d0 z).mpr ⟨x₂, h2⟩, h1⟩
  · by_cases e₂ : x₂ = x
    · subst e₂
      have hx₁ : x₁ ≠ x₂ := ne_of_lt hlt
      rw [Function.update_self] at h2
      rw [Function.update_of_ne hx₁] at h1
      exact ⟨z, (mem_vals d0 z).mpr ⟨x₁, h1⟩, h2⟩
    · rw [Function.update_of_ne e₁] at h1
      rw [Function.update_of_ne e₂] at h2
      exact absurd ⟨x₁, x₂, z, hlt, h1, h2⟩ hfree

lemma coll_of_vals {M : ℕ} (x : Fin M) (d0 : DB M N) (hx : d0 x = none) (y : ZMod N)
    (hy : y ∈ vals d0) : HasCollision (Function.update d0 x (some y)) := by
  obtain ⟨j, hj⟩ := (mem_vals d0 y).mp hy
  have hjx : j ≠ x := fun e => by rw [e, hx] at hj; exact absurd hj (by simp)
  rcases lt_or_gt_of_ne hjx with hlt | hlt
  · exact ⟨j, x, y, hlt, by rw [Function.update_of_ne hjx]; exact hj, Function.update_self _ _ _⟩
  · exact ⟨x, j, y, hlt, Function.update_self _ _ _, by rw [Function.update_of_ne hjx]; exact hj⟩

lemma card_vals_le {M : ℕ} (x : Fin M) (d0 : DB M N) (hx : d0 x = none) (c : Option (ZMod N)) :
    (vals d0).card ≤ (occupied (Function.update d0 x c)).card := by
  refine (Finset.card_image_le).trans (Finset.card_le_card ?_)
  intro j hj
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  have hjx : j ≠ x := fun e => by rw [e] at hj; exact hj hx
  rw [Function.update_of_ne hjx]; exact hj

lemma rec_some_none_norm (p : ZMod N) (hp : p ≠ 0) (y : ZMod N) :
    ‖recordingCell N p (some y) none‖ = 1 / Real.sqrt N := by
  rw [rec_some_none N p hp, norm_div, phase_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]

lemma rec_some_some_norm (p : ZMod N) (hp : p ≠ 0) (y y' : ZMod N) (hne : y ≠ y') :
    ‖recordingCell N p (some y) (some y')‖ ≤ 3 / N := by
  rw [rec_some_some N p hp y y' hne, norm_div, Complex.norm_natCast]
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  refine div_le_div_of_nonneg_right ?_ hN.le
  calc ‖1 - phase p y - phase p y'‖ ≤ ‖1 - phase p y‖ + ‖phase p y'‖ := norm_sub_le _ _
    _ ≤ (‖(1 : ℂ)‖ + ‖phase p y‖) + ‖phase p y'‖ := by gcongr; exact norm_sub_le _ _
    _ = 3 := by rw [norm_one, phase_norm, phase_norm]; norm_num

lemma ab_bound (A B : ℝ) : (A + 3 * B) ^ 2 ≤ 10 * (A ^ 2 + B ^ 2) := by
  nlinarith [sq_nonneg (3 * A - B)]

lemma group_bound {M : ℕ} (p : ZMod N) (x : Fin M) (g : DB M N → ℂ)
    (hg : ∀ d, HasCollision d → g d = 0) (d0 : DB M N) (hx : d0 x = none) :
    ∑ a, (if HasCollision (Function.update d0 x a) then
        ‖∑ c, recordingCell N p a c * g (Function.update d0 x c)‖ ^ 2 else 0) ≤
      16 / N * ∑ c, ((occupied (Function.update d0 x c)).card : ℝ) *
        ‖g (Function.update d0 x c)‖ ^ 2 := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hRHS : 0 ≤ 16 / (N : ℝ) * ∑ c, ((occupied (Function.update d0 x c)).card : ℝ) *
      ‖g (Function.update d0 x c)‖ ^ 2 := by positivity
  set w : Option (ZMod N) → ℂ := fun c => g (Function.update d0 x c) with hw
  by_cases hp : p = 0
  · subst hp
    rw [rec_zero]
    have : ∀ a, (if HasCollision (Function.update d0 x a) then
        ‖∑ c, (1 : Matrix (Option (ZMod N)) (Option (ZMod N)) ℂ) a c *
          g (Function.update d0 x c)‖ ^ 2 else 0) = 0 := by
      intro a
      split_ifs with h
      · simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        rw [hg _ h, norm_zero]; ring
      · rfl
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_const_zero]
    exact hRHS
  by_cases hd0 : HasCollision d0
  · have hw0 : ∀ c, g (Function.update d0 x c) = 0 := fun c =>
      hg _ (coll_update_of_coll x d0 hx hd0 c)
    have : ∀ a, (if HasCollision (Function.update d0 x a) then
        ‖∑ c, recordingCell N p a c * g (Function.update d0 x c)‖ ^ 2 else 0) = 0 := by
      intro a
      split_ifs
      · simp [hw0]
      · rfl
    rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_const_zero]
    exact hRHS
  -- main case
  set T : Option (ZMod N) → ℝ := fun a =>
    ‖∑ c, recordingCell N p a c * g (Function.update d0 x c)‖ ^ 2 with hT
  have hT0 : ∀ a, 0 ≤ T a := fun a => by positivity
  -- Step A
  have hA : ∑ a, (if HasCollision (Function.update d0 x a) then T a else 0) ≤
      ∑ y ∈ vals d0, T (some y) := by
    rw [← Finset.sum_filter]
    calc ∑ a ∈ Finset.univ.filter (fun a => HasCollision (Function.update d0 x a)), T a
        ≤ ∑ a ∈ (vals d0).image some, T a := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun a _ _ => hT0 a
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          obtain ⟨y, hy, rfl⟩ := coll_update_vals x d0 hx hd0 a ha
          exact Finset.mem_image_of_mem _ hy
      _ = ∑ y ∈ vals d0, T (some y) := Finset.sum_image fun _ _ _ _ h => Option.some.inj h
  -- Step B
  have hB : ∀ y ∈ vals d0, T (some y) ≤ 10 / N * ∑ c, ‖w c‖ ^ 2 := by
    intro y hy
    have hwy : w (some y) = 0 := hg _ (coll_of_vals x d0 hx y hy)
    set A := ‖w none‖
    set B := Real.sqrt (∑ y', ‖w (some y')‖ ^ 2)
    have hsplit : ∑ c, recordingCell N p (some y) c * w c =
        recordingCell N p (some y) none * w none +
          ∑ y', recordingCell N p (some y) (some y') * w (some y') := Fintype.sum_option _
    have hterm : ∀ y', ‖recordingCell N p (some y) (some y') * w (some y')‖ ≤
        3 / N * ‖w (some y')‖ := by
      intro y'
      by_cases hyy : y = y'
      · subst hyy; rw [hwy]; simp
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (rec_some_some_norm p hp y y' hyy) (norm_nonneg _)
    have hcs : ∑ y', ‖w (some y')‖ ≤ Real.sqrt N * B := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod N)))
        (f := fun y' => ‖w (some y')‖)
      rw [Finset.card_univ, ZMod.card] at h
      rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast h)
    have hnorm : ‖∑ c, recordingCell N p (some y) c * w c‖ ≤ (A + 3 * B) / Real.sqrt N := by
      rw [hsplit]
      have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
      calc ‖recordingCell N p (some y) none * w none +
            ∑ y', recordingCell N p (some y) (some y') * w (some y')‖
          ≤ ‖recordingCell N p (some y) none * w none‖ +
            ‖∑ y', recordingCell N p (some y) (some y') * w (some y')‖ := norm_add_le _ _
        _ ≤ 1 / Real.sqrt N * A + ∑ y', 3 / N * ‖w (some y')‖ := by
            gcongr
            · rw [norm_mul, rec_some_none_norm p hp]
            · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun y' _ => hterm y')
        _ = 1 / Real.sqrt N * A + 3 / N * ∑ y', ‖w (some y')‖ := by rw [Finset.mul_sum]
        _ ≤ 1 / Real.sqrt N * A + 3 / N * (Real.sqrt N * B) := by gcongr
        _ = (A + 3 * B) / Real.sqrt N := by
            have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
            set sN := Real.sqrt N with hsN_def
            rw [← hsq]
            field_simp
            try ring
    have hB2 : B ^ 2 = ∑ y', ‖w (some y')‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)
    calc T (some y) = ‖∑ c, recordingCell N p (some y) c * w c‖ ^ 2 := rfl
      _ ≤ ((A + 3 * B) / Real.sqrt N) ^ 2 := by gcongr
      _ = (A + 3 * B) ^ 2 / N := by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      _ ≤ 10 * (A ^ 2 + B ^ 2) / N := by gcongr; exact ab_bound A B
      _ = 10 / N * ∑ c, ‖w c‖ ^ 2 := by
          rw [Fintype.sum_option, hB2]; ring
  -- Step C
  have hC : ∑ y ∈ vals d0, T (some y) ≤
      10 / N * ∑ c, ((occupied (Function.update d0 x c)).card : ℝ) * ‖w c‖ ^ 2 := by
    calc ∑ y ∈ vals d0, T (some y) ≤ ∑ y ∈ vals d0, 10 / N * ∑ c, ‖w c‖ ^ 2 :=
          Finset.sum_le_sum hB
      _ = ((vals d0).card : ℝ) * (10 / N * ∑ c, ‖w c‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 10 / N * ∑ c, ((vals d0).card : ℝ) * ‖w c‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          ring
      _ ≤ 10 / N * ∑ c, ((occupied (Function.update d0 x c)).card : ℝ) * ‖w c‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have := card_vals_le x d0 hx c
          exact_mod_cast this
  calc ∑ a, (if HasCollision (Function.update d0 x a) then T a else 0)
      ≤ 10 / N * ∑ c, ((occupied (Function.update d0 x c)).card : ℝ) * ‖w c‖ ^ 2 := hA.trans hC
    _ ≤ 16 / N * ∑ c, ((occupied (Function.update d0 x c)).card : ℝ) * ‖w c‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hN.le) ?_
        exact Finset.sum_nonneg fun c _ => by positivity

lemma mask_apply' {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) (a : ι) :
    mask p v a = if p a then v a else 0 := by
  unfold mask
  rw [mat_apply']
  simp [Matrix.diagonal_apply]

lemma norm_sq_mask {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) :
    ‖mask p v‖ ^ 2 = ∑ a, (if p a then ‖v a‖ ^ 2 else 0) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mask_apply']
  split_ifs <;> simp

end L35

open L35 in
theorem solution {M N : ℕ} {W : Type} [Fintype W] [NeZero N] (hM : 0 < M)
    (φ : H (Reg M N W × DB M N)) (hφ : freeProjection M N W φ = φ) :
    ‖collisionProjection M N W (recordingOracle M N W φ)‖ ≤
      4 / Real.sqrt N * Real.sqrt
        (∑ η : Reg M N W, ∑ I : Finset (Fin M),
          (I.card : ℝ) * ‖sectorProjection η I φ‖^2) := by
  classical
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hfree : ∀ a : Reg M N W × DB M N, HasCollision a.2 → φ a = 0 := by
    intro a ha
    rw [← hφ]
    unfold freeProjection
    rw [mask_apply', if_neg (not_not.mpr ha)]
  -- the weighted occupancy
  have hS : (∑ η : Reg M N W, ∑ I : Finset (Fin M), (I.card : ℝ) * ‖sectorProjection η I φ‖^2) =
      ∑ a : Reg M N W × DB M N, ((occupied a.2).card : ℝ) * ‖φ a‖ ^ 2 := by
    have e : ∀ η (I : Finset (Fin M)), ‖sectorProjection η I φ‖ ^ 2 =
        ∑ a : Reg M N W × DB M N, (if a.1 = η ∧ occupied a.2 = I then ‖φ a‖ ^ 2 else 0) := by
      intro η I
      unfold sectorProjection
      rw [norm_sq_mask (ι := Reg M N W × DB M N)]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> rfl
    simp only [e, Finset.mul_sum]
    calc (∑ η : Reg M N W, ∑ I : Finset (Fin M), ∑ a : Reg M N W × DB M N, (I.card : ℝ) *
          (if a.1 = η ∧ occupied a.2 = I then ‖φ a‖ ^ 2 else 0))
        = ∑ η : Reg M N W, ∑ a : Reg M N W × DB M N, ∑ I : Finset (Fin M), (I.card : ℝ) *
          (if a.1 = η ∧ occupied a.2 = I then ‖φ a‖ ^ 2 else 0) :=
          Finset.sum_congr rfl fun η _ => Finset.sum_comm
      _ = ∑ a : Reg M N W × DB M N, ∑ η : Reg M N W, ∑ I : Finset (Fin M), (I.card : ℝ) *
          (if a.1 = η ∧ occupied a.2 = I then ‖φ a‖ ^ 2 else 0) := Finset.sum_comm
      _ = ∑ a : Reg M N W × DB M N, ((occupied a.2).card : ℝ) * ‖φ a‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a.1, Finset.sum_eq_single (occupied a.2)]
          · simp
          · intro I _ hI; simp [Ne.symm hI]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro η _ hη
            refine Finset.sum_eq_zero fun I _ => ?_
            simp [Ne.symm hη]
          · intro h; exact absurd (Finset.mem_univ _) h
  -- main estimate
  have hmain : ‖collisionProjection M N W (recordingOracle M N W φ)‖ ^ 2 ≤
      16 / N * ∑ a : Reg M N W × DB M N, ((occupied a.2).card : ℝ) * ‖φ a‖ ^ 2 := by
    unfold collisionProjection
    rw [norm_sq_mask (ι := Reg M N W × DB M N)]
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have h1 := split_sum r.1.1 (fun d => if HasCollision d then
      ‖recordingOracle M N W φ (r, d)‖ ^ 2 else 0)
    have h2 := split_sum r.1.1 (fun d => ((occupied d).card : ℝ) * ‖φ (r, d)‖ ^ 2)
    simp only at h1 h2 ⊢
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun d0 hd0 => ?_
    have hx : d0 r.1.1 = none := (Finset.mem_filter.mp hd0).2
    have hg := group_bound r.1.2 r.1.1 (fun d => φ (r, d)) (fun d hd => hfree (r, d) hd) d0 hx
    have hrw : ∀ a, recordingOracle M N W φ (r, Function.update d0 r.1.1 a) =
        ∑ c, recordingCell N r.1.2 a c * φ (r, Function.update d0 r.1.1 c) := by
      intro a
      rw [recO_apply]
      simp only [Function.update_self, Function.update_idem]
    simp only [hrw]
    exact hg
  rw [hS]
  set S := ∑ a : Reg M N W × DB M N, ((occupied a.2).card : ℝ) * ‖φ a‖ ^ 2 with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => by positivity
  rw [← Real.sqrt_sq (norm_nonneg (collisionProjection M N W (recordingOracle M N W φ)))]
  calc Real.sqrt (‖collisionProjection M N W (recordingOracle M N W φ)‖ ^ 2)
      ≤ Real.sqrt (16 / N * S) := Real.sqrt_le_sqrt hmain
    _ = 4 / Real.sqrt N * Real.sqrt S := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (Nat.cast_nonneg N)]
        congr 2
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
