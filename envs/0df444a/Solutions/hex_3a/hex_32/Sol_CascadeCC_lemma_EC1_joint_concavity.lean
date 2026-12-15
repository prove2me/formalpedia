-- Prove2me | solution 1 for CascadeCC.lemma_EC1_joint_concavity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:01:45.398335+00:00
-- url     : https://prove2.me/submissions/d1e3d48d-6846-489a-936c-168bac23851f

import Mathlib
import Definitions.hex_d2.hex_a3.Def_CascadeCC_Analysis

open CascadeCC

namespace CascadeCCAux4

variable {J : ℕ}

lemma price_nonneg (M : Instance J) (j : Fin J) {x : ℝ} (hx : x ∈ Set.Ioc 0 M.u) :
    0 ≤ M.price j x := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · rw [h, M.price_u]
  · have := M.price_anti j hx ⟨M.u_mem.1, le_rfl⟩ h
    rw [M.price_u] at this; exact this.le

lemma r_concave (M : Instance J) (j : Fin J) : ConcaveOn ℝ (Set.Icc 0 M.u) (M.r j) := by
  refine ⟨convex_Icc _ _, ?_⟩
  have star : ∀ x ∈ Set.Ioc 0 M.u, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * M.r j x ≤ M.r j (t * x) := by
    intro x hx t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h; simp [Instance.r]
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1; simp
    have hx' : t * x ∈ Set.Ioc 0 M.u := ⟨mul_pos h hx.1, by nlinarith [hx.1, hx.2]⟩
    have hlt : t * x < x := by nlinarith [hx.1]
    have := (M.price_anti j hx' hx hlt).le
    unfold Instance.r
    have : t * x * M.price j x ≤ t * x * M.price j (t * x) :=
      mul_le_mul_of_nonneg_left this (mul_pos h hx.1).le
    linarith
  have r0 : M.r j 0 = 0 := by simp [Instance.r]
  intro x hx y hy p q hp hq hpq
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · rw [← hx0, ← hy0]; simp [r0]
    · rw [← hx0]
      simp only [smul_eq_mul, mul_zero, zero_add, r0]
      exact star y ⟨hy0, hy.2⟩ q hq (by linarith)
  · rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · rw [← hy0]
      simp only [smul_eq_mul, mul_zero, add_zero, r0]
      exact star x ⟨hx0, hx.2⟩ p hp (by linarith)
    · exact (M.concave j).concaveOn.2 ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ hp hq hpq

/-- A uniform bound on the revenue rates. -/
noncomputable def RR (M : Instance J) : ℝ := ∑ i, |M.alphaMax i * M.price i (M.alphaMax i)|

lemma RR_nonneg (M : Instance J) : 0 ≤ RR M := Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma r_le_RR (M : Instance J) (j : Fin J) {x : ℝ} (hx : x ∈ Set.Icc 0 M.u) : M.r j x ≤ RR M := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; simp [Instance.r, RR_nonneg]
  · have h1 := M.alphaMax_le j x ⟨h, hx.2⟩
    have h2 := le_abs_self (M.alphaMax j * M.price j (M.alphaMax j))
    have h3 := Finset.single_le_sum (f := fun i => |M.alphaMax i * M.price i (M.alphaMax i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    unfold Instance.r RR
    linarith

noncomputable def val (M : Instance J) (n j : ℕ) (h : j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ)
    (α : Fin n → ℝ) : ℝ :=
  ∑ t, σ t * M.r ⟨j, h⟩ (α t) +
    Rev M n (j + 1) (fun t => σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t)
      (Function.update z ⟨j, h⟩ (z ⟨j, h⟩ - ∑ t, σ t * α t))

def feas (M : Instance J) (n j : ℕ) (h : j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ) :
    Set (Fin n → ℝ) :=
  {α | (∀ t, α t ∈ Set.Icc 0 M.u) ∧ ∑ t, σ t * α t ≤ z ⟨j, h⟩}

lemma Rev_of_lt (M : Instance J) (n j : ℕ) (h : j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ) :
    Rev M n j σ z = sSup (val M n j h σ z '' feas M n j h σ z) := by
  rw [Rev, dif_pos h]; rfl

lemma Rev_of_ge (M : Instance J) (n j : ℕ) (h : ¬ j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ) :
    Rev M n j σ z = 0 := by
  rw [Rev, dif_neg h]

lemma feas_nonempty (M : Instance J) (n j : ℕ) (h : j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ)
    (hz : ∀ i, 0 ≤ z i) : (val M n j h σ z '' feas M n j h σ z).Nonempty := by
  refine ⟨_, (fun _ => 0), ⟨fun _ => ⟨le_rfl, M.u_mem.1.le⟩, ?_⟩, rfl⟩
  simp [hz]

lemma next_nonneg (M : Instance J) (n j : ℕ) (h : j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ)
    (hσ : ∀ t, 0 ≤ σ t) (hz : ∀ i, 0 ≤ z i) (α : Fin n → ℝ) (hα : α ∈ feas M n j h σ z) :
    (∀ t, 0 ≤ σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t) ∧
    (∀ t, σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t ≤ σ t) ∧
    (∀ i, 0 ≤ Function.update z ⟨j, h⟩ (z ⟨j, h⟩ - ∑ t, σ t * α t) i) := by
  have hz' := M.zeta_mem ⟨j, h⟩
  have hu := M.u_mem.2
  refine ⟨fun t => ?_, fun t => ?_, fun i => ?_⟩
  · have := (hα.1 t).2
    have : 0 ≤ M.zeta ⟨j, h⟩ * (σ t * (1 - α t)) :=
      mul_nonneg hz'.1.le (mul_nonneg (hσ t) (by linarith))
    linarith
  · have h1 := (hα.1 t).1
    have h2 := (hα.1 t).2
    have : 0 ≤ (1 - M.zeta ⟨j, h⟩) * σ t := mul_nonneg (by linarith [hz'.2]) (hσ t)
    have : 0 ≤ M.zeta ⟨j, h⟩ * (σ t * α t) := mul_nonneg hz'.1.le (mul_nonneg (hσ t) h1)
    linarith
  · rw [Function.update_apply]
    split_ifs
    · have := hα.2; linarith
    · exact hz i

lemma Rev_bound (M : Instance J) (n : ℕ) : ∀ (d j : ℕ), J - j = d → ∀ (σ : Fin n → ℝ)
    (z : Fin J → ℝ), (∀ t, 0 ≤ σ t) → (∀ i, 0 ≤ z i) →
    Rev M n j σ z ≤ (d : ℝ) * RR M * ∑ t, σ t := by
  intro d
  induction d with
  | zero =>
    intro j hj σ z _ _
    rw [Rev_of_ge M n j (by omega)]; simp
  | succ d ih =>
    intro j hj σ z hσ hz
    have h : j < J := by omega
    rw [Rev_of_lt M n j h]
    apply csSup_le (feas_nonempty M n j h σ z hz)
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨n1, n2, n3⟩ := next_nonneg M n j h σ z hσ hz α hα
    have h1 := ih (j + 1) (by omega) _ _ n1 n3
    have h2 : ∑ t, σ t * M.r ⟨j, h⟩ (α t) ≤ RR M * ∑ t, σ t := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      have := r_le_RR M ⟨j, h⟩ (hα.1 t)
      nlinarith [hσ t]
    have h3 : ∑ t, (σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t) ≤ ∑ t, σ t :=
      Finset.sum_le_sum fun t _ => n2 t
    have h4 : (d : ℝ) * RR M * ∑ t, (σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t) ≤
        (d : ℝ) * RR M * ∑ t, σ t :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg d) (RR_nonneg M))
    unfold val
    push_cast
    linarith

lemma val_bdd (M : Instance J) (n j : ℕ) (h : j < J) (σ : Fin n → ℝ) (z : Fin J → ℝ)
    (hσ : ∀ t, 0 ≤ σ t) (hz : ∀ i, 0 ≤ z i) : BddAbove (val M n j h σ z '' feas M n j h σ z) := by
  refine ⟨RR M * ∑ t, σ t + ((J - (j + 1) : ℕ) : ℝ) * RR M * ∑ t, σ t, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨n1, n2, n3⟩ := next_nonneg M n j h σ z hσ hz α hα
  have h1 := Rev_bound M n (J - (j + 1)) (j + 1) rfl _ _ n1 n3
  have h2 : ∑ t, σ t * M.r ⟨j, h⟩ (α t) ≤ RR M * ∑ t, σ t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    have := r_le_RR M ⟨j, h⟩ (hα.1 t)
    nlinarith [hσ t]
  have h3 : ∑ t, (σ t * M.zeta ⟨j, h⟩ - M.zeta ⟨j, h⟩ * σ t * α t) ≤ ∑ t, σ t :=
    Finset.sum_le_sum fun t _ => n2 t
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (Nat.cast_nonneg (J - (j + 1))) (RR_nonneg M))
  unfold val
  linarith

lemma two_sup {S1 S2 : Set ℝ} (h1 : S1.Nonempty) (h2 : S2.Nonempty) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (K : ∀ x ∈ S1, ∀ y ∈ S2, a * x + b * y ≤ c) :
    a * sSup S1 + b * sSup S2 ≤ c := by
  have A : ∀ y ∈ S2, a * sSup S1 + b * y ≤ c := by
    intro y hy
    rcases ha.eq_or_lt with h | h
    · subst h
      obtain ⟨x, hx⟩ := h1
      have := K x hx y hy
      simpa using this
    · have : sSup S1 ≤ (c - b * y) / a :=
        csSup_le h1 (fun x hx => by rw [le_div_iff₀ h]; linarith [K x hx y hy])
      rw [le_div_iff₀ h] at this; linarith
  rcases hb.eq_or_lt with h | h
  · subst h
    obtain ⟨y, hy⟩ := h2
    have := A y hy
    simpa using this
  · have : sSup S2 ≤ (c - a * sSup S1) / b :=
      csSup_le h2 (fun y hy => by rw [le_div_iff₀ h]; linarith [A y hy])
    rw [le_div_iff₀ h] at this; linarith

/-- Pointwise perspective inequality. -/
lemma persp2 (M : Instance J) (j : Fin J) {a b s1 s2 x1 x2 : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hx1 : x1 ∈ Set.Icc 0 M.u) (hx2 : x2 ∈ Set.Icc 0 M.u) :
    a * (s1 * M.r j x1) + b * (s2 * M.r j x2) ≤
      (a * s1 + b * s2) * M.r j ((a * s1 * x1 + b * s2 * x2) / (a * s1 + b * s2)) := by
  have h1 : 0 ≤ a * s1 := mul_nonneg ha hs1
  have h2 : 0 ≤ b * s2 := mul_nonneg hb hs2
  rcases (add_nonneg h1 h2).eq_or_lt with h | h
  · have e1 : a * s1 = 0 := by linarith
    have e2 : b * s2 = 0 := by linarith
    rw [← mul_assoc, ← mul_assoc, e1, e2]; simp
  · have key := (r_concave M j).2 hx1 hx2 (div_nonneg h1 h.le) (div_nonneg h2 h.le)
      (by rw [← add_div]; exact div_self h.ne')
    simp only [smul_eq_mul] at key
    have e : a * s1 / (a * s1 + b * s2) * x1 + b * s2 / (a * s1 + b * s2) * x2 =
        (a * s1 * x1 + b * s2 * x2) / (a * s1 + b * s2) := by field_simp
    rw [e] at key
    have := mul_le_mul_of_nonneg_left key h.le
    have e3 : (a * s1 + b * s2) * (a * s1 / (a * s1 + b * s2) * M.r j x1 +
        b * s2 / (a * s1 + b * s2) * M.r j x2) = a * (s1 * M.r j x1) + b * (s2 * M.r j x2) := by
      field_simp
    linarith

lemma Rev_conc (M : Instance J) (n : ℕ) : ∀ (d j : ℕ), J - j = d →
    ∀ (σ1 σ2 : Fin n → ℝ) (z1 z2 : Fin J → ℝ), (∀ t, 0 ≤ σ1 t) → (∀ t, 0 ≤ σ2 t) →
    (∀ i, 0 ≤ z1 i) → (∀ i, 0 ≤ z2 i) → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    a * Rev M n j σ1 z1 + b * Rev M n j σ2 z2 ≤
      Rev M n j (fun t => a * σ1 t + b * σ2 t) (fun i => a * z1 i + b * z2 i) := by
  intro d
  induction d with
  | zero =>
    intro j hj σ1 σ2 z1 z2 _ _ _ _ a b _ _ _
    rw [Rev_of_ge M n j (by omega), Rev_of_ge M n j (by omega), Rev_of_ge M n j (by omega)]; simp
  | succ d ih =>
    intro j hj σ1 σ2 z1 z2 hσ1 hσ2 hz1 hz2 a b ha hb hab
    have h : j < J := by omega
    have hσ : ∀ t, 0 ≤ a * σ1 t + b * σ2 t :=
      fun t => add_nonneg (mul_nonneg ha (hσ1 t)) (mul_nonneg hb (hσ2 t))
    have hz : ∀ i, 0 ≤ a * z1 i + b * z2 i :=
      fun i => add_nonneg (mul_nonneg ha (hz1 i)) (mul_nonneg hb (hz2 i))
    rw [Rev_of_lt M n j h σ1, Rev_of_lt M n j h σ2, Rev_of_lt M n j h]
    apply two_sup (feas_nonempty M n j h σ1 z1 hz1) (feas_nonempty M n j h σ2 z2 hz2) ha hb
    rintro _ ⟨α1, hα1, rfl⟩ _ ⟨α2, hα2, rfl⟩
    set jj : Fin J := ⟨j, h⟩ with hjj
    set σ : Fin n → ℝ := fun t => a * σ1 t + b * σ2 t with hσdef
    set z : Fin J → ℝ := fun i => a * z1 i + b * z2 i with hzdef
    set v : Fin n → ℝ := fun t => a * σ1 t * α1 t + b * σ2 t * α2 t with hvdef
    set α : Fin n → ℝ := fun t => v t / σ t with hαdef
    have hu := M.u_mem
    have hv0 : ∀ t, 0 ≤ v t := fun t =>
      add_nonneg (mul_nonneg (mul_nonneg ha (hσ1 t)) (hα1.1 t).1)
        (mul_nonneg (mul_nonneg hb (hσ2 t)) (hα2.1 t).1)
    have hvu : ∀ t, v t ≤ M.u * σ t := by
      intro t
      have e1 := mul_le_mul_of_nonneg_left (hα1.1 t).2 (mul_nonneg ha (hσ1 t))
      have e2 := mul_le_mul_of_nonneg_left (hα2.1 t).2 (mul_nonneg hb (hσ2 t))
      simp only [hvdef, hσdef]; linarith
    have hsa : ∀ t, σ t * α t = v t := by
      intro t
      rcases (hσ t).eq_or_lt with h0 | h0
      · have : v t = 0 := by
          have g1 := hvu t
          have g2 := hv0 t
          have e : σ t = 0 := h0.symm
          rw [e, mul_zero] at g1; linarith
        simp only [hαdef]; rw [this]; simp
      · simp only [hαdef]; exact mul_div_cancel₀ _ h0.ne'
    have hαmem : ∀ t, α t ∈ Set.Icc 0 M.u := by
      intro t
      rcases (hσ t).eq_or_lt with h0 | h0
      · have e : σ t = 0 := h0.symm
        simp only [hαdef]; rw [e]; simp [hu.1.le]
      · exact ⟨div_nonneg (hv0 t) h0.le, by simp only [hαdef]; rw [div_le_iff₀ h0]; exact hvu t⟩
    have hsum : ∑ t, σ t * α t = a * ∑ t, σ1 t * α1 t + b * ∑ t, σ2 t * α2 t := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro t _; rw [hsa]; simp only [hvdef]; ring
    have hfeas : α ∈ feas M n j h σ z := by
      refine ⟨hαmem, ?_⟩
      rw [hsum]
      have e1 := mul_le_mul_of_nonneg_left hα1.2 ha
      have e2 := mul_le_mul_of_nonneg_left hα2.2 hb
      simp only [hzdef]; linarith
    refine le_trans ?_ (le_csSup (val_bdd M n j h σ z hσ hz) ⟨α, hfeas, rfl⟩)
    obtain ⟨p1, _, p3⟩ := next_nonneg M n j h σ1 z1 hσ1 hz1 α1 hα1
    obtain ⟨q1, _, q3⟩ := next_nonneg M n j h σ2 z2 hσ2 hz2 α2 hα2
    have hih := ih (j + 1) (by omega) _ _ _ _ p1 q1 p3 q3 a b ha hb hab
    have eσ : (fun t => a * (σ1 t * M.zeta jj - M.zeta jj * σ1 t * α1 t) +
        b * (σ2 t * M.zeta jj - M.zeta jj * σ2 t * α2 t)) =
        (fun t => σ t * M.zeta jj - M.zeta jj * σ t * α t) := by
      funext t
      have := hsa t
      have e : M.zeta jj * σ t * α t = M.zeta jj * (σ t * α t) := by ring
      rw [e, this]; simp only [hvdef, hσdef]; ring
    have ez : (fun i => a * Function.update z1 jj (z1 jj - ∑ t, σ1 t * α1 t) i +
        b * Function.update z2 jj (z2 jj - ∑ t, σ2 t * α2 t) i) =
        Function.update z jj (z jj - ∑ t, σ t * α t) := by
      funext i
      rw [Function.update_apply, Function.update_apply, Function.update_apply, hsum]
      split_ifs
      · simp only [hzdef]; ring
      · rfl
    rw [eσ, ez] at hih
    have hpers : a * ∑ t, σ1 t * M.r jj (α1 t) + b * ∑ t, σ2 t * M.r jj (α2 t) ≤
        ∑ t, σ t * M.r jj (α t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro t _
      have := persp2 M jj ha hb (hσ1 t) (hσ2 t) (hα1.1 t) (hα2.1 t)
      exact this
    unfold val
    linarith

end CascadeCCAux4

open CascadeCCAux4 in
theorem solution {J : ℕ} (M : Instance J) (n j : ℕ) :
    ConcaveOn ℝ {p : (Fin n → ℝ) × (Fin J → ℝ) | 0 ≤ p.1 ∧ 0 ≤ p.2}
      (fun p => Rev M n j p.1 p.2) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _
    exact ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1),
      add_nonneg (smul_nonneg ha hx.2) (smul_nonneg hb hy.2)⟩
  · intro x hx y hy a b ha hb hab
    exact Rev_conc M n (J - j) j rfl x.1 y.1 x.2 y.2 (fun t => hx.1 t) (fun t => hy.1 t)
      (fun i => hx.2 i) (fun i => hy.2 i) a b ha hb hab
