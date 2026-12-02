-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_ext5_scale
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:58:16.87956+00:00
-- url     : https://prove2.me/submissions/6e5f52ad-d057-400d-9e9f-95d2be6493f6

import Definitions.hex_5f.hex_07.Def_HodgeComputerFPT_CechOmegaLift_Ext5

set_option autoImplicit false

noncomputable section

open HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section Ext5ScaleProof

private def adjCycle (a : ℕ) : ∀ (k : ℕ), a + k < 5 → Equiv.Perm (Fin 5)
  | 0, _ => 1
  | k + 1, hk => adjCycle a k (by omega) * Equiv.swap ⟨a + k, by omega⟩ ⟨a + k + 1, hk⟩

private lemma sign_adjCycle (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5),
    (Equiv.Perm.sign (adjCycle a k hk) : ℤ) = (-1 : ℤ) ^ k
  | 0, _ => by simp [adjCycle]
  | k + 1, hk => by
    have hne : (⟨a + k, by omega⟩ : Fin 5) ≠ ⟨a + k + 1, hk⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [adjCycle, map_mul, Units.val_mul, sign_adjCycle a k (by omega),
      Equiv.Perm.sign_swap hne]
    simp [pow_succ]

private lemma adjCycle_apply (a : ℕ) : ∀ (k : ℕ) (hk : a + k < 5) (j : Fin 5),
    (adjCycle a k hk j).1 =
      if j.1 < a then j.1
      else if j.1 < a + k then j.1 + 1
      else if j.1 = a + k then a
      else j.1
  | 0, _, j => by
    simp only [adjCycle, Equiv.Perm.coe_one, id_eq, add_zero]
    split_ifs <;> omega
  | k + 1, hk, j => by
    rw [adjCycle, Equiv.Perm.mul_apply, adjCycle_apply a k (by omega)]
    have hj : (Equiv.swap (⟨a + k, by omega⟩ : Fin 5) ⟨a + k + 1, hk⟩ j).1 =
        if j.1 = a + k then a + k + 1 else if j.1 = a + k + 1 then a + k else j.1 := by
      by_cases h1 : j = ⟨a + k, by omega⟩
      · subst h1; simp
      · by_cases h2 : j = ⟨a + k + 1, hk⟩
        · subst h2
          simp
        · have hv1 : j.1 ≠ a + k := fun h => h1 (Fin.ext h)
          have hv2 : j.1 ≠ a + k + 1 := fun h => h2 (Fin.ext h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [hv1, hv2]
    rw [hj]
    split_ifs <;> omega

/-- Universal 6-index Plücker identity on `Fin 5`: for any `x : Fin 6 → Fin 5` and any
`v : Fin 5 → A` into a commutative ring `A`, `∑ k : Fin 6, (-1)^k • v (x k) * eps5 (x ∘ k.succAbove) = 0`. -/
theorem eps5_plucker {A : Type*} [CommRing A] (x : Fin 6 → Fin 5) (v : Fin 5 → A) :
    ∑ k : Fin 6, ((-1 : ℤ) ^ k.1) • (v (x k) * (eps5 (x ∘ k.succAbove) : A)) = 0 := by
  have hnotinj : ¬ Function.Injective x := fun hinj => by
    have := Fintype.card_le_of_injective x hinj
    simp at this
  obtain ⟨a₀, b₀, hxeq₀, hne₀⟩ : ∃ a b : Fin 6, x a = x b ∧ a ≠ b := by
    by_contra hall; push Not at hall
    exact hnotinj fun a b hab => hall a b hab
  obtain ⟨a, b, hab, hxeq⟩ : ∃ a b : Fin 6, a < b ∧ x a = x b := by
    rcases lt_or_gt_of_ne hne₀ with hlt | hgt
    · exact ⟨a₀, b₀, hlt, hxeq₀⟩
    · exact ⟨b₀, a₀, hgt, hxeq₀.symm⟩
  -- Every `k ∉ {a, b}` has both `a` and `b` in the range of `k.succAbove`, so `eps5 = 0`:
  have hzero : ∀ k : Fin 6, k ≠ a → k ≠ b → eps5 (x ∘ k.succAbove) = 0 := by
    intro k hka hkb
    obtain ⟨ia, hia⟩ := Fin.exists_succAbove_eq hka.symm
    obtain ⟨ib, hib⟩ := Fin.exists_succAbove_eq hkb.symm
    have hiab : ia ≠ ib := fun h => hab.ne (by rw [← hia, ← hib, h])
    exact eps5_eq_zero_of_eq hiab (by simp only [Function.comp_apply, hia, hib, hxeq])
  have hsum : ∑ k : Fin 6, ((-1 : ℤ) ^ k.1) • (v (x k) * (eps5 (x ∘ k.succAbove) : A)) =
      ((-1 : ℤ) ^ a.1) • (v (x a) * (eps5 (x ∘ a.succAbove) : A)) +
      ((-1 : ℤ) ^ b.1) • (v (x b) * (eps5 (x ∘ b.succAbove) : A)) := by
    rw [Finset.sum_eq_add a b hab.ne]
    · intro k _ ⟨hka, hkb⟩; rw [hzero k hka hkb]; simp
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  -- Relate `x ∘ a.succAbove` to `(x ∘ b.succAbove) ∘ adjCycle a.1 (b.1 - a.1 - 1) _`:
  have hlt5 : a.1 + (b.1 - a.1 - 1) < 5 := by have := b.2; omega
  let σ : Equiv.Perm (Fin 5) := adjCycle a.1 (b.1 - a.1 - 1) hlt5
  have hcomp : x ∘ a.succAbove = (x ∘ b.succAbove) ∘ σ := by
    funext j
    simp only [Function.comp_apply]
    have hσv := adjCycle_apply a.1 (b.1 - a.1 - 1) hlt5 j
    have ha_val : (a.succAbove j).1 = if j.1 < a.1 then j.1 else j.1 + 1 := by
      by_cases h : j.castSucc < a
      · rw [Fin.succAbove_of_castSucc_lt a j h]
        have h' : j.1 < a.1 := h
        simp [h']
      · rw [Fin.succAbove_of_le_castSucc a j (not_lt.mp h)]
        have h' : ¬ j.1 < a.1 := fun hl => h hl
        simp [h']
    have hb_val : (b.succAbove (σ j)).1 = if (σ j).1 < b.1 then (σ j).1 else (σ j).1 + 1 := by
      by_cases h : (σ j).castSucc < b
      · rw [Fin.succAbove_of_castSucc_lt b (σ j) h]
        have h' : (σ j).1 < b.1 := h
        simp [h']
      · rw [Fin.succAbove_of_le_castSucc b (σ j) (not_lt.mp h)]
        have h' : ¬ (σ j).1 < b.1 := fun hl => h hl
        simp [h']
    by_cases h1 : j.1 + 1 = b.1
    · have ha1 : a.succAbove j = b := Fin.ext (by rw [ha_val]; split_ifs <;> omega)
      have hb1 : b.succAbove (σ j) = a := Fin.ext (by
        rw [hb_val, hσv]; split_ifs <;> omega)
      rw [ha1, hb1, hxeq]
    · congr 1; apply Fin.ext
      rw [ha_val, hb_val, hσv]
      split_ifs <;> omega
  rw [hcomp, eps5_comp_perm, sign_adjCycle a.1 (b.1 - a.1 - 1) hlt5, hxeq]
  push_cast
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  have hparity : ((-1 : A) ^ a.1) * ((-1 : A) ^ (b.1 - a.1 - 1)) + (-1 : A) ^ b.1 = 0 := by
    rw [← pow_add, show a.1 + (b.1 - a.1 - 1) = b.1 - 1 by omega]
    have hb1 : b.1 = (b.1 - 1) + 1 := by omega
    conv_rhs => rw [← zero_mul ((-1 : A) ^ (b.1 - 1))]
    conv_lhs => arg 2; rw [hb1, pow_succ]
    ring
  calc
    (-1 : A) ^ a.1 * (v (x b) * ((-1 : A) ^ (b.1 - a.1 - 1) * (eps5 (x ∘ b.succAbove) : A))) +
        (-1 : A) ^ b.1 * (v (x b) * (eps5 (x ∘ b.succAbove) : A))
      = (((-1 : A) ^ a.1) * ((-1 : A) ^ (b.1 - a.1 - 1)) + (-1 : A) ^ b.1) *
          (v (x b) * (eps5 (x ∘ b.succAbove) : A)) := by ring
    _ = 0 := by rw [hparity, zero_mul]

/-- Explicit 6-term form of `eps5_plucker` on `![m, i, j, p, q, r]`. -/
theorem eps5_plucker6 {A : Type*} [CommRing A] (v : Fin 5 → A) (m i j p q r : Fin 5) :
    v j * (eps5 ![m, i, p, q, r] : A) - v i * (eps5 ![m, j, p, q, r] : A) +
      v m * (eps5 ![i, j, p, q, r] : A) =
    v p * (eps5 ![m, i, j, q, r] : A) - v q * (eps5 ![m, i, j, p, r] : A) +
      v r * (eps5 ![m, i, j, p, q] : A) := by
  have h := eps5_plucker ![m, i, j, p, q, r] v
  rw [Fin.sum_univ_six] at h
  have h0 : ![m, i, j, p, q, r] ∘ (0 : Fin 6).succAbove = ![i, j, p, q, r] := by
    funext k; fin_cases k <;> rfl
  have h1 : ![m, i, j, p, q, r] ∘ (1 : Fin 6).succAbove = ![m, j, p, q, r] := by
    funext k; fin_cases k <;> rfl
  have h2 : ![m, i, j, p, q, r] ∘ (2 : Fin 6).succAbove = ![m, i, p, q, r] := by
    funext k; fin_cases k <;> rfl
  have h3 : ![m, i, j, p, q, r] ∘ (3 : Fin 6).succAbove = ![m, i, j, q, r] := by
    funext k; fin_cases k <;> rfl
  have h4 : ![m, i, j, p, q, r] ∘ (4 : Fin 6).succAbove = ![m, i, j, p, r] := by
    funext k; fin_cases k <;> rfl
  have h5 : ![m, i, j, p, q, r] ∘ (5 : Fin 6).succAbove = ![m, i, j, p, q] := by
    funext k; fin_cases k <;> rfl
  rw [h0, h1, h2, h3, h4, h5] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 6) : ℕ) = 3 from rfl, show ((4 : Fin 6) : ℕ) = 4 from rfl,
    show ((5 : Fin 6) : ℕ) = 5 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val, pow_zero, pow_one, zsmul_eq_mul, Int.cast_one,
    Int.cast_neg, Int.cast_pow] at h
  linear_combination h

/-- If `eps5 y ≠ 0`, then `y` is bijective so `∑ k, wt5 (y k) = 6`. -/
lemma sum_wt5_of_eps5_ne_zero {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0) :
    ∑ k : Fin 5, wt5 (y k) = 6 := by
  have hb : Function.Bijective y := by
    by_contra hnb; exact hy (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
  rw [Fintype.sum_bijective y hb _ _ (fun _ => rfl)]
  exact sum_wt5

/-- If `eps5 y ≠ 0`, then `∏ k, c (y k) = ∏ s, c s` for any `c : Fin 5 → R`. -/
lemma prod_of_eps5_ne_zero {R : Type*} [CommMonoid R] {y : Fin 5 → Fin 5} (hy : eps5 y ≠ 0)
    (c : Fin 5 → R) : ∏ k : Fin 5, c (y k) = ∏ s : Fin 5, c s := by
  have hb : Function.Bijective y := by
    by_contra hnb; exact hy (by unfold eps5; exact dite_eq_right_iff.mpr fun h => (hnb h).elim)
  exact Fintype.prod_bijective y hb _ _ (fun _ => rfl)

lemma eps5_shift_2 (a b c d e : Fin 5) :
    eps5 ![c, a, b, d, e] = eps5 ![a, b, c, d, e] := by
  have h1 : ![c, a, b, d, e] = ![a, c, b, d, e] ∘ Equiv.swap (0 : Fin 5) 1 := by
    funext k; fin_cases k <;> rfl
  have h2 : ![a, c, b, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (1 : Fin 5) 2 := by
    funext k; fin_cases k <;> rfl
  rw [h1, eps5_swap _ (by decide), h2, eps5_swap _ (by decide), neg_neg]

lemma eps5_shift_3 (a b c d e : Fin 5) :
    eps5 ![d, a, b, c, e] = -eps5 ![a, b, c, d, e] := by
  have h1 : ![d, a, b, c, e] = ![c, a, b, d, e] ∘ Equiv.swap (0 : Fin 5) 3 := by
    funext k; fin_cases k <;> rfl
  rw [h1, eps5_swap _ (by decide), eps5_shift_2]

lemma eps5_shift_4 (a b c d e : Fin 5) :
    eps5 ![e, a, b, c, d] = eps5 ![a, b, c, d, e] := by
  have h1 : ![e, a, b, c, d] = ![d, a, b, c, e] ∘ Equiv.swap (0 : Fin 5) 4 := by
    funext k; fin_cases k <;> rfl
  rw [h1, eps5_swap _ (by decide), eps5_shift_3, neg_neg]

lemma eps5_swap_01 (a b c d e : Fin 5) :
    eps5 ![b, a, c, d, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![b, a, c, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 1 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_12 (a b c d e : Fin 5) :
    eps5 ![a, c, b, d, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![a, c, b, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (1 : Fin 5) 2 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_23 (a b c d e : Fin 5) :
    eps5 ![a, b, d, c, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![a, b, d, c, e] = ![a, b, c, d, e] ∘ Equiv.swap (2 : Fin 5) 3 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_34 (a b c d e : Fin 5) :
    eps5 ![a, b, c, e, d] = -eps5 ![a, b, c, d, e] := by
  have h : ![a, b, c, e, d] = ![a, b, c, d, e] ∘ Equiv.swap (3 : Fin 5) 4 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_02 (a b c d e : Fin 5) :
    eps5 ![c, b, a, d, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![c, b, a, d, e] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 2 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_03 (a b c d e : Fin 5) :
    eps5 ![d, b, c, a, e] = -eps5 ![a, b, c, d, e] := by
  have h : ![d, b, c, a, e] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 3 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

lemma eps5_swap_04 (a b c d e : Fin 5) :
    eps5 ![e, b, c, d, a] = -eps5 ![a, b, c, d, e] := by
  have h : ![e, b, c, d, a] = ![a, b, c, d, e] ∘ Equiv.swap (0 : Fin 5) 4 := by
    funext k; fin_cases k <;> rfl
  rw [h, eps5_swap _ (by decide)]

section ExtFormsProof

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

private lemma ιA_sq (x : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A x = 0 :=
  ExteriorAlgebra.ι_sq_zero x

private lemma ιA_anticomm (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y = -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := A) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma ιA_mul_mem2 (x y : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y ∈ ⋀[A]^2 (KaehlerDifferential K A) := by
  have hx : ExteriorAlgebra.ι A x ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  have hy : ExteriorAlgebra.ι A y ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem hx hy

private lemma ιA_mul3_mem3 (x y z : KaehlerDifferential K A) :
    ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A z ∈
      ⋀[A]^3 (KaehlerDifferential K A) := by
  have hz : ExteriorAlgebra.ι A z ∈ ⋀[A]^1 (KaehlerDifferential K A) := by simp
  exact SetLike.GradedMul.mul_mem (ιA_mul_mem2 x y) hz

lemma sumPairs_congr {c₁ c₂ : Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ a b : Fin 5, a < b → c₁ a b = c₂ a b) :
    sumPairs c₁ ω = sumPairs c₂ ω := by
  apply Subtype.ext
  simp only [sumPairs_val]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte, h a b hab]
  · simp only [hab, ↓reduceIte]

lemma sumTriples_congr {c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A} (ω : Fin 5 → KaehlerDifferential K A)
    (h : ∀ p q r : Fin 5, p < q → q < r → c₁ p q r = c₂ p q r) :
    sumTriples c₁ ω = sumTriples c₂ ω := by
  apply Subtype.ext
  simp only [sumTriples_val]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hpqr : p < q ∧ q < r
  · simp only [hpqr, h p q r hpqr.1 hpqr.2]
  · simp only [hpqr, ↓reduceIte]

lemma sumPairs_add (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b + c₂ a b) ω = sumPairs c₁ ω + sumPairs c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_add, sumPairs_val, sumPairs_val, sumPairs_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [add_smul]

lemma sumPairs_sub (c₁ c₂ : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => c₁ a b - c₂ a b) ω = sumPairs c₁ ω - sumPairs c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_sub, sumPairs_val, sumPairs_val, sumPairs_val]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sumPairs_smul (r : A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumPairs (fun a b => r * c a b) ω = r • sumPairs c ω := by
  apply Subtype.ext
  rw [SetLike.val_smul, sumPairs_val, sumPairs_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [mul_smul]

lemma sumTriples_add (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r + c₂ p q r) ω = sumTriples c₁ ω + sumTriples c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_add, sumTriples_val, sumTriples_val, sumTriples_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [add_smul]

lemma sumTriples_sub (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => c₁ p q r - c₂ p q r) ω = sumTriples c₁ ω - sumTriples c₂ ω := by
  apply Subtype.ext
  rw [Submodule.coe_sub, sumTriples_val, sumTriples_val, sumTriples_val]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_smul]

lemma sumTriples_smul (s : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriples (fun p q r => s * c p q r) ω = s • sumTriples c ω := by
  apply Subtype.ext
  rw [SetLike.val_smul, sumTriples_val, sumTriples_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [mul_smul]

/-- Wedge of a 1-form `∑ s, u s • ω s` with a 1-form `∑ a, c a • ω a` in ordered pairs. -/
lemma wedge1_mul_sumSingles (u c : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ a : Fin 5, c a • ExteriorAlgebra.ι A (ω a)) =
    (sumPairs (fun a b => u a * c b - u b * c a) ω).1 := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  -- Split each `(s, a)` into `s < a`, `s = a` (= 0), and `a < s` (negated & swapped):
  have hsplit : ∀ s a : Fin 5,
      (u s * c a) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a)) =
      (if s < a then (u s * c a) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a)) else 0) +
      (if a < s then (-(u s * c a)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s)) else 0) := by
    intro s a
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
      rw [ιA_anticomm (ω s) (ω a), smul_neg, neg_smul]
  trans (∑ s : Fin 5, ∑ a : Fin 5,
      ((if s < a then (u s * c a) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a)) else 0) +
       (if a < s then (-(u s * c a)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s)) else 0)))
  · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => hsplit s a
  simp_rw [Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [sumPairs_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

/-- Wedge of a 1-form `∑ s, u s • ω s` with an ordered 2-form `sumPairs c ω` in ordered triples. -/
lemma wedge1_mul_sumPairs (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A)
    (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * (sumPairs c ω).1 =
    (sumTriples (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω).1 := by
  change (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) *
      (∑ a : Fin 5, ∑ b : Fin 5, if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) = _
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ s a b : Fin 5,
      (u s • ExteriorAlgebra.ι A (ω s)) *
        (if a < b then c a b • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) =
      (if s < a ∧ a < b then (u s * c a b) • (ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b)) else 0) +
      (if a < s ∧ s < b then (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b)) else 0) +
      (if a < b ∧ b < s then (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s)) else 0) := by
    intro s a b
    by_cases hab : a < b
    · rw [ite_eq_left_iff.mpr fun h => (h hab).elim, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, ← mul_assoc]
      rcases lt_trichotomy s a with hsa | rfl | has
      · have h0 : s < a ∧ a < b := ⟨hsa, hab⟩
        have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hsa h.1
        have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm (lt_trans hsa hab) h.2
        rw [ite_eq_left_iff.mpr fun h => (h h0).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
          ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero]
      · have h0 : ¬ (s < s ∧ s < b) := fun h => lt_irrefl _ h.1
        have h1 : ¬ (s < s ∧ s < b) := h0
        have h2 : ¬ (s < b ∧ b < s) := fun h => lt_asymm hab h.2
        rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
          ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero, ιA_sq, zero_mul, smul_zero]
      · rcases lt_trichotomy s b with hsb | rfl | hbs
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : a < s ∧ s < b := ⟨has, hsb⟩
          have h2 : ¬ (a < b ∧ b < s) := fun h => lt_asymm hsb h.2
          rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_left_iff.mpr fun h => (h h1).elim,
            ite_eq_right_iff.mpr fun h => (h2 h).elim, zero_add, add_zero,
            ιA_anticomm (ω s) (ω a), neg_mul, smul_neg, neg_smul]
        · have h0 : ¬ (s < a ∧ a < s) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < s) := fun h => lt_irrefl _ h.2
          have h2 : ¬ (a < s ∧ s < s) := h1
          rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
            ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero,
            ιA_anticomm (ω s) (ω a), neg_mul, mul_assoc, ιA_sq, mul_zero, neg_zero, smul_zero]
        · have h0 : ¬ (s < a ∧ a < b) := fun h => lt_asymm has h.1
          have h1 : ¬ (a < s ∧ s < b) := fun h => lt_asymm hbs h.2
          have h2 : a < b ∧ b < s := ⟨hab, hbs⟩
          rw [ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
            ite_eq_left_iff.mpr fun h => (h h2).elim, zero_add, zero_add,
            ιA_anticomm (ω s) (ω a), neg_mul, mul_assoc, ιA_anticomm (ω s) (ω b),
            mul_neg, neg_neg, ← mul_assoc]
    · have h0 : ¬ (s < a ∧ a < b) := fun h => hab h.2
      have h1 : ¬ (a < s ∧ s < b) := fun h => hab (lt_trans h.1 h.2)
      have h2 : ¬ (a < b ∧ b < s) := fun h => hab h.1
      rw [ite_eq_right_iff.mpr fun h => (hab h).elim, mul_zero,
        ite_eq_right_iff.mpr fun h => (h0 h).elim, ite_eq_right_iff.mpr fun h => (h1 h).elim,
        ite_eq_right_iff.mpr fun h => (h2 h).elim, add_zero, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib]
  -- Reindex the 2nd sum `(s, a, b) ↦ (a, s, b)` and 3rd sum `(s, a, b) ↦ (a, b, s)`:
  have hS2 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < s ∧ s < b then (-(u s * c a b)) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω s) * ExteriorAlgebra.ι A (ω b)) else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then (-(u q * c p r)) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0 := by
    rw [Finset.sum_comm]
  have hS3 : (∑ s : Fin 5, ∑ a : Fin 5, ∑ b : Fin 5,
        if a < b ∧ b < s then (u s * c a b) • (ExteriorAlgebra.ι A (ω a) * ExteriorAlgebra.ι A (ω b) * ExteriorAlgebra.ι A (ω s)) else 0) =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then (u r * c p q) • (ExteriorAlgebra.ι A (ω p) * ExteriorAlgebra.ι A (ω q) * ExteriorAlgebra.ι A (ω r)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
  rw [hS2, hS3, sumTriples_val]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp [sub_eq_add_neg, add_smul]

lemma ThetaForm_self (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i : Fin 5) :
    ThetaForm z ω i i = 0 := by
  apply Subtype.ext
  rw [ThetaForm, sumPairs_val, Submodule.coe_zero]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs
  · have hz : ∀ m : Fin 5, eps5 ![m, i, i, a, b] = 0 := fun m =>
      eps5_eq_zero_of_eq (a := (1 : Fin 5)) (b := 2) (by decide) rfl
    simp [hz]
  · rfl

lemma ThetaForm_anticomm (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    ThetaForm z ω j i = -ThetaForm z ω i j := by
  apply Subtype.ext
  rw [Submodule.coe_neg, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← neg_smul, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    rw [eps5_swap_12, Int.cast_neg, mul_neg]
  · simp

theorem PhiForm_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i : Fin 5) :
    PhiForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i =
    (lam ^ (6 - wt5 i)) • PhiForm z ω i := by
  apply Subtype.ext
  let η : Fin 5 → DeRhamAlg K A := fun s => ExteriorAlgebra.ι A (ω s)
  let dl : DeRhamAlg K A := ExteriorAlgebra.ι A dlam
  have hdl2 : dl * dl = 0 := ιA_sq dlam
  have hηdl : ∀ s : Fin 5, η s * dl = -(dl * η s) := fun s => ιA_anticomm (ω s) dlam
  -- Expand each triple product `(lam^{w_p} η_p + c_p dl) * (lam^{w_q} η_q + c_q dl) * (lam^{w_r} η_r + c_r dl)`:
  have hprod3 : ∀ p q r : Fin 5,
      ExteriorAlgebra.ι A (lam ^ wt5 p • ω p + ((wt5 p : A) * z p * lam ^ (wt5 p - 1)) • dlam) *
      ExteriorAlgebra.ι A (lam ^ wt5 q • ω q + ((wt5 q : A) * z q * lam ^ (wt5 q - 1)) • dlam) *
      ExteriorAlgebra.ι A (lam ^ wt5 r • ω r + ((wt5 r : A) * z r * lam ^ (wt5 r - 1)) • dlam) =
      (lam ^ (wt5 p + wt5 q + wt5 r)) • (η p * η q * η r) +
      dl * (
        ((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
        ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
        ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q)) := by
    intro p q r
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    have hz1 : η p * dl * dl = 0 := by rw [mul_assoc, hdl2, mul_zero]
    have hz2 : dl * η q * dl = 0 := by rw [mul_assoc, hηdl q, mul_neg, ← mul_assoc, hdl2, zero_mul, neg_zero]
    have hz3 : dl * dl * η r = 0 := by rw [hdl2, zero_mul]
    have hz4 : dl * dl * dl = 0 := by rw [hdl2, zero_mul]
    have hm1 : η p * η q * dl = dl * (η p * η q) := by
      rw [mul_assoc, hηdl q, mul_neg, ← mul_assoc, hηdl p, neg_mul, neg_neg, mul_assoc]
    have hm2 : η p * dl * η r = -(dl * (η p * η r)) := by
      rw [hηdl p, neg_mul, mul_assoc]
    have hm3 : dl * η q * η r = dl * (η q * η r) := mul_assoc _ _ _
    change _ = _
    dsimp only [η, dl] at hz1 hz2 hz3 hz4 hm1 hm2 hm3 ⊢
    rw [hz1, hz2, hz3, hz4, hm1, hm2, hm3]
    simp only [smul_zero, add_zero, mul_sub, Algebra.mul_smul_comm, smul_neg]
    have hp1 : lam ^ wt5 r * (lam ^ wt5 q * lam ^ wt5 p) = lam ^ (wt5 p + wt5 q + wt5 r) := by
      rw [pow_add, pow_add]; ring
    have hp2 : ((wt5 r : A) * z r * lam ^ (wt5 r - 1)) * (lam ^ wt5 q * lam ^ wt5 p) =
        (wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1)) := by
      rw [pow_add, pow_add]; ring
    have hp3 : lam ^ wt5 r * (((wt5 q : A) * z q * lam ^ (wt5 q - 1)) * lam ^ wt5 p) =
        (wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r) := by
      rw [pow_add, pow_add]; ring
    have hp4 : lam ^ wt5 r * (lam ^ wt5 q * ((wt5 p : A) * z p * lam ^ (wt5 p - 1))) =
        (wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r) := by
      rw [pow_add, pow_add]; ring
    rw [hp1, hp2, hp3, hp4]
    abel
  -- Helper: symmetric * antisymmetric cancellation in `∑_m ∑_{a < b} ...`:
  have hkill : ∀ (S : Fin 5 → Fin 5 → DeRhamAlg K A),
      (∀ u v, S v u = -S u v) → (∀ u, S u u = 0) →
      (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
        if p < q ∧ q < r then
          (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
            (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • S q r -
             ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • S p r +
             ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • S p q)
        else 0) = 0 := by
    intro S hSanti hSdiag
    -- Every nonzero term has `{m, i, p, q, r} = Fin 5`, so the exponent of `lam` is `5 - wt5 i`!
    have hexp : ∀ m p q r : Fin 5, eps5 ![m, i, p, q, r] ≠ 0 →
        wt5 m + (wt5 p - 1 + wt5 q + wt5 r) = 5 - wt5 i ∧
        wt5 m + (wt5 p + (wt5 q - 1) + wt5 r) = 5 - wt5 i ∧
        wt5 m + (wt5 p + wt5 q + (wt5 r - 1)) = 5 - wt5 i := by
      intro m p q r hne
      have hs := sum_wt5_of_eps5_ne_zero hne
      rw [Fin.sum_univ_five] at hs
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
      have hp := wt5_pos p; have hq := wt5_pos q; have hr := wt5_pos r; have hi := wt5_le_two i
      omega
    -- Rewrite each term factoring out `lam ^ (5 - wt5 i)` and grouping by `(a < b)`:
    let W : Fin 5 → A := fun s => (wt5 s : A) * z s
    have hcoeff : ∀ p q r : Fin 5,
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • S q r -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • S p r +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • S p q) =
        lam ^ (5 - wt5 i) • ∑ m : Fin 5,
          ((W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r -
           (W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r +
           (W m * W r * (eps5 ![m, i, p, q, r] : A)) • S p q) := by
      intro p q r
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, p, q, r] = 0
      · simp [hne]
      · obtain ⟨he1, he2, he3⟩ := hexp m p q r hne
        simp only [smul_add, smul_sub, smul_smul, W]
        have h1 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) *
            ((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) =
            lam ^ (5 - wt5 i) * ((wt5 m : A) * z m * ((wt5 p : A) * z p) * (eps5 ![m, i, p, q, r] : A)) := by
          rw [← he1, pow_add]; ring
        have h2 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) *
            ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) =
            lam ^ (5 - wt5 i) * ((wt5 m : A) * z m * ((wt5 q : A) * z q) * (eps5 ![m, i, p, q, r] : A)) := by
          rw [← he2, pow_add]; ring
        have h3 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) *
            ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) =
            lam ^ (5 - wt5 i) * ((wt5 m : A) * z m * ((wt5 r : A) * z r) * (eps5 ![m, i, p, q, r] : A)) := by
          rw [← he3, pow_add]; ring
        rw [h1, h2, h3]
    simp_rw [hcoeff]
    have hpull : ∀ (f : Fin 5 → Fin 5 → Fin 5 → DeRhamAlg K A),
        (∑ p, ∑ q, ∑ r, if p < q ∧ q < r then lam ^ (5 - wt5 i) • f p q r else 0) =
        lam ^ (5 - wt5 i) • (∑ p, ∑ q, ∑ r, if p < q ∧ q < r then f p q r else 0) := by
      intro f; simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp
    rw [hpull]
    suffices hcore :
        (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then
            ∑ m : Fin 5,
              ((W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r -
               (W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r +
               (W m * W r * (eps5 ![m, i, p, q, r] : A)) • S p q)
          else 0) = 0 by rw [hcore, smul_zero]
    -- Rewrite each `S a b` with `a < b` as sum over the OTHER 2 indices `(m, t)` with `eps5 ![m, i, t, a, b]`:
    -- Notice: `W m * W t * eps5 ![m, i, t, a, b]` is antisymmetric in `(m, t)`!
    have hantisym : ∀ a b : Fin 5,
        ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b = 0 := by
      intro a b
      simp_rw [← Finset.sum_smul]
      suffices h0 : ∑ m : Fin 5, ∑ t : Fin 5, W m * W t * (eps5 ![m, i, t, a, b] : A) = 0 by
        rw [h0, zero_smul]
      -- Split into `m < t`, `m = t`, `t < m` (cancels by `eps5_swap_02`):
      have hsp : ∀ m t : Fin 5,
          W m * W t * (eps5 ![m, i, t, a, b] : A) =
          (if m < t then W m * W t * (eps5 ![m, i, t, a, b] : A) else 0) +
          (if t < m then -(W t * W m * (eps5 ![t, i, m, a, b] : A)) else 0) := by
        intro m t
        rcases lt_trichotomy m t with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · have hz : eps5 ![m, i, m, a, b] = 0 := eps5_eq_zero_of_eq (a := 0) (b := 2) (by decide) rfl
          simp [hz]
        · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
          rw [eps5_swap_02 t i m a b, Int.cast_neg]; ring
      trans (∑ m : Fin 5, ∑ t : Fin 5,
          ((if m < t then W m * W t * (eps5 ![m, i, t, a, b] : A) else 0) +
           (if t < m then -(W t * W m * (eps5 ![t, i, m, a, b] : A)) else 0)))
      · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => hsp m t
      simp_rw [Finset.sum_add_distrib]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      have hneg_ite : ∀ (t m : Fin 5),
          (if t < m then -(W t * W m * (eps5 ![t, i, m, a, b] : A)) else 0) =
          -(if t < m then W t * W m * (eps5 ![t, i, m, a, b] : A) else 0) := by
        intro t m; split_ifs <;> simp
      simp_rw [hneg_ite, Finset.sum_neg_distrib]
      exact add_neg_cancel _
    -- Show `hcore = ∑ a < b, ∑ m, ∑ t, (W m * W t * eps5 ![m, i, t, a, b]) • S a b`:
    have hreidx :
        (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
          if p < q ∧ q < r then
            ∑ m : Fin 5,
              ((W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r -
               (W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r +
               (W m * W r * (eps5 ![m, i, p, q, r] : A)) • S p q)
          else 0) =
        ∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b
        else 0 := by
      -- For fixed `a < b` and `m`, split `∑ t` into `t < a`, `t = a` (=0), `a < t < b`, `t = b` (=0), `b < t`:
      have hinner : ∀ a b : Fin 5, a < b →
          (∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b) =
          (∑ t : Fin 5, if t < a then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0) := by
        intro a b hab
        rw [Finset.sum_comm]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rcases lt_trichotomy t a with hta | rfl | hat
        · have h1 : ¬ (a < t ∧ t < b) := fun h => lt_asymm hta h.1
          have h2 : ¬ (b < t) := fun h => lt_asymm (lt_trans hta hab) h
          simp [hta, h1, h2]
        · have h1 : ¬ (t < t) := lt_irrefl _
          have h3 : ¬ (b < t) := not_lt.mpr (le_of_lt hab)
          simp only [h1, h3, false_and, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [eps5_eq_zero_of_eq (a := 2) (b := 3) (by decide) rfl]; simp
        · rcases lt_trichotomy t b with htb | rfl | hbt
          · have h1 : ¬ (t < a) := not_lt.mpr (le_of_lt hat)
            have h2 : ¬ (b < t) := not_lt.mpr (le_of_lt htb)
            simp only [h1, h2, hat, htb, and_self, ↓reduceIte, zero_add, add_zero]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [eps5_swap_23 m i a t b, Int.cast_neg, mul_neg, neg_smul]
          · have h1 : ¬ (t < a) := not_lt.mpr (le_of_lt hat)
            have h3 : ¬ (t < t) := lt_irrefl _
            simp only [h1, h3, and_false, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun m _ => ?_
            rw [eps5_eq_zero_of_eq (a := 2) (b := 4) (by decide) rfl]; simp
          · have h1 : ¬ (t < a) := not_lt.mpr (le_of_lt hat)
            have h2 : ¬ (a < t ∧ t < b) := fun h => lt_asymm hbt h.2
            simp only [h1, h2, hbt, ↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hrot : eps5 ![m, i, t, a, b] = eps5 ![m, i, a, b, t] := by
              rw [eps5_swap_23 m i a t b, eps5_swap_34 m i a b t, neg_neg]
            rw [hrot]
      symm
      trans (∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          (∑ t : Fin 5, if t < a then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0)
        else 0)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hab
        · exact hinner a b hab
        · rfl
      -- Distribute `if a < b` across the 3 sums and reindex `(a, b, t)` to `(p, q, r)`:
      have hdist : ∀ a b : Fin 5,
          (if a < b then
            (∑ t : Fin 5, if t < a then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
            (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
            (∑ t : Fin 5, if b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0)
          else 0) =
          (∑ t : Fin 5, if t < a ∧ a < b then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) +
          (∑ t : Fin 5, if a < b ∧ b < t then ∑ m, (W m * W t * (eps5 ![m, i, a, b, t] : A)) • S a b else 0) := by
        intro a b
        by_cases hab : a < b
        · simp [hab]
        · simp only [hab, ↓reduceIte, and_false, false_and, Finset.sum_const_zero, add_zero, zero_add]
          symm
          refine Finset.sum_eq_zero fun t _ => ?_
          have hnt : ¬ (a < t ∧ t < b) := fun h => hab (lt_trans h.1 h.2)
          simp [hnt]
      simp_rw [hdist, Finset.sum_add_distrib]
      have h1 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ t : Fin 5,
            if t < a ∧ a < b then ∑ m, (W m * W t * (eps5 ![m, i, t, a, b] : A)) • S a b else 0) =
          ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
            if p < q ∧ q < r then ∑ m, (W m * W p * (eps5 ![m, i, p, q, r] : A)) • S q r else 0 := by
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      have h2 : (∑ a : Fin 5, ∑ b : Fin 5, ∑ t : Fin 5,
            if a < t ∧ t < b then ∑ m, -(W m * W t * (eps5 ![m, i, a, t, b] : A)) • S a b else 0) =
          ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
            if p < q ∧ q < r then ∑ m, -(W m * W q * (eps5 ![m, i, p, q, r] : A)) • S p r else 0 := by
        refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_comm]
      rw [h1, h2]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
      split_ifs
      · simp only [← Finset.sum_add_distrib, sub_eq_add_neg, neg_smul]
      · simp
    rw [hreidx]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs
    · exact hantisym a b
    · rfl
  -- Combine `hprod3` and `hkill`!
  rw [SetLike.val_smul, PhiForm, PhiForm, sumTriples_val, sumTriples_val]
  simp_rw [hprod3, smul_add]
  have hdist_if : ∀ p q r : Fin 5,
      (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (lam ^ (wt5 p + wt5 q + wt5 r) • (η p * η q * η r)) +
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (dl * (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q)))
      else 0) =
      (if p < q ∧ q < r then
        lam ^ (6 - wt5 i) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) •
          (η p * η q * η r))
      else 0) +
      dl * (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q))
      else 0) := by
    intro p q r
    split_ifs
    · refine congrArg₂ (· + ·) ?_ (Algebra.mul_smul_comm _ _ _).symm
      rw [smul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, p, q, r] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have hi := wt5_le_two i
        have hexp : wt5 m + (wt5 p + wt5 q + wt5 r) = 6 - wt5 i := by omega
        calc
          (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A) * lam ^ (wt5 p + wt5 q + wt5 r)
            = (lam ^ wt5 m * lam ^ (wt5 p + wt5 q + wt5 r)) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by ring
          _ = lam ^ (6 - wt5 i) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by rw [← pow_add, hexp]
    · simp
  trans (∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5,
      ((if p < q ∧ q < r then
        lam ^ (6 - wt5 i) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) •
          (η p * η q * η r))
      else 0) +
      dl * (if p < q ∧ q < r then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, p, q, r] : A)) •
          (((wt5 p : A) * z p * lam ^ (wt5 p - 1 + wt5 q + wt5 r)) • (η q * η r) -
           ((wt5 q : A) * z q * lam ^ (wt5 p + (wt5 q - 1) + wt5 r)) • (η p * η r) +
           ((wt5 r : A) * z r * lam ^ (wt5 p + wt5 q + (wt5 r - 1))) • (η p * η q))
      else 0)))
  · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => hdist_if p q r
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hkill (fun a b => η a * η b) (fun a b => ιA_anticomm (ω b) (ω a)) (fun a => ιA_sq (ω a)),
    mul_zero, add_zero]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rfl
  · exact (smul_zero _).symm

/-- **(L1b) Scaling invariance of `ThetaForm`:** under `z'_s = λ^{w_s} z_s` and
`ω'_s = λ^{w_s} ω_s + (w_s z_s λ^{w_s - 1}) dλ`, `ThetaForm z' ω' i j = λ^{6 - w_i - w_j} • ThetaForm z ω i j`. -/
theorem ThetaForm_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (lam : A) (dlam : KaehlerDifferential K A) (i j : Fin 5) :
    ThetaForm (fun s => lam ^ wt5 s * z s)
      (fun s => lam ^ wt5 s • ω s + ((wt5 s : A) * z s * lam ^ (wt5 s - 1)) • dlam) i j =
    (lam ^ (6 - wt5 i - wt5 j)) • ThetaForm z ω i j := by
  apply Subtype.ext
  let η : Fin 5 → DeRhamAlg K A := fun s => ExteriorAlgebra.ι A (ω s)
  let dl : DeRhamAlg K A := ExteriorAlgebra.ι A dlam
  have hdl2 : dl * dl = 0 := ιA_sq dlam
  have hηdl : ∀ s : Fin 5, η s * dl = -(dl * η s) := fun s => ιA_anticomm (ω s) dlam
  have hprod2 : ∀ a b : Fin 5,
      ExteriorAlgebra.ι A (lam ^ wt5 a • ω a + ((wt5 a : A) * z a * lam ^ (wt5 a - 1)) • dlam) *
      ExteriorAlgebra.ι A (lam ^ wt5 b • ω b + ((wt5 b : A) * z b * lam ^ (wt5 b - 1)) • dlam) =
      (lam ^ (wt5 a + wt5 b)) • (η a * η b) +
      dl * (
        ((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
        ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a) := by
    intro a b
    simp only [map_add, map_smul, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_add, smul_smul]
    dsimp only [η, dl] at hdl2 hηdl ⊢
    rw [hdl2, hηdl a]
    simp only [smul_zero, add_zero, mul_sub, Algebra.mul_smul_comm, smul_neg]
    have hp1 : lam ^ wt5 b * lam ^ wt5 a = lam ^ (wt5 a + wt5 b) := by rw [pow_add]; ring
    have hp2 : ((wt5 b : A) * z b * lam ^ (wt5 b - 1)) * lam ^ wt5 a =
        (wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1)) := by rw [pow_add]; ring
    have hp3 : lam ^ wt5 b * ((wt5 a : A) * z a * lam ^ (wt5 a - 1)) =
        (wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b) := by rw [pow_add]; ring
    rw [hp1, hp2, hp3]
    abel
  -- `dl` part vanishes by `(m, t)` antisymmetry of `W m * W t * eps5 ![m, i, j, t, s]`:
  have hkill :
      (∑ a : Fin 5, ∑ b : Fin 5,
        if a < b then
          (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
            (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
             ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a)
        else 0) = 0 := by
    let W : Fin 5 → A := fun s => (wt5 s : A) * z s
    have hcoeff : ∀ a b : Fin 5,
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a) =
        lam ^ (5 - wt5 i - wt5 j) • ∑ m : Fin 5,
          ((W m * W a * (eps5 ![m, i, j, a, b] : A)) • η b -
           (W m * W b * (eps5 ![m, i, j, a, b] : A)) • η a) := by
      intro a b
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, j, a, b] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have ha := wt5_pos a; have hb := wt5_pos b; have hi := wt5_le_two i; have hj := wt5_le_two j
        have he1 : wt5 m + (wt5 a - 1 + wt5 b) = 5 - wt5 i - wt5 j := by omega
        have he2 : wt5 m + (wt5 a + (wt5 b - 1)) = 5 - wt5 i - wt5 j := by omega
        simp only [smul_sub, smul_smul, W]
        have h1 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A) *
            ((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) =
            lam ^ (5 - wt5 i - wt5 j) * ((wt5 m : A) * z m * ((wt5 a : A) * z a) * (eps5 ![m, i, j, a, b] : A)) := by
          rw [← he1, pow_add]; ring
        have h2 : (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A) *
            ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) =
            lam ^ (5 - wt5 i - wt5 j) * ((wt5 m : A) * z m * ((wt5 b : A) * z b) * (eps5 ![m, i, j, a, b] : A)) := by
          rw [← he2, pow_add]; ring
        rw [h1, h2]
    simp_rw [hcoeff]
    have hpull : ∀ f : Fin 5 → Fin 5 → DeRhamAlg K A,
        (∑ a, ∑ b, if a < b then lam ^ (5 - wt5 i - wt5 j) • f a b else 0) =
        lam ^ (5 - wt5 i - wt5 j) • (∑ a, ∑ b, if a < b then f a b else 0) := by
      intro f; simp only [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [hpull]
    suffices hcore :
        (∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          ∑ m : Fin 5, ((W m * W a * (eps5 ![m, i, j, a, b] : A)) • η b -
            (W m * W b * (eps5 ![m, i, j, a, b] : A)) • η a)
        else 0) = 0 by rw [hcore, smul_zero]
    have hreidx :
        (∑ a : Fin 5, ∑ b : Fin 5, if a < b then
          ∑ m : Fin 5, ((W m * W a * (eps5 ![m, i, j, a, b] : A)) • η b -
            (W m * W b * (eps5 ![m, i, j, a, b] : A)) • η a)
        else 0) =
        ∑ s : Fin 5, ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s := by
      symm
      have hsp : ∀ s t : Fin 5,
          (∑ m, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s) =
          (if t < s then ∑ m, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s else 0) +
          (if s < t then ∑ m, -(W m * W t * (eps5 ![m, i, j, s, t] : A)) • η s else 0) := by
        intro s t
        rcases lt_trichotomy t s with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · simp only [lt_irrefl, ↓reduceIte, add_zero]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [eps5_eq_zero_of_eq (a := 3) (b := 4) (by decide) rfl]; simp
        · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [eps5_swap_34 m i j s t, Int.cast_neg, mul_neg, neg_smul]
      have h1 : (∑ s : Fin 5, ∑ m : Fin 5, ∑ t : Fin 5, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s) =
          ∑ s : Fin 5, ∑ t : Fin 5, ∑ m : Fin 5, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [h1]
      trans (∑ s : Fin 5, ∑ t : Fin 5,
          ((if t < s then ∑ m, (W m * W t * (eps5 ![m, i, j, t, s] : A)) • η s else 0) +
           (if s < t then ∑ m, -(W m * W t * (eps5 ![m, i, j, s, t] : A)) • η s else 0)))
      · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => hsp s t
      simp_rw [Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [Finset.sum_comm]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · simp only [← Finset.sum_add_distrib, sub_eq_add_neg, neg_smul]
      · simp
    rw [hreidx]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp_rw [← Finset.sum_smul]
    suffices h0 : ∑ m : Fin 5, ∑ t : Fin 5, W m * W t * (eps5 ![m, i, j, t, s] : A) = 0 by
      rw [h0, zero_smul]
    have hsp : ∀ m t : Fin 5,
        W m * W t * (eps5 ![m, i, j, t, s] : A) =
        (if m < t then W m * W t * (eps5 ![m, i, j, t, s] : A) else 0) +
        (if t < m then -(W t * W m * (eps5 ![t, i, j, m, s] : A)) else 0) := by
      intro m t
      rcases lt_trichotomy m t with hlt | rfl | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · rw [eps5_eq_zero_of_eq (a := 0) (b := 3) (by decide) rfl]; simp
      · simp only [hgt, not_lt.mpr (le_of_lt hgt), ↓reduceIte, zero_add]
        rw [eps5_swap_03 t i j m s, Int.cast_neg]; ring
    trans (∑ m : Fin 5, ∑ t : Fin 5,
        ((if m < t then W m * W t * (eps5 ![m, i, j, t, s] : A) else 0) +
         (if t < m then -(W t * W m * (eps5 ![t, i, j, m, s] : A)) else 0)))
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ => hsp m t
    simp_rw [Finset.sum_add_distrib]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hneg_ite : ∀ (t m : Fin 5),
        (if t < m then -(W t * W m * (eps5 ![t, i, j, m, s] : A)) else 0) =
        -(if t < m then W t * W m * (eps5 ![t, i, j, m, s] : A) else 0) := by
      intro t m; split_ifs <;> simp
    simp_rw [hneg_ite, Finset.sum_neg_distrib]
    exact add_neg_cancel _
  rw [SetLike.val_smul, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp_rw [hprod2, smul_add]
  have hdist_if : ∀ a b : Fin 5,
      (if a < b then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (lam ^ (wt5 a + wt5 b) • (η a * η b)) +
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (dl * (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a))
      else 0) =
      (if a < b then
        lam ^ (6 - wt5 i - wt5 j) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b))
      else 0) +
      dl * (if a < b then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a)
      else 0) := by
    intro a b
    split_ifs
    · refine congrArg₂ (· + ·) ?_ (Algebra.mul_smul_comm _ _ _).symm
      rw [smul_smul, smul_smul, Finset.sum_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hne : eps5 ![m, i, j, a, b] = 0
      · simp [hne]
      · have hs := sum_wt5_of_eps5_ne_zero hne
        rw [Fin.sum_univ_five] at hs
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hs
        have hi := wt5_le_two i; have hj := wt5_le_two j
        have hexp : wt5 m + (wt5 a + wt5 b) = 6 - wt5 i - wt5 j := by omega
        calc
          (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A) * lam ^ (wt5 a + wt5 b)
            = (lam ^ wt5 m * lam ^ (wt5 a + wt5 b)) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by ring
          _ = lam ^ (6 - wt5 i - wt5 j) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by rw [← pow_add, hexp]
    · simp
  trans (∑ a : Fin 5, ∑ b : Fin 5,
      ((if a < b then
        lam ^ (6 - wt5 i - wt5 j) • ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) • (η a * η b))
      else 0) +
      dl * (if a < b then
        (∑ m : Fin 5, (wt5 m : A) * (lam ^ wt5 m * z m) * (eps5 ![m, i, j, a, b] : A)) •
          (((wt5 a : A) * z a * lam ^ (wt5 a - 1 + wt5 b)) • η b -
           ((wt5 b : A) * z b * lam ^ (wt5 a + (wt5 b - 1))) • η a)
      else 0)))
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hdist_if a b
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hkill, mul_zero, add_zero]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rfl
  · exact (smul_zero _).symm

/-- Diagonal rescaling of `PhiForm` (simultaneously proves `ω_T` and `σ_T` eigenvalues!). -/
theorem PhiForm_diag_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (c : Fin 5 → A) (i : Fin 5) :
    c i • PhiForm (fun s => c s * z s) (fun s => c s • ω s) i =
    (∏ s : Fin 5, c s) • PhiForm z ω i := by
  apply Subtype.ext
  rw [SetLike.val_smul, SetLike.val_smul, PhiForm, PhiForm, sumTriples_val, sumTriples_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hne : eps5 ![m, i, p, q, r] = 0
    · simp [hne]
    · have hp := prod_of_eps5_ne_zero hne c
      rw [Fin.prod_univ_five] at hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hp
      calc
        c i * ((wt5 m : A) * (c m * z m) * (eps5 ![m, i, p, q, r] : A) * (c r * (c q * c p)))
          = (c m * c i * c p * c q * c r) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by ring
        _ = (∏ s : Fin 5, c s) * ((wt5 m : A) * z m * (eps5 ![m, i, p, q, r] : A)) := by rw [hp]
  · simp

/-- Diagonal rescaling of `ThetaForm` (simultaneously proves `ω_T` and `σ_T` eigenvalues!). -/
theorem ThetaForm_diag_scale (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (c : Fin 5 → A) (i j : Fin 5) :
    (c i * c j) • ThetaForm (fun s => c s * z s) (fun s => c s • ω s) i j =
    (∏ s : Fin 5, c s) • ThetaForm z ω i j := by
  apply Subtype.ext
  rw [SetLike.val_smul, SetLike.val_smul, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · simp only [map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hne : eps5 ![m, i, j, a, b] = 0
    · simp [hne]
    · have hp := prod_of_eps5_ne_zero hne c
      rw [Fin.prod_univ_five] at hp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at hp
      calc
        c i * c j * ((wt5 m : A) * (c m * z m) * (eps5 ![m, i, j, a, b] : A) * (c b * c a))
          = (c m * c i * c j * c a * c b) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by ring
        _ = (∏ s : Fin 5, c s) * ((wt5 m : A) * z m * (eps5 ![m, i, j, a, b] : A)) := by rw [hp]
  · simp

end ExtFormsProof

private theorem ext5ScaleBundle_proof.{u, v} : Ext5ScaleBundle.{u, v} where
  eps5_plucker := @eps5_plucker.{v}
  eps5_plucker6 := @eps5_plucker6.{v}
  sum_wt5_of_eps5_ne_zero := @sum_wt5_of_eps5_ne_zero
  prod_of_eps5_ne_zero := @prod_of_eps5_ne_zero.{v}
  eps5_shift_2 := eps5_shift_2
  eps5_shift_3 := eps5_shift_3
  eps5_shift_4 := eps5_shift_4
  eps5_swap_01 := eps5_swap_01
  eps5_swap_12 := eps5_swap_12
  eps5_swap_23 := eps5_swap_23
  eps5_swap_34 := eps5_swap_34
  eps5_swap_02 := eps5_swap_02
  eps5_swap_03 := eps5_swap_03
  eps5_swap_04 := eps5_swap_04
  sumPairs_congr := @sumPairs_congr.{u, v}
  sumTriples_congr := @sumTriples_congr.{u, v}
  sumPairs_add := @sumPairs_add.{u, v}
  sumPairs_sub := @sumPairs_sub.{u, v}
  sumPairs_smul := @sumPairs_smul.{u, v}
  sumTriples_add := @sumTriples_add.{u, v}
  sumTriples_sub := @sumTriples_sub.{u, v}
  sumTriples_smul := @sumTriples_smul.{u, v}
  wedge1_mul_sumSingles := @wedge1_mul_sumSingles.{u, v}
  wedge1_mul_sumPairs := @wedge1_mul_sumPairs.{u, v}
  ThetaForm_self := @ThetaForm_self.{u, v}
  ThetaForm_anticomm := @ThetaForm_anticomm.{u, v}
  PhiForm_scale := @PhiForm_scale.{u, v}
  ThetaForm_scale := @ThetaForm_scale.{u, v}
  PhiForm_diag_scale := @PhiForm_diag_scale.{u, v}
  ThetaForm_diag_scale := @ThetaForm_diag_scale.{u, v}

end Ext5ScaleProof

end FptCechOmegaLift

universe u v

theorem solution : FptCechOmegaLift.Ext5ScaleBundle.{u, v} :=
  FptCechOmegaLift.ext5ScaleBundle_proof.{u, v}
