-- Prove2me | solution 1 for CatalyticLorenzRE.appC3_not_additive
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T04:42:54.030965+00:00
-- url     : https://prove2.me/submissions/c5f2b461-0992-41fd-89ae-f842f8b11668

import Mathlib
import Definitions.hex_2a.hex_0a.Def_CatalyticLorenzRE_Functionals
import Definitions.hex_0f.hex_c3.Def_CatalyticLorenzRE_Divergences
import Definitions.hex_d2.hex_be.Def_CatalyticLorenzRE_Pairs
import Definitions.hex_1b.hex_36.Def_CatalyticLorenzRE_Curves

set_option autoImplicit false
open MeasureTheory

namespace CatalyticLorenzRE
namespace E35

/-- f_{a,b}(γ) = γ^(α-2) ((1-aγ)₊ - (1-bγ)₊) -/
noncomputable def ff (α a b γ : ℝ) : ℝ := γ ^ (α - 2) * (max (1 - a * γ) 0 - max (1 - b * γ) 0)

lemma ff_piece1 (α a b γ : ℝ) (hα : α ≠ 1) (ha : 0 < a) (hab : a < b) (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / b) :
    ff α a b γ = (b - a) * γ ^ (α - 1) := by
  rcases h0.eq_or_lt with h | h
  · subst h
    have : (0:ℝ) ^ (α - 1) = 0 := Real.zero_rpow (sub_ne_zero.2 hα)
    simp [ff, this]
  · have hb : 0 < b := ha.trans hab
    have e1 : b * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 hb.le
      rwa [mul_one_div_cancel hb.ne'] at this
    have e2 : a * γ ≤ 1 := by nlinarith
    rw [ff, max_eq_left (by linarith), max_eq_left (by linarith)]
    have : γ ^ (α - 1) = γ ^ (α - 2) * γ := by
      rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add h, Real.rpow_one]
    rw [this]; ring

lemma ff_piece2 (α a b γ : ℝ) (ha : 0 < a) (hab : a < b) (h1 : 1 / b ≤ γ) (h2 : γ ≤ 1 / a) :
    ff α a b γ = γ ^ (α - 2) - a * γ ^ (α - 1) := by
  have hb : 0 < b := ha.trans hab
  have hγ : 0 < γ := lt_of_lt_of_le (by positivity) h1
  have e1 : 1 ≤ b * γ := by
    have := mul_le_mul_of_nonneg_left h1 hb.le
    rwa [mul_one_div_cancel hb.ne'] at this
  have e2 : a * γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 ha.le
    rwa [mul_one_div_cancel ha.ne'] at this
  rw [ff, max_eq_left (by linarith), max_eq_right (by linarith)]
  have : γ ^ (α - 1) = γ ^ (α - 2) * γ := by
    rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hγ, Real.rpow_one]
  rw [this]; ring

lemma ff_zero (α a b γ : ℝ) (ha : 0 < a) (hab : a < b) (h : 1 / a ≤ γ) : ff α a b γ = 0 := by
  have hb : 0 < b := ha.trans hab
  have e2 : 1 ≤ a * γ := by
    have := mul_le_mul_of_nonneg_left h ha.le
    rwa [mul_one_div_cancel ha.ne'] at this
  have e1 : 1 ≤ b * γ := by
    have : (1:ℝ) / a ≥ 0 := by positivity
    nlinarith
  rw [ff, max_eq_right (by linarith), max_eq_right (by linarith)]; simp

lemma intvl_ff (α a b : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (ha : 0 < a) (hab : a < b) :
    IntervalIntegrable (ff α a b) volume 0 (1 / b) ∧
    IntervalIntegrable (ff α a b) volume (1 / b) (1 / a) := by
  have hb : 0 < b := ha.trans hab
  have hba : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  constructor
  · have : IntervalIntegrable (fun γ : ℝ => (b - a) * γ ^ (α - 1)) volume 0 (1 / b) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
    refine this.congr ?_
    intro γ hγ
    rw [Set.uIoc_of_le (show (0:ℝ) ≤ 1 / b by positivity)] at hγ
    exact (ff_piece1 α a b γ hα ha hab hγ.1.le hγ.2).symm
  · have h1 : IntervalIntegrable (fun γ : ℝ => γ ^ (α - 2) - a * γ ^ (α - 1)) volume (1 / b) (1 / a) := by
      apply IntervalIntegrable.sub
      · apply intervalIntegral.intervalIntegrable_rpow
        right; rw [Set.uIcc_of_le hba.le]; intro h0; exact absurd h0.1 (not_le.2 (by positivity))
      · apply IntervalIntegrable.const_mul
        apply intervalIntegral.intervalIntegrable_rpow
        right; rw [Set.uIcc_of_le hba.le]; intro h0; exact absurd h0.1 (not_le.2 (by positivity))
    refine h1.congr ?_
    intro γ hγ
    rw [Set.uIoc_of_le hba.le] at hγ
    exact (ff_piece2 α a b γ ha hab hγ.1.le hγ.2).symm

lemma integrableOn_ff (α a b : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (ha : 0 < a) (hab : a < b) :
    IntegrableOn (ff α a b) (Set.Ioi 0) := by
  obtain ⟨i1, i2⟩ := intvl_ff α a b hα hα0 ha hab
  have hb : 0 < b := ha.trans hab
  have hba : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  have h12 : IntervalIntegrable (ff α a b) volume 0 (1 / a) := i1.trans i2
  have : IntegrableOn (ff α a b) (Set.Ioc 0 (1 / a)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at h12; exact h12
  have hz : IntegrableOn (ff α a b) (Set.Ioi (1 / a)) := by
    refine (integrable_zero ℝ ℝ (volume.restrict (Set.Ioi (1 / a)))).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
    exact (ff_zero α a b γ ha hab (le_of_lt hγ)).symm
  have hu := this.union hz
  rwa [Set.Ioc_union_Ioi_eq_Ioi (by positivity)] at hu


lemma int_ff (α a b : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (ha : 0 < a) (hab : a < b) :
    ∫ γ in Set.Ioi (0:ℝ), ff α a b γ = (a ^ (1 - α) - b ^ (1 - α)) / (α * (α - 1)) := by
  obtain ⟨i1, i2⟩ := intvl_ff α a b hα hα0 ha hab
  have hb : 0 < b := ha.trans hab
  have hba : 1 / b < 1 / a := one_div_lt_one_div_of_lt ha hab
  have h1 : ∫ γ in Set.Ioi (0:ℝ), ff α a b γ = ∫ γ in (0:ℝ)..(1 / a), ff α a b γ := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    exact ff_zero α a b x ha hab (le_of_lt (hx.2 hx.1))
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have p1 : ∫ γ in (0:ℝ)..(1 / b), ff α a b γ = (b - a) * ((1 / b) ^ α / α) := by
    rw [intervalIntegral.integral_congr (g := fun γ => (b - a) * γ ^ (α - 1))
      (fun γ hγ => by
        rw [Set.uIcc_of_le (by positivity)] at hγ
        exact ff_piece1 α a b γ hα ha hab hγ.1 hγ.2)]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    simp [show α - 1 + 1 = α by ring, Real.zero_rpow hα0.ne']
  have p2 : ∫ γ in (1 / b)..(1 / a), ff α a b γ =
      (((1 / a) ^ (α - 2 + 1) - (1 / b) ^ (α - 2 + 1)) / (α - 2 + 1)) -
        a * (((1 / a) ^ (α - 1 + 1) - (1 / b) ^ (α - 1 + 1)) / (α - 1 + 1)) := by
    have hne : ∀ r : ℝ, ∀ x ∈ Set.uIcc (1 / b) (1 / a), x ≠ 0 := by
      intro r x hx
      rw [Set.uIcc_of_le hba.le] at hx
      exact (lt_of_lt_of_le (by positivity) hx.1).ne'
    rw [intervalIntegral.integral_congr (g := fun γ => γ ^ (α - 2) - a * γ ^ (α - 1))
      (fun γ hγ => by
        rw [Set.uIcc_of_le hba.le] at hγ
        exact ff_piece2 α a b γ ha hab hγ.1 hγ.2)]
    have ir1 : IntervalIntegrable (fun γ : ℝ => γ ^ (α - 2)) volume (1 / b) (1 / a) := by
      apply intervalIntegral.intervalIntegrable_rpow
      right; rw [Set.uIcc_of_le hba.le]; intro h0; exact absurd h0.1 (not_le.2 (by positivity))
    have ir2 : IntervalIntegrable (fun γ : ℝ => γ ^ (α - 1)) volume (1 / b) (1 / a) := by
      apply intervalIntegral.intervalIntegrable_rpow
      right; rw [Set.uIcc_of_le hba.le]; intro h0; exact absurd h0.1 (not_le.2 (by positivity))
    rw [intervalIntegral.integral_sub ir1 (ir2.const_mul a), intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by intro h; apply hα; linarith, by
        rw [Set.uIcc_of_le hba.le]; intro h0; exact absurd h0.1 (not_le.2 (by positivity))⟩),
      integral_rpow (Or.inr ⟨by intro h; apply hα0.ne'; linarith, by
        rw [Set.uIcc_of_le hba.le]; intro h0; exact absurd h0.1 (not_le.2 (by positivity))⟩)]
  rw [p1, p2]
  have e1 : (1 / b) ^ α = b ^ (-α) := by rw [one_div, Real.inv_rpow hb.le, Real.rpow_neg hb.le]
  have e2 : (1 / a) ^ (α - 2 + 1) = a ^ (1 - α) := by
    rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]; congr 1; ring
  have e3 : (1 / b) ^ (α - 2 + 1) = b ^ (1 - α) := by
    rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]; congr 1; ring
  have e4 : (1 / a) ^ (α - 1 + 1) = a ^ (-α) := by
    rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]; congr 1; ring
  have e5 : (1 / b) ^ (α - 1 + 1) = b ^ (-α) := by
    rw [one_div, Real.inv_rpow hb.le, ← Real.rpow_neg hb.le]; congr 1; ring
  have f1 : a ^ (1 - α) = a * a ^ (-α) := by
    rw [show 1 - α = 1 + -α by ring, Real.rpow_add ha, Real.rpow_one]
  have f2 : b ^ (1 - α) = b * b ^ (-α) := by
    rw [show 1 - α = 1 + -α by ring, Real.rpow_add hb, Real.rpow_one]
  rw [e1, e2, e3, e4, e5, show α - 2 + 1 = α - 1 by ring, show α - 1 + 1 = α by ring]
  rw [f1, f2]
  have : α - 1 ≠ 0 := sub_ne_zero.2 hα
  field_simp
  ring

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma posPart_cfc' {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl

lemma diag_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (h : ∀ i, 0 ≤ d i) :
    (0 : Matrix ι ι ℂ) ≤ diagonal (fun i => (d i : ℂ)) := by
  have : (diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.nonneg_iff]; simp [h i]
  exact this.nonneg

lemma diag_posPart {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (diagonal (fun i => (d i : ℂ)))⁺ = diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)) := by
  have h1 := CFC.posPart_negPart_unique (a := diagonal (fun i => (d i : ℂ)))
    (b := diagonal (fun i => ((max (d i) 0 : ℝ) : ℂ)))
    (c := diagonal (fun i => ((max (-d i) 0 : ℝ) : ℂ))) ?_ ?_
    (diag_nonneg _ (fun i => le_max_right _ _)) (diag_nonneg _ (fun i => le_max_right _ _))
  · exact h1.1
  · ext i j
    simp only [Matrix.sub_apply, diagonal_apply]
    split_ifs with hij
    · rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; push_cast; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; push_cast; ring
    · simp
  · have : (fun i => ((max (d i) 0 : ℝ) : ℂ) * ((max (-d i) 0 : ℝ) : ℂ)) = fun _ => 0 := by
      funext i
      rcases le_total (d i) 0 with h | h
      · rw [max_eq_right h]; simp
      · rw [max_eq_right (by linarith : -d i ≤ 0)]; simp
    rw [diagonal_mul_diagonal, this]; exact diagonal_zero

lemma hockey_diag_gen (n : ℕ) (p q : Fin n → ℝ) (γ : ℝ) :
    (cfc (fun x : ℝ => max x 0)
      ((diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)))).trace.re = ∑ i, max (p i - γ * q i) 0 := by
  rw [posPart_cfc']
  have this : (diagonal (fun i => (p i : ℂ)) : Matrix (Fin n) (Fin n) ℂ) -
        (γ : ℂ) • diagonal (fun i => (q i : ℂ)) = diagonal (fun i => ((p i - γ * q i : ℝ) : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply]
    split_ifs with h
    · simp
    · simp
  rw [this, diag_posPart, trace_diagonal, Complex.re_sum]
  simp

lemma hockey_toPair (X : CPair) (γ : ℝ) : X.toPair.hockey γ = X.curve γ :=
  hockey_diag_gen X.n X.p X.q γ

lemma hockey_unit (γ : ℝ) : unitPair.hockey γ = trivCurve γ := by
  unfold unitPair
  rw [hockey_toPair]
  change ∑ _i : Fin 1, max ((1:ℝ) - γ * 1) 0 = trivCurve γ
  simp [trivCurve]

lemma Qalpha_triv (α : ℝ) : Qalpha α trivCurve = 1 := by
  simp [Qalpha]

lemma Jfun_triv : Jfun trivCurve = 0 := by
  simp [Jfun]

lemma htRenyi_unit (α : ℝ) : htRenyi α unitPair = 0 := by
  unfold htRenyi
  have : unitPair.hockey = trivCurve := funext hockey_unit
  rw [this]
  split_ifs
  · exact Jfun_triv
  · rw [Qalpha_triv]; simp

lemma renyiEntropy_append (α : ℝ) (hα : 0 < α) (d m : ℕ) (p : Fin d → ℝ) :
    renyiEntropy α (Fin.append p (fun _ : Fin m => (0 : ℝ))) = renyiEntropy α p := by
  unfold renyiEntropy
  have h1 : ∀ f : ℝ → ℝ, f 0 = 0 →
      ∑ x, f (Fin.append p (fun _ : Fin m => (0 : ℝ)) x) = ∑ x, f (p x) := by
    intro f hf
    rw [Fin.sum_univ_add]
    simp [hf]
  split_ifs
  · rw [← h1 (fun t => t * Real.logb 2 t) (by simp)]
  · rw [← h1 (fun t => t ^ α) (Real.zero_rpow hα.ne')]

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma Ic (α c : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (trivCurve (c * γ) - trivCurve γ)) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (trivCurve (c * γ) - trivCurve γ)
      = (c ^ (1 - α) - 1) / (α * (α - 1)) := by
  rcases lt_trichotomy c 1 with h | h | h
  · have e : ∀ γ : ℝ, γ ^ (α - 2) * (trivCurve (c * γ) - trivCurve γ) = ff α c 1 γ := by
      intro γ; simp [ff, trivCurve]
    simp only [e]
    exact ⟨integrableOn_ff α c 1 hα hα0 hc h, int_ff α c 1 hα hα0 hc h |>.trans (by simp)⟩
  · subst h; simp [trivCurve]
  · have e : ∀ γ : ℝ, γ ^ (α - 2) * (trivCurve (c * γ) - trivCurve γ) = -ff α 1 c γ := by
      intro γ; simp [ff, trivCurve]; ring
    simp only [e]
    refine ⟨(integrableOn_ff α 1 c hα hα0 one_pos h).neg, ?_⟩
    rw [integral_neg, int_ff α 1 c hα hα0 one_pos h]
    simp; ring

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

/-- termwise function for classical pair -/
noncomputable def tm (X : CPair) (x : Fin X.n) (γ : ℝ) : ℝ :=
  if 0 < X.p x then X.p x * (trivCurve (X.q x / X.p x * γ) - trivCurve γ) else 0

lemma curve_sub (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    X.curve γ - trivCurve γ = ∑ x, tm X x γ := by
  have h1 : trivCurve γ = ∑ x, X.p x * trivCurve γ := by
    rw [← Finset.sum_mul, hX.1.2, one_mul]
  have h2 : X.curve γ = ∑ x, (if 0 < X.p x then X.p x * trivCurve (X.q x / X.p x * γ) else 0) := by
    unfold CPair.curve
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hp
    · unfold trivCurve
      have : X.p x * max (1 - X.q x / X.p x * γ) 0 = max (X.p x - γ * X.q x) 0 := by
        rw [mul_max_of_nonneg _ _ hp.le]
        congr 1
        · field_simp
        · simp
      exact this.symm
    · have hp0 : X.p x = 0 := le_antisymm (not_lt.1 hp) (hX.1.1 x)
      rw [hp0]
      have := mul_nonneg hγ (hX.2.1.1 x)
      rw [max_eq_right (by linarith)]
  have h3 : ∑ x, X.p x * trivCurve γ = ∑ x, (if 0 < X.p x then X.p x * trivCurve γ else 0) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hp0 := hX.1.1 x
    split_ifs with hp
    · rfl
    · have : X.p x = 0 := le_antisymm (not_lt.1 hp) hp0
      simp [this]
  rw [h2, h1, h3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold tm
  split_ifs <;> simp [mul_sub]

lemma tm_int (α : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (X : CPair) (hX : X.IsFin) (x : Fin X.n) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * tm X x γ) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * tm X x γ =
      (if 0 < X.p x then X.p x * ((X.q x / X.p x) ^ (1 - α) - 1) / (α * (α - 1)) else 0) := by
  by_cases hp : 0 < X.p x
  · have hq : 0 < X.q x := by
      rcases (hX.2.1.1 x).eq_or_lt with h | h
      · exact absurd (hX.2.2 x h.symm) hp.ne'
      · exact h
    obtain ⟨i, v⟩ := Ic α (X.q x / X.p x) hα hα0 (div_pos hq hp)
    have e : ∀ γ : ℝ, γ ^ (α - 2) * tm X x γ =
        X.p x * (γ ^ (α - 2) * (trivCurve (X.q x / X.p x * γ) - trivCurve γ)) := by
      intro γ; simp only [tm, if_pos hp]; ring
    simp only [e, if_pos hp]
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, v]; ring
  · simp [tm, hp]

lemma Q_curve (α : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (X : CPair) (hX : X.IsFin) :
    Qalpha α X.curve = ∑ x, if 0 < X.q x then X.p x ^ α * X.q x ^ (1 - α) else 0 := by
  unfold Qalpha
  have hint : ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (X.curve γ - trivCurve γ) =
      ∫ γ in Set.Ioi (0:ℝ), ∑ x, γ ^ (α - 2) * tm X x γ := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun γ hγ => ?_)
    rw [curve_sub X hX γ (le_of_lt hγ), Finset.mul_sum]
  rw [hint, integral_finset_sum _ (fun x _ => (tm_int α hα hα0 X hX x).1)]
  rw [Finset.sum_congr rfl (fun x _ => (tm_int α hα hα0 X hX x).2)]
  have hα1 : α * (α - 1) ≠ 0 := mul_ne_zero hα0.ne' (sub_ne_zero.2 hα)
  have key : ∀ x : Fin X.n, α * (α - 1) *
      (if 0 < X.p x then X.p x * ((X.q x / X.p x) ^ (1 - α) - 1) / (α * (α - 1)) else 0) =
      (if 0 < X.q x then X.p x ^ α * X.q x ^ (1 - α) else 0) - X.p x := by
    intro x
    have hp0 := hX.1.1 x
    have hq0 := hX.2.1.1 x
    by_cases hp : 0 < X.p x
    · have hq : 0 < X.q x := by
        rcases hq0.eq_or_lt with h | h
        · exact absurd (hX.2.2 x h.symm) hp.ne'
        · exact h
      rw [if_pos hp, if_pos hq]
      rw [Real.div_rpow hq.le hp.le]
      have hpos : 0 < X.p x ^ (1 - α) := Real.rpow_pos_of_pos hp _
      have h5 : X.p x ^ (1 - α) * X.p x ^ α = X.p x := by
        rw [← Real.rpow_add hp, show 1 - α + α = 1 by ring, Real.rpow_one]
      have hpa : X.p x ^ α = X.p x / X.p x ^ (1 - α) := by
        field_simp; linarith [h5]
      rw [hpa]
      field_simp
    · have : X.p x = 0 := le_antisymm (not_lt.1 hp) hp0
      rw [if_neg hp]
      by_cases hq : 0 < X.q x
      · rw [if_pos hq, this, Real.zero_rpow hα0.ne']; simp
      · rw [if_neg hq]; simp [this]
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun x _ => key x), Finset.sum_sub_distrib, hX.1.2]
  ring

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma htRenyi_cl_ne (α : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (X : CPair) (hX : X.IsFin) :
    htRenyi α X.toPair = renyiCl α X := by
  unfold htRenyi renyiCl
  rw [if_neg hα, if_neg hα]
  have : X.toPair.hockey = X.curve := funext (hockey_toPair X)
  rw [this, Q_curve α hα hα0 X hX]
  ring

lemma unif_fin (d : ℕ) (p : Fin d → ℝ) (hp : IsProb p) : (⟨d, p, unif d⟩ : CPair).IsFin := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := hp.2; simp at this
    · exact h
  refine ⟨hp, ⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
  · unfold unif; positivity
  · unfold unif; simp; field_simp
  · exfalso; unfold unif at hi; simp at hi; exact absurd hi (by positivity)

lemma assoc_ne (α : ℝ) (hα : α ≠ 1) (hα0 : 0 < α) (d : ℕ) (p : Fin d → ℝ) (hp : IsProb p) :
    assocEntropy (restr (htRenyi α)) d p = renyiEntropy α p := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := hp.2; simp at this
    · exact h
  unfold assocEntropy restr
  rw [htRenyi_cl_ne α hα hα0 _ (unif_fin d p hp)]
  unfold renyiCl renyiEntropy
  rw [if_neg hα, if_neg hα]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hS : (∑ x, (if 0 < (unif d) x then p x ^ α * (unif d) x ^ (1 - α) else 0)) =
      (d : ℝ) ^ (α - 1) * ∑ x, p x ^ α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : 0 < unif d x := by unfold unif; positivity
    rw [if_pos this]
    unfold unif
    rw [one_div, Real.inv_rpow hdpos.le, ← Real.rpow_neg hdpos.le, show -(1 - α) = α - 1 by ring]
    ring
  -- positivity of sum
  have hpos : 0 < ∑ x, p x ^ α := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
      by_contra h
      push_neg at h
      have : ∑ x, p x ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
      linarith [hp.2]
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos hi α)
      (Finset.single_le_sum (f := fun x => p x ^ α) (fun j _ => Real.rpow_nonneg (hp.1 j) α)
        (Finset.mem_univ i))
  simp only [] at hS ⊢
  rw [hS, Real.logb_mul (Real.rpow_pos_of_pos hdpos _).ne' hpos.ne', Real.logb_rpow_eq_mul_logb_of_pos hdpos]
  have : α - 1 ≠ 0 := sub_ne_zero.2 hα
  field_simp
  ring

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma split_int (f f1 f2 : ℝ → ℝ) (m T : ℝ) (hm : 0 < m) (hmT : m ≤ T)
    (h1 : ∀ γ ∈ Set.Ioc 0 m, f γ = f1 γ) (h2 : ∀ γ ∈ Set.Ioc m T, f γ = f2 γ)
    (h3 : ∀ γ, T < γ → f γ = 0)
    (i1 : IntervalIntegrable f1 volume 0 m) (i2 : IntervalIntegrable f2 volume m T) :
    IntegrableOn f (Set.Ioi 0) ∧
      ∫ γ in Set.Ioi (0:ℝ), f γ = (∫ γ in (0:ℝ)..m, f1 γ) + ∫ γ in m..T, f2 γ := by
  have hT : 0 < T := lt_of_lt_of_le hm hmT
  have j1 : IntervalIntegrable f volume 0 m := i1.congr (by
    rw [Set.uIoc_of_le hm.le]; exact fun γ hγ => (h1 γ hγ).symm)
  have j2 : IntervalIntegrable f volume m T := i2.congr (by
    rw [Set.uIoc_of_le hmT]; exact fun γ hγ => (h2 γ hγ).symm)
  have j12 := j1.trans j2
  have : IntegrableOn f (Set.Ioc 0 T) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at j12; exact j12
  have hz : IntegrableOn f (Set.Ioi T) := by
    refine (integrable_zero ℝ ℝ (volume.restrict (Set.Ioi T))).congr ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
    exact (h3 γ hγ).symm
  have hu := this.union hz
  rw [Set.Ioc_union_Ioi_eq_Ioi hT.le] at hu
  refine ⟨hu, ?_⟩
  have e1 : ∫ γ in Set.Ioi (0:ℝ), f γ = ∫ γ in (0:ℝ)..T, f γ := by
    rw [intervalIntegral.integral_of_le hT.le]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    exact h3 x (hx.2 hx.1)
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals j1 j2]
  congr 1
  · exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun γ hγ => by
      rw [Set.uIoc_of_le hm.le] at hγ; exact h1 γ hγ))
  · exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun γ hγ => by
      rw [Set.uIoc_of_le hmT] at hγ; exact h2 γ hγ))

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma Ic1 (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun γ : ℝ => (trivCurve (c * γ) - trivCurve γ) / γ) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), (trivCurve (c * γ) - trivCurve γ) / γ = -Real.log c := by
  rcases lt_trichotomy c 1 with h | h | h
  · have hc1 : 1 < 1 / c := by rw [lt_div_iff₀ hc]; linarith
    have := split_int (fun γ : ℝ => (trivCurve (c * γ) - trivCurve γ) / γ)
      (fun _ => 1 - c) (fun γ => γ⁻¹ - c) 1 (1 / c) one_pos hc1.le
      (by
        intro γ hγ
        have h0 : 0 < γ := hγ.1
        have e1 : c * γ ≤ 1 := by nlinarith [hγ.2]
        simp only [trivCurve]
        rw [max_eq_left (by linarith), max_eq_left (by linarith [hγ.2])]
        field_simp; ring)
      (by
        intro γ hγ
        have h0 : 0 < γ := by linarith [hγ.1]
        have e1 : c * γ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hγ.2 hc.le
          rwa [mul_one_div_cancel hc.ne'] at this
        simp only [trivCurve]
        rw [max_eq_left (by linarith), max_eq_right (by linarith [hγ.1])]
        field_simp; ring)
      (by
        intro γ hγ
        have h0 : 0 < γ := by linarith
        have e1 : 1 ≤ c * γ := by
          have := mul_lt_mul_of_pos_left hγ hc
          rw [mul_one_div_cancel hc.ne'] at this; exact this.le
        simp only [trivCurve]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp)
      (by simp)
      (by
        apply IntervalIntegrable.sub
        · apply intervalIntegral.intervalIntegrable_inv
          · intro x hx; rw [Set.uIcc_of_le hc1.le] at hx; linarith [hx.1]
          · exact continuousOn_id
        · simp)
    refine ⟨this.1, this.2.trans ?_⟩
    have ii : IntervalIntegrable (fun γ : ℝ => γ⁻¹) volume 1 (1 / c) := by
      apply intervalIntegral.intervalIntegrable_inv
      · intro x hx; rw [Set.uIcc_of_le hc1.le] at hx; linarith [hx.1]
      · exact continuousOn_id
    have e2 : ∫ γ in (1:ℝ)..(1 / c), (γ⁻¹ - c) = Real.log (1 / c) - c * (1 / c - 1) := by
      rw [intervalIntegral.integral_sub ii (by simp), integral_inv_of_pos one_pos (by linarith)]
      simp; ring
    rw [e2]
    simp
    rw [mul_sub, mul_inv_cancel₀ hc.ne']; ring
  · subst h; simp [trivCurve]
  · have hc1 : 1 / c < 1 := by rw [div_lt_iff₀ hc]; linarith
    have hc0 : 0 < 1 / c := by positivity
    have := split_int (fun γ : ℝ => (trivCurve (c * γ) - trivCurve γ) / γ)
      (fun _ => 1 - c) (fun γ => 1 - γ⁻¹) (1 / c) 1 hc0 hc1.le
      (by
        intro γ hγ
        have h0 : 0 < γ := hγ.1
        have e1 : c * γ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hγ.2 hc.le
          rwa [mul_one_div_cancel hc.ne'] at this
        have e2 : γ ≤ 1 := hγ.2.trans hc1.le
        simp only [trivCurve]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        field_simp; ring)
      (by
        intro γ hγ
        have h0 : 0 < γ := by linarith [hγ.1]
        have e1 : 1 ≤ c * γ := by
          have := mul_lt_mul_of_pos_left hγ.1 hc
          rw [mul_one_div_cancel hc.ne'] at this; exact this.le
        simp only [trivCurve]
        rw [max_eq_right (by linarith), max_eq_left (by linarith [hγ.2])]
        field_simp; ring)
      (by
        intro γ hγ
        have h0 : 0 < γ := by linarith
        simp only [trivCurve]
        rw [max_eq_right (by nlinarith), max_eq_right (by linarith)]; simp)
      (by simp)
      (by
        apply IntervalIntegrable.sub
        · simp
        · apply intervalIntegral.intervalIntegrable_inv
          · intro x hx; rw [Set.uIcc_of_le hc1.le] at hx; linarith [hx.1]
          · exact continuousOn_id)
    refine ⟨this.1, this.2.trans ?_⟩
    have ii : IntervalIntegrable (fun γ : ℝ => γ⁻¹) volume (1 / c) 1 := by
      apply intervalIntegral.intervalIntegrable_inv
      · intro x hx; rw [Set.uIcc_of_le hc1.le] at hx; linarith [hx.1]
      · exact continuousOn_id
    have e2 : ∫ γ in (1 / c)..(1:ℝ), (1 - γ⁻¹) = (1 - 1 / c) - (Real.log 1 - Real.log (1 / c)) := by
      rw [intervalIntegral.integral_sub (by simp) ii, integral_inv_of_pos hc0 one_pos]
      simp
    rw [e2]
    simp
    rw [inv_mul_cancel₀ hc.ne']; ring

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma J_curve (X : CPair) (hX : X.IsFin) : Jfun X.curve = klCl X := by
  have key : ∀ x : Fin X.n, IntegrableOn (fun γ : ℝ => tm X x γ / γ) (Set.Ioi 0) ∧
      ∫ γ in Set.Ioi (0:ℝ), tm X x γ / γ = X.p x * Real.log (X.p x / X.q x) := by
    intro x
    by_cases hp : 0 < X.p x
    · have hq : 0 < X.q x := by
        rcases (hX.2.1.1 x).eq_or_lt with h | h
        · exact absurd (hX.2.2 x h.symm) hp.ne'
        · exact h
      obtain ⟨i, v⟩ := Ic1 (X.q x / X.p x) (div_pos hq hp)
      have e : ∀ γ : ℝ, tm X x γ / γ =
          X.p x * ((trivCurve (X.q x / X.p x * γ) - trivCurve γ) / γ) := by
        intro γ; simp only [tm, if_pos hp]; ring
      simp only [e]
      refine ⟨i.const_mul _, ?_⟩
      rw [integral_const_mul, v, ← Real.log_inv, inv_div]
    · have : X.p x = 0 := le_antisymm (not_lt.1 hp) (hX.1.1 x)
      simp [tm, hp, this]
  unfold Jfun klCl
  have hint : ∫ γ in Set.Ioi (0:ℝ), (X.curve γ - trivCurve γ) / γ =
      ∫ γ in Set.Ioi (0:ℝ), ∑ x, tm X x γ / γ := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun γ hγ => ?_)
    rw [curve_sub X hX γ (le_of_lt hγ), Finset.sum_div]
  rw [hint, integral_finset_sum _ (fun x _ => (key x).1),
    Finset.sum_congr rfl (fun x _ => (key x).2), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hp : 0 < X.p x
  · rw [Real.logb]; field_simp
  · have : X.p x = 0 := le_antisymm (not_lt.1 hp) (hX.1.1 x)
    simp [this]

lemma htRenyi_cl (α : ℝ) (hα0 : 0 < α) (X : CPair) (hX : X.IsFin) :
    htRenyi α X.toPair = renyiCl α X := by
  by_cases hα : α = 1
  · subst hα
    unfold htRenyi renyiCl
    rw [if_pos rfl, if_pos rfl]
    have : X.toPair.hockey = X.curve := funext (hockey_toPair X)
    rw [this]; exact J_curve X hX
  · exact htRenyi_cl_ne α hα hα0 X hX

lemma assoc_eq (α : ℝ) (hα0 : 0 < α) (d : ℕ) (p : Fin d → ℝ) (hp : IsProb p) :
    assocEntropy (restr (htRenyi α)) d p = renyiEntropy α p := by
  by_cases hα : α = 1
  · subst hα
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; have := hp.2; simp at this
      · exact h
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    unfold assocEntropy restr
    rw [htRenyi_cl 1 hα0 _ (unif_fin d p hp)]
    unfold renyiCl renyiEntropy klCl
    rw [if_pos rfl, if_pos rfl]
    have : ∀ x, p x * Real.logb 2 (p x / unif d x) = p x * Real.logb 2 (p x) + p x * Real.logb 2 d := by
      intro x
      unfold unif
      by_cases h0 : p x = 0
      · simp [h0]
      · have hpp : 0 < p x := lt_of_le_of_ne (hp.1 x) (Ne.symm h0)
        rw [show p x / (1 / (d : ℝ)) = p x * d by field_simp,
          Real.logb_mul hpp.ne' hdpos.ne']
        ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2]
    ring
  · exact assoc_ne α hα hα0 d p hp

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma isProb_append (d m : ℕ) (p : Fin d → ℝ) (hp : IsProb p) :
    IsProb (Fin.append p (fun _ : Fin m => (0 : ℝ))) := by
  refine ⟨fun i => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hp.1 j
    · simp
  · rw [Fin.sum_univ_add]; simpa using hp.2

lemma expansible_ht (α : ℝ) (hα : 0 < α) : Expansible (restr (htRenyi α)) := by
  intro d m p hp
  rw [assoc_eq α hα _ _ (isProb_append d m p hp), assoc_eq α hα d p hp,
    renyiEntropy_append α hα]

/-- The conjuncts of eq_35 (first block) that do not involve quantum pairs, Lorenz continuity,
or mixtures. -/
theorem classical_part (α : ℝ) (hα : 0 < α) :
    htRenyi α unitPair = 0 ∧
    (∀ (d : ℕ) (p : Fin d → ℝ), IsProb p →
        assocEntropy (restr (htRenyi α)) d p = renyiEntropy α p) ∧
    (∀ (d m : ℕ) (p : Fin d → ℝ), IsProb p →
        renyiEntropy α (Fin.append p (fun _ : Fin m => (0 : ℝ))) = renyiEntropy α p) ∧
    Expansible (restr (htRenyi α)) :=
  ⟨htRenyi_unit α, fun d p hp => assoc_eq α hα d p hp,
    fun d m p _ => renyiEntropy_append α hα d m p, expansible_ht α hα⟩

end E35
end CatalyticLorenzRE
section E32file
set_option linter.unusedSectionVars false
open Matrix
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E32
section S1


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def blk (F : Fin n → Matrix ι ι ℂ) : Matrix (ι × Fin n) (ι × Fin n) ℂ :=
  Matrix.of fun a b => if a.2 = b.2 then F a.2 a.1 b.1 else 0

lemma blk_mul (F G : Fin n → Matrix ι ι ℂ) : blk F * blk G = blk (fun x => F x * G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, mul_apply, of_apply, Fintype.sum_prod_type]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

lemma blk_sub (F G : Fin n → Matrix ι ι ℂ) : blk F - blk G = blk (fun x => F x - G x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.sub_apply, of_apply]
  split_ifs <;> simp

lemma blk_star (F : Fin n → Matrix ι ι ℂ) : (blk F)ᴴ = blk (fun x => (F x)ᴴ) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, conjTranspose_apply, of_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

lemma blk_zero : blk (fun _ : Fin n => (0 : Matrix ι ι ℂ)) = 0 := by
  ext ⟨i, x⟩ ⟨j, y⟩; simp [blk]

lemma blk_trace (F : Fin n → Matrix ι ι ℂ) : (blk F).trace = ∑ x, (F x).trace := by
  simp only [trace, diag, blk, of_apply, Fintype.sum_prod_type]
  simp
  exact Finset.sum_comm

lemma blk_nonneg (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, 0 ≤ F x) : 0 ≤ blk F := by
  have : ∀ x, ∃ B : Matrix ι ι ℂ, F x = star B * B := fun x =>
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h x)
  choose B hB using this
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  refine ⟨blk B, ?_⟩
  rw [star_eq_conjTranspose, blk_star, blk_mul]
  congr 1
  funext x
  rw [hB x]; rfl

lemma blk_smul (c : ℂ) (F : Fin n → Matrix ι ι ℂ) : c • blk F = blk (fun x => c • F x) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [blk, Matrix.smul_apply, of_apply]
  split_ifs <;> simp

lemma blk_posPart (F : Fin n → Matrix ι ι ℂ) (h : ∀ x, IsSelfAdjoint (F x)) :
    (blk F)⁺ = blk (fun x => (F x)⁺) := by
  have h1 := CFC.posPart_negPart_unique (a := blk F) (b := blk (fun x => (F x)⁺))
    (c := blk (fun x => (F x)⁻)) ?_ ?_ (blk_nonneg _ (fun x => CFC.posPart_nonneg _))
    (blk_nonneg _ (fun x => CFC.negPart_nonneg _))
  · exact h1.1
  · rw [blk_sub]
    congr 1
    funext x
    exact (CFC.posPart_sub_negPart (F x) (h x)).symm
  · rw [blk_mul]
    simp only [CFC.posPart_mul_negPart]
    exact blk_zero

lemma posPart_cfc (M : Matrix ι ι ℂ) : cfc (fun x : ℝ => max x 0) M = M⁺ := by
  rw [CFC.posPart_def, cfcₙ_eq_cfc]
  rfl


lemma sa_of (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (a b : ℝ) :
    IsSelfAdjoint (a • ρ - b • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact (IsSelfAdjoint.smul (star_trivial a) h1).sub (IsSelfAdjoint.smul (star_trivial b) h2)

lemma hockey_eq (A : Pair) (γ : ℝ) :
    A.hockey γ = ((A.ρ - (γ : ℂ) • A.σ)⁺).trace.re := by
  unfold Pair.hockey
  rw [posPart_cfc]

lemma trace_re_smul (r : ℝ) (N : Matrix ι ι ℂ) : (r • N).trace.re = r * N.trace.re := by
  rw [trace_smul]; simp

lemma tensor_hockey (A : Pair) (hA : A.IsState) (X : CPair) (hp : ∀ i, 0 ≤ X.p i)
    (hq : ∀ i, 0 ≤ X.q i) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ =
      ∑ x, if 0 < X.p x then X.p x * A.hockey (γ * X.q x / X.p x) else 0 := by
  have hρ : A.ρ.PosSemidef := hA.1.1
  have hσ : A.σ.PosSemidef := hA.2.1
  set F : Fin X.n → Matrix A.ι A.ι ℂ := fun x => X.p x • A.ρ - (γ * X.q x) • A.σ with hF
  have hM : kroneckerMap (· * ·) A.ρ (diagonal fun i => (X.p i : ℂ)) -
      (γ : ℂ) • kroneckerMap (· * ·) A.σ (diagonal fun i => (X.q i : ℂ)) = blk F := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [blk, hF, Matrix.sub_apply, Matrix.smul_apply,
      kroneckerMap_apply, of_apply, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy; simp [Complex.real_smul]; ring
    · simp [hxy]
  have h0 : (A.tensor X.toPair).hockey γ = ((blk F)⁺).trace.re := by
    rw [hockey_eq]
    exact congrArg (fun M => (M⁺).trace.re) hM
  rw [h0, blk_posPart F (fun x => sa_of _ _ hρ hσ _ _), blk_trace, Complex.re_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with hpx
  · have : F x = X.p x • (A.ρ - ((γ * X.q x / X.p x : ℝ) : ℂ) • A.σ) := by
      simp only [hF]
      rw [smul_sub, Complex.coe_smul, smul_smul]
      congr 2
      field_simp
    rw [this, CFC.posPart_smul_of_nonneg (hp x), trace_re_smul, hockey_eq]
  · have hp0 : X.p x = 0 := le_antisymm (not_lt.1 hpx) (hp x)
    have hle : F x ≤ 0 := by
      simp only [hF, hp0, zero_smul, zero_sub, neg_nonpos]
      exact smul_nonneg (mul_nonneg hγ (hq x)) hσ.nonneg
    have := (CFC.posPart_eq_zero_iff (F x) (sa_of _ _ hρ hσ _ _)).2 hle
    rw [this]; simp


end S1


structure Adm (h : ℝ → ℝ) (R : ℝ) : Prop where
  hR : 0 < R
  h0 : h 0 = 1
  anti : AntitoneOn h (Set.Ici 0)
  conv : ConvexOn ℝ (Set.Ici 0) h
  lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → h a - h b ≤ b - a
  van : ∀ s : ℝ, R ≤ s → h s = 0

section approx
variable {h : ℝ → ℝ} {R : ℝ} (hA : Adm h R) (n : ℕ)

noncomputable def Dl (R : ℝ) (n : ℕ) : ℝ := R / ((n : ℝ) + 1)
noncomputable def sk (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := (k : ℝ) * Dl R n
noncomputable def Hk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := h (sk R n k)
noncomputable def Bk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else (Hk h R n (k - 1) - Hk h R n k) / Dl R n
noncomputable def mk (h : ℝ → ℝ) (R : ℝ) (n : ℕ) (k : ℕ) : ℝ := Bk h R n k - Bk h R n (k + 1)

include hA

lemma Dl_pos : 0 < Dl R n := div_pos hA.hR (by positivity)

lemma sk_nonneg (k : ℕ) : 0 ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk; positivity

lemma sk_succ (k : ℕ) : sk R n (k + 1) = sk R n k + Dl R n := by
  unfold sk; push_cast; ring

lemma sk_top : sk R n (n + 1) = R := by
  unfold sk Dl
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma sk_mono {j k : ℕ} (hjk : j ≤ k) : sk R n j ≤ sk R n k := by
  have := Dl_pos hA n
  unfold sk
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith

lemma Hk_zero_of {k : ℕ} (hk : n + 1 ≤ k) : Hk h R n k = 0 := by
  apply hA.van
  have := sk_mono hA n hk
  have t := sk_top hA n
  linarith

lemma Hk_anti {j k : ℕ} (hjk : j ≤ k) : Hk h R n k ≤ Hk h R n j :=
  hA.anti (Set.mem_Ici.2 (sk_nonneg hA n j)) (Set.mem_Ici.2 (sk_nonneg hA n k)) (sk_mono hA n hjk)

lemma Hk_nonneg (k : ℕ) : 0 ≤ Hk h R n k := by
  have := Hk_anti hA n (le_max_left k (n + 1))
  have h2 := Hk_zero_of hA n (le_max_right k (n + 1))
  linarith

lemma Bk_succ (k : ℕ) : Bk h R n (k + 1) * Dl R n = Hk h R n k - Hk h R n (k + 1) := by
  have := Dl_pos hA n
  unfold Bk
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
  field_simp

lemma Bk_nonneg (k : ℕ) : 0 ≤ Bk h R n k := by
  have := Dl_pos hA n
  cases k with
  | zero => simp [Bk]
  | succ k =>
    have h1 := Bk_succ hA n k
    have h2 := Hk_anti hA n (Nat.le_succ k)
    by_contra hneg
    push Not at hneg
    nlinarith

lemma Bk_zero_top : Bk h R n (n + 2) = 0 := by
  have h1 := Bk_succ hA n (n + 1)
  rw [Hk_zero_of hA n (le_refl _), Hk_zero_of hA n (Nat.le_succ _)] at h1
  have := Dl_pos hA n
  have : Bk h R n (n + 1 + 1) * Dl R n = 0 := by simpa using h1
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · linarith

lemma Bk_top : Bk h R n (n + 1) = (Hk h R n n - 0) / Dl R n := by
  unfold Bk
  simp [Hk_zero_of hA n (le_refl (n + 1))]

lemma Bk_one_le : Bk h R n 1 ≤ 1 := by
  have := Dl_pos hA n
  have h1 := Bk_succ hA n 0
  have h2 := hA.lip (sk R n 0) (sk R n 1) (sk_nonneg hA n 0) (sk_mono hA n (Nat.zero_le 1))
  have h3 : sk R n 1 - sk R n 0 = Dl R n := by rw [sk_succ hA n 0]; ring
  unfold Hk at h1
  by_contra hneg
  push Not at hneg
  nlinarith

lemma Bk_anti (k : ℕ) : Bk h R n (k + 1) ≤ Bk h R n k := by
  have hD := Dl_pos hA n
  cases k with
  | zero => simpa [Bk] using Bk_one_le hA n
  | succ k =>
    have e1 := Bk_succ hA n k
    have e2 := Bk_succ hA n (k + 1)
    -- convexity at s_k, s_{k+1}, s_{k+2}
    have hc := hA.conv.2 (Set.mem_Ici.2 (sk_nonneg hA n k)) (Set.mem_Ici.2 (sk_nonneg hA n (k + 2)))
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hs : (1/2 : ℝ) • sk R n k + (1/2 : ℝ) • sk R n (k + 2) = sk R n (k + 1) := by
      rw [sk_succ hA n (k + 1), sk_succ hA n k]; simp only [smul_eq_mul]; ring
    rw [hs] at hc
    simp only [smul_eq_mul] at hc
    unfold Hk at e1 e2
    by_contra hneg
    push Not at hneg
    have : (Bk h R n (k + 1 + 1) - Bk h R n (k + 1)) * Dl R n > 0 := by nlinarith
    nlinarith

lemma mk_nonneg (k : ℕ) : 0 ≤ mk h R n k := by
  unfold mk; linarith [Bk_anti hA n k]

-- the key telescoping identity
lemma T_identity (γ : ℝ) : ∀ d i : ℕ, i + d = n + 2 → 1 ≤ i →
    ∑ j ∈ Finset.Ico i (n + 2), mk h R n j * (sk R n j - γ) =
      Hk h R n i + Bk h R n i * (sk R n i - γ) := by
  intro d
  induction d with
  | zero =>
    intro i hi hi1
    have : i = n + 2 := by omega
    subst this
    simp [Hk_zero_of hA n (by omega : n + 1 ≤ n + 2), Bk_zero_top hA n]
  | succ d ih =>
    intro i hi hi1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : i < n + 2)]
    rw [ih (i + 1) (by omega) (by omega)]
    have e := Bk_succ hA n i
    have hs := sk_succ hA n i
    unfold mk
    rw [hs]
    linear_combination e

noncomputable def Xn (h : ℝ → ℝ) (R : ℝ) (n : ℕ) : CPair :=
  ⟨n + 2, fun j => mk h R n j * sk R n j, fun j => mk h R n j⟩

lemma sum_q : ∑ j : Fin (n + 2), mk h R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j) (n + 2)]
  unfold mk
  rw [Finset.sum_range_sub' (fun k => Bk h R n k)]
  rw [Bk_zero_top hA n]
  simp [Bk]

lemma sum_p : ∑ j : Fin (n + 2), mk h R n j * sk R n j = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => mk h R n j * sk R n j) (n + 2)]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 2)]
  have h1 := T_identity hA n 0 (n + 1) 1 (by omega) le_rfl
  have e := Bk_succ hA n 0
  have hs1 : sk R n 1 = Dl R n := by rw [sk_succ hA n 0]; simp [sk]
  have hs0 : sk R n 0 = 0 := by simp [sk]
  simp only [sub_zero] at h1
  have hH0 : Hk h R n 0 = 1 := by simp only [Hk, hs0]; exact hA.h0
  have e' : Bk h R n 1 * Dl R n = Hk h R n 0 - Hk h R n 1 := e
  rw [hs0, mul_zero, zero_add, h1, hs1]
  linarith

lemma curve_eq (γ : ℝ) : (Xn h R n).curve γ = ∑ j ∈ Finset.range (n + 2),
    mk h R n j * max (sk R n j - γ) 0 := by
  unfold CPair.curve Xn
  simp only
  rw [Fin.sum_univ_eq_sum_range (fun j => max (mk h R n j * sk R n j - γ * mk h R n j) 0) (n + 2)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := mk_nonneg hA n j
  rw [show mk h R n j * sk R n j - γ * mk h R n j = mk h R n j * (sk R n j - γ) by ring]
  rcases le_total (sk R n j - γ) 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by nlinarith)]; ring
  · rw [max_eq_left h1, max_eq_left (by positivity)]

lemma curve_close (γ : ℝ) (hγ : 0 ≤ γ) : |(Xn h R n).curve γ - h γ| ≤ Dl R n := by
  have hD := Dl_pos hA n
  rw [curve_eq hA]
  by_cases hR : R ≤ γ
  · rw [hA.van γ hR]
    have : ∑ j ∈ Finset.range (n + 2), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      have t := sk_top hA n
      rw [max_eq_right (by linarith)]; ring
    rw [this]; simpa using hD.le
  · push Not at hR
    set i := ⌊γ / Dl R n⌋₊ with hi
    have hq : 0 ≤ γ / Dl R n := div_nonneg hγ hD.le
    have hi1 : (i : ℝ) ≤ γ / Dl R n := Nat.floor_le hq
    have hi2 : γ / Dl R n < i + 1 := Nat.lt_floor_add_one _
    have hsi : sk R n i ≤ γ := by
      unfold sk; rwa [le_div_iff₀ hD] at hi1
    have hsi1 : γ < sk R n (i + 1) := by
      rw [sk_succ hA n i]; unfold sk; rw [div_lt_iff₀ hD] at hi2; linarith
    have hin : i ≤ n := by
      have : γ / Dl R n < (n : ℝ) + 1 := by
        rw [div_lt_iff₀ hD]; unfold Dl
        have : ((n:ℝ)+1) * (R/((n:ℝ)+1)) = R := by field_simp
        rw [this]; exact hR
      have : (i : ℝ) < n + 1 := lt_of_le_of_lt hi1 this
      have : i < n + 1 := by exact_mod_cast this
      omega
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j => mk h R n j * max (sk R n j - γ) 0) (by omega : i + 1 ≤ n + 2)
    have hz : ∑ j ∈ Finset.range (i + 1), mk h R n j * max (sk R n j - γ) 0 = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hj' : j ≤ i := by have := Finset.mem_range.1 hj; omega
      have := sk_mono hA n hj'
      rw [max_eq_right (by linarith)]; ring
    have hT : ∑ j ∈ Finset.Ico (i + 1) (n + 2), mk h R n j * max (sk R n j - γ) 0 =
        Hk h R n (i + 1) + Bk h R n (i + 1) * (sk R n (i + 1) - γ) := by
      rw [← T_identity hA n γ (n + 2 - (i + 1)) (i + 1) (by omega) (by omega)]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj' : i + 1 ≤ j := (Finset.mem_Ico.1 hj).1
      have := sk_mono hA n hj'
      rw [max_eq_left (by linarith)]
    rw [hz, zero_add] at hsplit
    rw [← hsplit, hT]
    have e := Bk_succ hA n i
    have hl := hA.lip (sk R n i) (sk R n (i + 1)) (sk_nonneg hA n i) (sk_mono hA n (Nat.le_succ i))
    have hss := sk_succ hA n i
    have hb := Bk_nonneg hA n (i + 1)
    have h1 : h γ ≤ Hk h R n i := hA.anti (Set.mem_Ici.2 (sk_nonneg hA n i)) (Set.mem_Ici.2 hγ) hsi
    have h2 : Hk h R n (i + 1) ≤ h γ :=
      hA.anti (Set.mem_Ici.2 hγ) (Set.mem_Ici.2 (sk_nonneg hA n (i + 1))) hsi1.le
    have hp1 : 0 ≤ sk R n (i + 1) - γ := by linarith
    have hp2 : sk R n (i + 1) - γ ≤ Dl R n := by linarith
    have hp3 : Bk h R n (i + 1) * (sk R n (i + 1) - γ) ≤ Bk h R n (i + 1) * Dl R n :=
      mul_le_mul_of_nonneg_left hp2 hb
    have hp4 : 0 ≤ Bk h R n (i + 1) * (sk R n (i + 1) - γ) := mul_nonneg hb hp1
    unfold Hk at *
    rw [abs_le]; constructor <;> linarith

lemma exists_seq : ∃ Xs : ℕ → CPair, ApproxSeq h R Xs := by
  refine ⟨fun n => Xn h R n, fun n => ?_, ?_⟩
  · refine ⟨⟨fun j => mul_nonneg (mk_nonneg hA n j) (sk_nonneg hA n j), sum_p hA n⟩,
      ⟨fun j => mk_nonneg hA n j, sum_q hA n⟩, fun j => ?_⟩
    show mk h R n j * sk R n j ≤ R * mk h R n j
    have h1 := mk_nonneg hA n j
    have h2 : sk R n j ≤ R := by
      have := sk_mono hA n (by have hj : (j : ℕ) < n + 2 := j.2; omega : (j : ℕ) ≤ n + 1)
      have t := sk_top hA n
      linarith [this]
    nlinarith
  · intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (R / ε)
    refine ⟨N, fun n hn γ hγ => ?_⟩
    refine (curve_close hA n γ hγ).trans ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : R / ε < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hε] at h1
    unfold Dl
    rw [div_le_iff₀ (by positivity)]
    linarith

end approx

lemma cp_eq (X Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (hXq : ∀ x, 0 ≤ X.q x)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = ∑ y, ∑ x, max (X.p x * Y.p y - γ * (X.q x * Y.q y)) 0 := by
  unfold cprodCl
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs with hy
  · unfold CPair.curve
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_max_of_nonneg _ _ hy.le, mul_zero]
    congr 1
    field_simp
  · have : Y.p y = 0 := le_antisymm (not_lt.1 hy) (hYp y)
    refine (Finset.sum_eq_zero (fun x _ => ?_)).symm
    rw [this]
    exact max_eq_right (by nlinarith [mul_nonneg hγ (mul_nonneg (hXq x) (hYq y))])

lemma cp_symm (X Y : CPair) (hXp : ∀ y, 0 ≤ X.p y) (hXq : ∀ y, 0 ≤ X.q y)
    (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y) (γ : ℝ) (hγ : 0 ≤ γ) :
    cprodCl X.curve Y γ = cprodCl Y.curve X γ := by
  rw [cp_eq X Y hYp hYq hXq γ hγ, cp_eq Y X hXp hXq hYq γ hγ, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [mul_comm (X.p x), mul_comm (X.q x)]

lemma cp_bound (f g : ℝ → ℝ) (Y : CPair) (hYp : ∀ y, 0 ≤ Y.p y) (hYq : ∀ y, 0 ≤ Y.q y)
    (hs : ∑ y, Y.p y = 1) (γ : ℝ) (hγ : 0 ≤ γ) (δ : ℝ) (hfg : UnifClose f g δ) :
    |cprodCl f Y γ - cprodCl g Y γ| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hfg 0 le_rfl)
  unfold cprodCl
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x, |(if 0 < Y.p x then Y.p x * f (γ * Y.q x / Y.p x) else 0) -
        (if 0 < Y.p x then Y.p x * g (γ * Y.q x / Y.p x) else 0)|
      ≤ ∑ x, Y.p x * δ := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        split_ifs with hx
        · rw [← mul_sub, abs_mul, abs_of_nonneg hx.le]
          exact mul_le_mul_of_nonneg_left
            (hfg _ (div_nonneg (mul_nonneg hγ (hYq x)) hx.le)) hx.le
        · simpa using mul_nonneg (hYp x) hδ
    _ = δ := by rw [← Finset.sum_mul, hs, one_mul]

lemma prodLimit (h : ℝ → ℝ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    ProdLimit h X.curve γ (cprodCl h X γ) := by
  intro R S Xs Ys hXs hYs
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := hXs.2 (ε / 3) (by positivity)
  obtain ⟨N2, hN2⟩ := hYs.2 (ε / 3) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  have xp := hXs.1 n
  have yp := hYs.1 n
  have a1 := cp_symm (Xs n) (Ys n) xp.1.1 xp.2.1.1 yp.1.1 yp.2.1.1 γ hγ
  have a2 := cp_bound (Ys n).curve X.curve (Xs n) xp.1.1 xp.2.1.1 xp.1.2 γ hγ _ h2
  have a3 := cp_symm X (Xs n) hX.1.1 hX.2.1.1 xp.1.1 xp.2.1.1 γ hγ
  have a4 := cp_bound (Xs n).curve h X hX.1.1 hX.2.1.1 hX.1.2 γ hγ _ h1
  rw [Real.dist_eq]
  rw [a3] at a2
  rw [a1]
  have := abs_sub_le (cprodCl (Ys n).curve (Xs n) γ) (cprodCl (Xs n).curve X γ) (cprodCl h X γ)
  linarith

lemma inLR_self (X : CPair) (hX : X.IsFin) : ∃ S : ℝ, X.InLR S := by
  refine ⟨∑ i, X.p i / X.q i, hX.1, hX.2.1, fun i => ?_⟩
  by_cases hq : X.q i = 0
  · simp [hq, hX.2.2 i hq]
  · have hqpos : 0 < X.q i := lt_of_le_of_ne (hX.2.1.1 i) (Ne.symm hq)
    have h1 : X.p i / X.q i ≤ ∑ j, X.p j / X.q j :=
      Finset.single_le_sum (f := fun j => X.p j / X.q j)
        (fun j _ => div_nonneg (hX.1.1 j) (hX.2.1.1 j)) (Finset.mem_univ i)
    rw [div_le_iff₀ hqpos] at h1
    linarith

lemma cprod_eq (h : ℝ → ℝ) (R : ℝ) (hA : Adm h R) (X : CPair) (hX : X.IsFin) (γ : ℝ)
    (hγ : 0 ≤ γ) : cprod h X.curve γ = cprodCl h X γ := by
  have hex : ∃ v, ProdLimit h X.curve γ v := ⟨_, prodLimit h X hX γ hγ⟩
  have hc : ProdLimit h X.curve γ hex.choose := hex.choose_spec
  have e : cprod h X.curve γ = hex.choose := by
    unfold cprod; exact dif_pos hex
  rw [e]
  obtain ⟨Xs, hXs⟩ := exists_seq hA
  obtain ⟨S, hS⟩ := inLR_self X hX
  have hY : ApproxSeq X.curve S (fun _ => X) :=
    ⟨fun _ => hS, fun ε hε => ⟨0, fun n _ γ _ => by simpa using hε.le⟩⟩
  exact tendsto_nhds_unique (hc R S Xs (fun _ => X) hXs hY)
    (prodLimit h X hX γ hγ R S Xs (fun _ => X) hXs hY)


section S3


variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tr_re_nonneg (P Q : Matrix ι ι ℂ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) : 0 ≤ (P * Q).trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ
  have h1 : (P * (star B * B)).trace = (B * P * Bᴴ).trace := by
    rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have h2 : (B * P * Bᴴ).PosSemidef := (Matrix.nonneg_iff_posSemidef.1 hP).mul_mul_conjTranspose_same B
  rw [h1]
  exact (Complex.nonneg_iff.1 h2.trace_nonneg).1

/-- indicator projection -/
noncomputable def proj (N : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) N

lemma cont_fin (N : Matrix ι ι ℂ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ N) :=
  (Matrix.finite_real_spectrum (A := N)).continuousOn f

lemma proj_nonneg (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : 0 ≤ proj N := by
  unfold proj
  apply cfc_nonneg
  intro x _
  split_ifs <;> norm_num

lemma proj_le_one (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N ≤ 1 := by
  unfold proj
  have := cfc_le_algebraMap (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) 1 N
    (fun x _ => by split_ifs <;> norm_num) (cont_fin N _)
  simpa using this

lemma proj_mul (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) : proj N * N = N⁺ := by
  unfold proj
  have hm := cfc_mul (fun x : ℝ => if 0 < x then (1 : ℝ) else 0) (id : ℝ → ℝ) N
    (cont_fin N _) (cont_fin N _)
  rw [cfc_id ℝ N] at hm
  rw [← hm, ← posPart_cfc]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x
  · simp [hx, hx.le]
  · simp [hx, le_of_not_gt hx]


end S3

section S4
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma var_le (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) (Λ : Matrix ι ι ℂ) (h0 : 0 ≤ Λ)
    (h1 : Λ ≤ 1) : (Λ * N).trace.re ≤ (N⁺).trace.re := by
  have e : N = N⁺ - N⁻ := (CFC.posPart_sub_negPart N hN).symm
  have a1 := tr_re_nonneg (1 - Λ) (N⁺) (sub_nonneg.2 h1) (CFC.posPart_nonneg N)
  have a2 := tr_re_nonneg Λ (N⁻) h0 (CFC.negPart_nonneg N)
  have : (Λ * N).trace = (Λ * N⁺).trace - (Λ * N⁻).trace := by
    conv_lhs => rw [e]
    rw [Matrix.mul_sub, trace_sub]
  rw [this, Complex.sub_re]
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re] at a1
  linarith

lemma var_eq (N : Matrix ι ι ℂ) (hN : IsSelfAdjoint N) :
    ((proj N) * N).trace.re = (N⁺).trace.re := by
  rw [proj_mul N hN]

def IsEff (Λ : Matrix ι ι ℂ) : Prop := 0 ≤ Λ ∧ Λ ≤ 1

lemma saN (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (s : ℝ) :
    IsSelfAdjoint (ρ - (s : ℂ) • σ) := by
  have h1 : IsSelfAdjoint ρ := hρ.isHermitian
  have h2 : IsSelfAdjoint σ := hσ.isHermitian
  exact h1.sub (IsSelfAdjoint.smul (by unfold IsSelfAdjoint; rw [Complex.star_def]; exact Complex.conj_ofReal s) h2)

lemma lin (ρ σ Λ : Matrix ι ι ℂ) (s : ℝ) :
    (Λ * (ρ - (s : ℂ) • σ)).trace.re = (Λ * ρ).trace.re - s * (Λ * σ).trace.re := by
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re, Matrix.mul_smul, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

structure QOK (A : Pair) : Prop where
  rho : A.ρ.PosSemidef
  sig : A.σ.PosSemidef
  trr : A.ρ.trace = 1
  trs : A.σ.trace = 1

lemma hockey_ge (A : Pair) (hA : QOK A) (s : ℝ) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re ≤ A.hockey s := by
  rw [← lin, hockey_eq]
  exact var_le _ (saN _ _ hA.rho hA.sig s) Λ hΛ.1 hΛ.2

lemma hockey_ex (A : Pair) (hA : QOK A) (s : ℝ) :
    ∃ Λ : Matrix A.ι A.ι ℂ, IsEff Λ ∧
      (Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re = A.hockey s := by
  refine ⟨proj (A.ρ - (s : ℂ) • A.σ), ⟨proj_nonneg _ (saN _ _ hA.rho hA.sig s),
    proj_le_one _ (saN _ _ hA.rho hA.sig s)⟩, ?_⟩
  rw [← lin, hockey_eq]
  exact var_eq _ (saN _ _ hA.rho hA.sig s)

lemma tr_le_one (A : Pair) (hA : QOK A) (Λ : Matrix A.ι A.ι ℂ) (hΛ : IsEff Λ) :
    0 ≤ (Λ * A.σ).trace.re ∧ (Λ * A.σ).trace.re ≤ 1 := by
  refine ⟨tr_re_nonneg _ _ hΛ.1 (Matrix.nonneg_iff_posSemidef.2 hA.sig), ?_⟩
  have := tr_re_nonneg (1 - Λ) A.σ (sub_nonneg.2 hΛ.2) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
  rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, Complex.sub_re, hA.trs] at this
  simp at this
  linarith

lemma hockey_zero (A : Pair) (hA : QOK A) : A.hockey 0 = 1 := by
  rw [hockey_eq]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero]
  rw [(CFC.posPart_eq_self A.ρ).2 (Matrix.nonneg_iff_posSemidef.2 hA.rho), hA.trr]
  simp

lemma hockey_van (A : Pair) (hA : QOK A) (R : ℝ) (hR : A.ρ ≤ (R : ℂ) • A.σ) (s : ℝ) (hs : R ≤ s) :
    A.hockey s = 0 := by
  rw [hockey_eq]
  have : (A.ρ - (s : ℂ) • A.σ)⁺ = 0 := by
    rw [CFC.posPart_eq_zero_iff _ (saN _ _ hA.rho hA.sig s)]
    have h1 : ((s : ℂ) - R) • A.σ ≥ 0 := by
      have : ((s : ℂ) - R) = ((s - R : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.coe_smul]
      exact smul_nonneg (by linarith) (Matrix.nonneg_iff_posSemidef.2 hA.sig)
    have : A.ρ - (s : ℂ) • A.σ = (A.ρ - (R : ℂ) • A.σ) - ((s : ℂ) - R) • A.σ := by
      rw [sub_smul]; abel
    rw [this]
    have h2 : A.ρ - (R : ℂ) • A.σ ≤ 0 := sub_nonpos.2 hR
    exact sub_nonpos.2 (h2.trans h1)
  rw [this]; simp

lemma adm_hockey (A : Pair) (hA : QOK A) (R : ℝ) (hR0 : 0 < R) (hR : A.ρ ≤ (R : ℂ) • A.σ) :
    Adm A.hockey R := by
  refine ⟨hR0, hockey_zero A hA, ?_, ?_, ?_, fun s hs => hockey_van A hA R hR s hs⟩
  · intro x hx y hy hxy
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA y
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    have : 0 ≤ (y - x) * (Λ * A.σ).trace.re := mul_nonneg (by linarith) h2.1
    linarith
  · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA (a • x + b • y)
    have h1 := hockey_ge A hA x Λ hΛ
    have h2 := hockey_ge A hA y Λ hΛ
    simp only [smul_eq_mul] at hE ⊢
    have e : (Λ * A.ρ).trace.re - (a * x + b * y) * (Λ * A.σ).trace.re =
        a * ((Λ * A.ρ).trace.re - x * (Λ * A.σ).trace.re) +
        b * ((Λ * A.ρ).trace.re - y * (Λ * A.σ).trace.re) := by
      have : (Λ * A.ρ).trace.re = (a + b) * (Λ * A.ρ).trace.re := by rw [hab, one_mul]
      nlinarith [this]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · intro a b ha hab
    obtain ⟨Λ, hΛ, hE⟩ := hockey_ex A hA a
    have h1 := hockey_ge A hA b Λ hΛ
    have h2 := tr_le_one A hA Λ hΛ
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 h2.2)]

lemma proj_idem (N : Matrix ι ι ℂ) : proj N * proj N = proj N := by
  unfold proj
  rw [← cfc_mul _ _ N (cont_fin N _) (cont_fin N _)]
  apply cfc_congr
  intro x _
  by_cases hx : 0 < x <;> simp [hx]

lemma proj_sa (N : Matrix ι ι ℂ) : IsSelfAdjoint (proj N) := cfc_predicate _ _

lemma le_trace (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) : ρ ≤ (ρ.trace.re) • (1 : Matrix ι ι ℂ) := by
  have hH := hρ.isHermitian
  have h1 := cfc_le_algebraMap (fun x : ℝ => x) (ρ.trace.re) ρ ?_ (cont_fin ρ _)
  · rw [cfc_id' ℝ ρ] at h1
    simpa [Algebra.algebraMap_eq_smul_one] using h1
  · intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hH.trace_eq_sum_eigenvalues]
    simp only [Complex.re_sum, RCLike.ofReal_re]
    exact Finset.single_le_sum (f := fun j => hH.eigenvalues j)
      (fun j _ => hρ.eigenvalues_nonneg j) (Finset.mem_univ i)

lemma proj_le_smul (σ : Matrix ι ι ℂ) (hσ : σ.PosSemidef) :
    ∃ r : ℝ, 0 ≤ r ∧ proj σ ≤ r • σ := by
  have hH := hσ.isHermitian
  refine ⟨∑ i, (hH.eigenvalues i)⁻¹, Finset.sum_nonneg (fun i _ => inv_nonneg.2 (hσ.eigenvalues_nonneg i)), ?_⟩
  set r := ∑ i, (hH.eigenvalues i)⁻¹ with hr
  have h0 : 0 ≤ cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ := by
    apply cfc_nonneg
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    have hi := hσ.eigenvalues_nonneg i
    by_cases hp : 0 < hH.eigenvalues i
    · have : (hH.eigenvalues i)⁻¹ ≤ r :=
        Finset.single_le_sum (f := fun j => (hH.eigenvalues j)⁻¹)
          (fun j _ => inv_nonneg.2 (hσ.eigenvalues_nonneg j)) (Finset.mem_univ i)
      rw [inv_le_iff_one_le_mul₀ hp] at this
      simp only [hp, if_true]; linarith
    · have : hH.eigenvalues i = 0 := le_antisymm (not_lt.1 hp) hi
      simp [this]
  have e : cfc (fun x : ℝ => r * x - (if 0 < x then (1 : ℝ) else 0)) σ = r • σ - proj σ := by
    unfold proj
    rw [cfc_sub _ _ σ (cont_fin σ _) (cont_fin σ _), cfc_const_mul r (fun x => x) σ (cont_fin σ _),
      cfc_id' ℝ σ]
  rw [e] at h0
  exact sub_nonneg.1 h0

lemma supp_bound (ρ σ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : SuppLE ρ σ) : ∃ R : ℝ, 0 < R ∧ ρ ≤ (R : ℂ) • σ := by
  have hσs : IsSelfAdjoint σ := hσ.isHermitian
  have hσn : 0 ≤ σ := Matrix.nonneg_iff_posSemidef.2 hσ
  have hPσ : proj σ * σ = σ := by rw [proj_mul σ hσs]; exact (CFC.posPart_eq_self σ).2 hσn
  have hPρ : proj σ * ρ = ρ := by
    rw [Matrix.ext_iff_mulVec]
    intro v
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨w, hw⟩ := hs ⟨v, rfl⟩
    have hw' : σ *ᵥ w = ρ *ᵥ v := hw
    rw [← hw', Matrix.mulVec_mulVec, hPσ]
  have hPh : (proj σ)ᴴ = proj σ := by
    have := (proj_sa σ).star_eq
    rwa [star_eq_conjTranspose] at this
  have hρP : ρ * proj σ = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hPh, hρ.isHermitian.eq] at this
  have hρPP : proj σ * ρ * (proj σ)ᴴ = ρ := by rw [hPh, hPρ, hρP]
  obtain ⟨r, hr0, hr⟩ := proj_le_smul σ hσ
  set c := ρ.trace.re with hc
  have hc0 : 0 ≤ c := (Complex.nonneg_iff.1 hρ.trace_nonneg).1
  have h1 : 0 ≤ c • (1 : Matrix ι ι ℂ) - ρ := sub_nonneg.2 (le_trace ρ hρ)
  have h2 := (Matrix.nonneg_iff_posSemidef.1 h1).mul_mul_conjTranspose_same (proj σ)
  rw [Matrix.mul_sub, Matrix.sub_mul, hρPP, hPh, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    proj_idem] at h2
  have h3 : ρ ≤ c • proj σ := sub_nonneg.1 (Matrix.nonneg_iff_posSemidef.2 h2)
  have h4 : c • proj σ ≤ c • (r • σ) := smul_le_smul_of_nonneg_left hr hc0
  have h5 : c • (r • σ) ≤ (c * r + 1) • σ := by
    rw [smul_smul]
    have : 0 ≤ (c * r + 1) • σ - (c * r) • σ := by
      rw [← sub_smul]; simpa using hσn
    exact sub_nonneg.1 this
  refine ⟨c * r + 1, by positivity, ?_⟩
  rw [Complex.coe_smul]
  exact h3.trans (h4.trans h5)

lemma main (A : Pair) (hA : A.IsQ) (X : CPair) (hX : X.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ ∧
      cprod A.hockey X.curve γ = (A.tensor X.toPair).hockey γ := by
  have hQ : QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  have hadm := adm_hockey A hQ R hR0 hR
  have h1 : (A.tensor X.toPair).hockey γ = cprodCl A.hockey X γ :=
    tensor_hockey A hA.1 X hX.1.1 hX.2.1.1 γ hγ
  exact ⟨h1, by rw [cprod_eq A.hockey R hadm X hX γ hγ, h1]⟩

end S4

end E32
end CatalyticLorenzRE
end E32file

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma Kint (α c : ℝ) (hα0 : 0 < α) (hc : 0 < c) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (trivCurve (c * γ) - trivCurve γ)) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (trivCurve (c * γ) - trivCurve γ)
      = if α = 1 then -Real.log c else (c ^ (1 - α) - 1) / (α * (α - 1)) := by
  by_cases hα : α = 1
  · subst hα
    obtain ⟨i, v⟩ := Ic1 c hc
    have e : ∀ γ : ℝ, γ ^ ((1:ℝ) - 2) * (trivCurve (c * γ) - trivCurve γ)
        = (trivCurve (c * γ) - trivCurve γ) / γ := by
      intro γ
      rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; ring
    simp only [e, if_pos rfl]
    exact ⟨i, v⟩
  · simp only [if_neg hα]; exact Ic α c hα hα0 hc

lemma triv_nonneg (x : ℝ) : 0 ≤ trivCurve x := le_max_right _ _

lemma adm_low (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (γ : ℝ) (hγ : 0 ≤ γ) :
    trivCurve γ ≤ h γ := by
  have h0 : 0 ≤ h γ := by
    have := hA.anti (Set.mem_Ici.2 hγ)
      (Set.mem_Ici.2 (le_trans hγ (le_max_left γ R) : (0:ℝ) ≤ max γ R)) (le_max_left γ R)
    rw [hA.van _ (le_max_right γ R)] at this; exact this
  have h1 := hA.lip 0 γ le_rfl hγ
  rw [hA.h0] at h1
  unfold trivCurve
  exact max_le (by linarith) h0

lemma adm_up (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (γ : ℝ) (hγ : 0 ≤ γ) :
    h γ ≤ trivCurve (1 / R * γ) := by
  by_cases hR : R ≤ γ
  · rw [hA.van γ hR]; exact triv_nonneg _
  · push Not at hR
    have hR0 := hA.hR
    have hb : γ / R ≤ 1 := (div_le_one hR0).2 hR.le
    have hc := hA.conv.2 (Set.mem_Ici.2 (le_refl (0:ℝ))) (Set.mem_Ici.2 hR0.le)
      (show (0:ℝ) ≤ 1 - γ / R by linarith) (div_nonneg hγ hR0.le) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    rw [show γ / R * R = γ by field_simp, hA.h0, hA.van R le_rfl] at hc
    unfold trivCurve
    refine le_trans ?_ (le_max_left _ _)
    have : 1 / R * γ = γ / R := by ring
    rw [this]; linarith

lemma meas_h (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) :
    AEMeasurable h (volume.restrict (Set.Ioi (0:ℝ))) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (hA.anti.mono Set.Ioi_subset_Ici_self)

lemma G_int (α : ℝ) (hα0 : 0 < α) (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (h γ - trivCurve γ)) (Set.Ioi 0) := by
  have hb := (Kint α (1 / R) hα0 (by have := hA.hR; positivity)).1
  refine Integrable.mono' hb ?_ ?_
  · have hm : AEMeasurable (fun γ : ℝ => γ ^ (α - 2) * (h γ - trivCurve γ))
        (volume.restrict (Set.Ioi (0:ℝ))) := by
      refine (measurable_id.pow_const _).aemeasurable.mul ?_
      refine (meas_h h R hA).sub ?_
      exact (show Continuous trivCurve by unfold trivCurve; fun_prop).measurable.aemeasurable
    exact hm.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
    have hγ' : (0:ℝ) < γ := hγ
    have hp : 0 ≤ γ ^ (α - 2) := (Real.rpow_pos_of_pos hγ' _).le
    have l := adm_low h R hA γ hγ'.le
    have u := adm_up h R hA γ hγ'.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hp

lemma scale_int (α c : ℝ) (hc : 0 < c) (g : ℝ → ℝ)
    (hg : IntegrableOn (fun u : ℝ => u ^ (α - 2) * g u) (Set.Ioi 0)) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * g (c * γ)) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * g (c * γ) =
      c ^ (1 - α) * ∫ u in Set.Ioi (0:ℝ), u ^ (α - 2) * g u := by
  set F : ℝ → ℝ := fun u => u ^ (α - 2) * g u with hF
  have e : ∀ γ ∈ Set.Ioi (0:ℝ), γ ^ (α - 2) * g (c * γ) = c ^ (2 - α) * F (c * γ) := by
    intro γ hγ
    have hγ' : (0:ℝ) < γ := hγ
    simp only [hF]
    rw [Real.mul_rpow hc.le hγ'.le]
    have : c ^ (2 - α) * c ^ (α - 2) = 1 := by
      rw [← Real.rpow_add hc]; simp
    calc γ ^ (α - 2) * g (c * γ) = (c ^ (2 - α) * c ^ (α - 2)) * γ ^ (α - 2) * g (c * γ) := by
          rw [this, one_mul]
      _ = _ := by ring
  have hint : IntegrableOn (fun γ : ℝ => F (c * γ)) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff F 0 hc, mul_zero]; exact hg
  have h2 : IntegrableOn (fun γ : ℝ => c ^ (2 - α) * F (c * γ)) (Set.Ioi 0) := hint.const_mul _
  refine ⟨IntegrableOn.congr_fun h2 (fun γ hγ => (e γ hγ).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_mul_left_Ioi F 0 hc, mul_zero, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show (1 - α) = (2 - α) + (-1) by ring, Real.rpow_add hc, Real.rpow_neg_one]

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

noncomputable def Iα (α : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (h γ - trivCurve γ)

noncomputable def Sα (α : ℝ) (Z : CPair) : ℝ :=
  ∑ x, if 0 < Z.p x then Z.p x * (Z.q x / Z.p x) ^ (1 - α) else 0

noncomputable def uu (h : ℝ → ℝ) (Z : CPair) (x : Fin Z.n) (γ : ℝ) : ℝ :=
  if 0 < Z.p x then Z.p x * (h (Z.q x / Z.p x * γ) - trivCurve (Z.q x / Z.p x * γ)) else 0

lemma q_pos (Z : CPair) (hZ : Z.IsFin) (x : Fin Z.n) (hp : 0 < Z.p x) : 0 < Z.q x := by
  rcases (hZ.2.1.1 x).eq_or_lt with h | h
  · exact absurd (hZ.2.2 x h.symm) hp.ne'
  · exact h

lemma sum_p_pos (Z : CPair) (hZ : Z.IsFin) : ∑ x, (if 0 < Z.p x then Z.p x else 0) = 1 := by
  rw [← hZ.1.2]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs with hp
  · rfl
  · exact (le_antisymm (not_lt.1 hp) (hZ.1.1 x)).symm

lemma tensor_sub (A : Pair) (hA : A.IsState) (Z : CPair) (hZ : Z.IsFin) (γ : ℝ) (hγ : 0 ≤ γ) :
    (A.tensor Z.toPair).hockey γ - trivCurve γ = ∑ x, (uu A.hockey Z x γ + tm Z x γ) := by
  rw [E32.tensor_hockey A hA Z hZ.1.1 hZ.2.1.1 γ hγ]
  have h1 : trivCurve γ = ∑ x, (if 0 < Z.p x then Z.p x else 0) * trivCurve γ := by
    rw [← Finset.sum_mul, sum_p_pos Z hZ, one_mul]
  conv_lhs => rw [h1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold uu tm
  by_cases hp : 0 < Z.p x
  · simp only [if_pos hp]
    rw [show γ * Z.q x / Z.p x = Z.q x / Z.p x * γ by ring]; ring
  · simp [hp]

lemma uu_int (α : ℝ) (hα0 : 0 < α) (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (Z : CPair)
    (hZ : Z.IsFin) (x : Fin Z.n) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * uu h Z x γ) (Set.Ioi 0) ∧
    ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * uu h Z x γ =
      (if 0 < Z.p x then Z.p x * (Z.q x / Z.p x) ^ (1 - α) else 0) * Iα α h := by
  by_cases hp : 0 < Z.p x
  · have hq := q_pos Z hZ x hp
    obtain ⟨i, v⟩ := scale_int α (Z.q x / Z.p x) (div_pos hq hp) (fun u => h u - trivCurve u)
      (G_int α hα0 h R hA)
    beta_reduce at i v
    have e : ∀ γ : ℝ, γ ^ (α - 2) * uu h Z x γ = Z.p x * (γ ^ (α - 2) *
        (h (Z.q x / Z.p x * γ) - trivCurve (Z.q x / Z.p x * γ))) := by
      intro γ; simp only [uu, if_pos hp]; ring
    simp only [e, if_pos hp]
    refine ⟨i.const_mul _, ?_⟩
    rw [integral_const_mul, v]; unfold Iα; ring
  · simp [uu, hp]

lemma tm_int2 (α : ℝ) (hα0 : 0 < α) (Z : CPair) (hZ : Z.IsFin) (x : Fin Z.n) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * tm Z x γ) (Set.Ioi 0) := by
  by_cases hp : 0 < Z.p x
  · have hq := q_pos Z hZ x hp
    have i := (Kint α (Z.q x / Z.p x) hα0 (div_pos hq hp)).1
    have e : ∀ γ : ℝ, γ ^ (α - 2) * tm Z x γ = Z.p x * (γ ^ (α - 2) *
        (trivCurve (Z.q x / Z.p x * γ) - trivCurve γ)) := by
      intro γ; simp only [tm, if_pos hp]; ring
    simp only [e]; exact i.const_mul _
  · simp [tm, hp]

lemma adm_of_Q (A : Pair) (hA : A.IsQ) : ∃ R : ℝ, E32.Adm A.hockey R := by
  have hQ : E32.QOK A := ⟨hA.1.1.1, hA.1.2.1, hA.1.1.2, hA.1.2.2⟩
  obtain ⟨R, hR0, hR⟩ := E32.supp_bound A.ρ A.σ hQ.rho hQ.sig hA.2
  exact ⟨R, E32.adm_hockey A hQ R hR0 hR⟩

lemma I_tensor (α : ℝ) (hα0 : 0 < α) (A : Pair) (hA : A.IsQ) (Z : CPair) (hZ : Z.IsFin) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * ((A.tensor Z.toPair).hockey γ - trivCurve γ))
      (Set.Ioi 0) ∧
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (Z.curve γ - trivCurve γ)) (Set.Ioi 0) ∧
    Iα α (A.tensor Z.toPair).hockey = Sα α Z * Iα α A.hockey + Iα α Z.curve := by
  obtain ⟨R, hadm⟩ := adm_of_Q A hA
  have hU : ∀ x ∈ Finset.univ, IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * uu A.hockey Z x γ)
      (Set.Ioi 0) := fun x _ => (uu_int α hα0 A.hockey R hadm Z hZ x).1
  have hT : ∀ x ∈ Finset.univ, IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * tm Z x γ)
      (Set.Ioi 0) := fun x _ => tm_int2 α hα0 Z hZ x
  have iU : IntegrableOn (fun γ : ℝ => ∑ x, γ ^ (α - 2) * uu A.hockey Z x γ) (Set.Ioi 0) :=
    integrable_finset_sum _ hU
  have iT : IntegrableOn (fun γ : ℝ => ∑ x, γ ^ (α - 2) * tm Z x γ) (Set.Ioi 0) :=
    integrable_finset_sum _ hT
  have eq1 : Set.EqOn (fun γ : ℝ => γ ^ (α - 2) * ((A.tensor Z.toPair).hockey γ - trivCurve γ))
      (fun γ : ℝ => (∑ x, γ ^ (α - 2) * uu A.hockey Z x γ) + ∑ x, γ ^ (α - 2) * tm Z x γ)
      (Set.Ioi 0) := by
    intro γ hγ
    have hγ' : (0:ℝ) ≤ γ := le_of_lt hγ
    simp only
    rw [tensor_sub A hA.1 Z hZ γ hγ', Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  have eq2 : Set.EqOn (fun γ : ℝ => γ ^ (α - 2) * (Z.curve γ - trivCurve γ))
      (fun γ : ℝ => ∑ x, γ ^ (α - 2) * tm Z x γ) (Set.Ioi 0) := by
    intro γ hγ
    simp only
    rw [curve_sub Z hZ γ (le_of_lt hγ), Finset.mul_sum]
  refine ⟨IntegrableOn.congr_fun (iU.add iT) (fun γ hγ => (eq1 hγ).symm) measurableSet_Ioi,
    IntegrableOn.congr_fun iT (fun γ hγ => (eq2 hγ).symm) measurableSet_Ioi, ?_⟩
  unfold Iα
  rw [setIntegral_congr_fun measurableSet_Ioi eq1, integral_add iU iT, integral_finset_sum _ hU,
    setIntegral_congr_fun measurableSet_Ioi eq2, integral_finset_sum _ hT]
  rw [Finset.sum_congr rfl (fun x _ => (uu_int α hα0 A.hockey R hadm Z hZ x).2)]
  unfold Sα Iα
  rw [Finset.sum_mul]

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma term_eq (α : ℝ) (hα0 : 0 < α) (Z : CPair) (hZ : Z.IsFin) :
    Sα α Z = ∑ x, if 0 < Z.q x then Z.p x ^ α * Z.q x ^ (1 - α) else 0 := by
  unfold Sα
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hp0 := hZ.1.1 x
  by_cases hp : 0 < Z.p x
  · have hq := q_pos Z hZ x hp
    rw [if_pos hp, if_pos hq]
    rw [Real.div_rpow hq.le hp.le]
    have hpos : 0 < Z.p x ^ (1 - α) := Real.rpow_pos_of_pos hp _
    have h5 : Z.p x ^ (1 - α) * Z.p x ^ α = Z.p x := by
      rw [← Real.rpow_add hp, show 1 - α + α = 1 by ring, Real.rpow_one]
    have hpa : Z.p x ^ α = Z.p x / Z.p x ^ (1 - α) := by
      field_simp; linarith [h5]
    rw [hpa]
    field_simp
  · have : Z.p x = 0 := le_antisymm (not_lt.1 hp) hp0
    rw [if_neg hp]
    by_cases hq : 0 < Z.q x
    · rw [if_pos hq, this, Real.zero_rpow hα0.ne']; simp
    · rw [if_neg hq]

lemma S_pos (α : ℝ) (hα0 : 0 < α) (Z : CPair) (hZ : Z.IsFin) : 0 < Sα α Z := by
  have hex : ∃ x, 0 < Z.p x := by
    by_contra hne
    push Not at hne
    have : ∑ x, Z.p x = 0 :=
      Finset.sum_eq_zero (fun x _ => le_antisymm (hne x) (hZ.1.1 x))
    have h1 := hZ.1.2
    linarith
  obtain ⟨x0, hx0⟩ := hex
  unfold Sα
  refine Finset.sum_pos' (fun x _ => ?_) ⟨x0, Finset.mem_univ _, ?_⟩
  · split_ifs with hp
    · exact mul_nonneg hp.le (Real.rpow_nonneg (div_nonneg (hZ.2.1.1 x) hp.le) _)
    · exact le_rfl
  · rw [if_pos hx0]
    exact mul_pos hx0 (Real.rpow_pos_of_pos (div_pos (q_pos Z hZ x0 hx0) hx0) _)

lemma I_nonneg (α : ℝ) (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) : 0 ≤ Iα α h := by
  unfold Iα
  refine setIntegral_nonneg measurableSet_Ioi (fun γ hγ => ?_)
  have hγ' : (0:ℝ) < γ := hγ
  exact mul_nonneg (Real.rpow_pos_of_pos hγ' _).le (by linarith [adm_low h R hA γ hγ'.le])

lemma Q_pos (α : ℝ) (hα0 : 0 < α) (hα : α ≠ 1) (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) :
    0 < Qalpha α h := by
  have hR := hA.hR
  have hc : (0:ℝ) < 1 / R := by positivity
  obtain ⟨iK, vK⟩ := Kint α (1 / R) hα0 hc
  rw [if_neg hα] at vK
  have hI0 := I_nonneg α h R hA
  have hIK : Iα α h ≤ ((1 / R) ^ (1 - α) - 1) / (α * (α - 1)) := by
    rw [← vK]
    unfold Iα
    refine setIntegral_mono_on (G_int α hα0 h R hA) iK measurableSet_Ioi (fun γ hγ => ?_)
    have hγ' : (0:ℝ) < γ := hγ
    exact mul_le_mul_of_nonneg_left (by linarith [adm_up h R hA γ hγ'.le])
      (Real.rpow_pos_of_pos hγ' _).le
  unfold Qalpha
  change 0 < 1 + α * (α - 1) * Iα α h
  rcases lt_or_gt_of_ne hα with h1 | h1
  · have hneg : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
    have := mul_le_mul_of_nonpos_left hIK hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at this
    have hp : 0 < (1 / R) ^ (1 - α) := Real.rpow_pos_of_pos hc _
    linarith
  · have hpos : 0 < α * (α - 1) := mul_pos hα0 (by linarith)
    nlinarith

lemma Q_tensor (α : ℝ) (hα0 : 0 < α) (hα : α ≠ 1) (A : Pair) (hA : A.IsQ) (Z : CPair)
    (hZ : Z.IsFin) :
    Qalpha α (A.tensor Z.toPair).hockey = Sα α Z * Qalpha α A.hockey := by
  obtain ⟨_, _, hI⟩ := I_tensor α hα0 A hA Z hZ
  have hQZ : Qalpha α Z.curve = Sα α Z := by
    rw [term_eq α hα0 Z hZ]; exact Q_curve α hα hα0 Z hZ
  have e1 : Qalpha α (A.tensor Z.toPair).hockey =
      1 + α * (α - 1) * Iα α (A.tensor Z.toPair).hockey := rfl
  have e2 : Qalpha α A.hockey = 1 + α * (α - 1) * Iα α A.hockey := rfl
  have e3 : Qalpha α Z.curve = 1 + α * (α - 1) * Iα α Z.curve := rfl
  rw [e1, e2, hI]
  rw [e3] at hQZ
  linear_combination hQZ

lemma Jfun_eq (h : ℝ → ℝ) : Jfun h = (1 / Real.log 2) * Iα 1 h := by
  unfold Jfun Iα
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun γ hγ => ?_)
  show (h γ - trivCurve γ) / γ = γ ^ ((1:ℝ) - 2) * (h γ - trivCurve γ)
  rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]; ring

lemma S_one (Z : CPair) (hZ : Z.IsFin) : Sα 1 Z = 1 := by
  unfold Sα
  rw [← sum_p_pos Z hZ]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> simp

theorem additive (α : ℝ) (hα0 : 0 < α) (A : Pair) (hA : A.IsQ) (Z : CPair) (hZ : Z.IsFin) :
    htRenyi α (A.tensor Z.toPair) = htRenyi α A + htRenyi α Z.toPair := by
  obtain ⟨_, _, hI⟩ := I_tensor α hα0 A hA Z hZ
  by_cases hα : α = 1
  · subst hα
    unfold htRenyi
    simp only [if_true]
    have hc : Z.toPair.hockey = Z.curve := funext (hockey_toPair Z)
    rw [hc, Jfun_eq, Jfun_eq, Jfun_eq, hI, S_one Z hZ]
    ring
  · obtain ⟨R, hadm⟩ := adm_of_Q A hA
    have hQA := Q_pos α hα0 hα A.hockey R hadm
    have hS := S_pos α hα0 Z hZ
    rw [htRenyi_cl α hα0 Z hZ]
    unfold htRenyi renyiCl
    rw [if_neg hα, if_neg hα, if_neg hα, Q_tensor α hα0 hα A hA Z hZ, ← term_eq α hα0 Z hZ,
      Real.logb_mul hS.ne' hQA.ne']
    field_simp
    ring

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma toPair_state (Z : CPair) (hZ : Z.IsFin) : Z.toPair.IsState := by
  have f : ∀ v : Fin Z.n → ℝ, (∀ i, 0 ≤ v i) → ∑ i, v i = 1 →
      IsDensity (diagonal (fun i => (v i : ℂ))) := by
    intro v h0 h1
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]
      intro i
      rw [Complex.nonneg_iff]; simp [h0 i]
    · rw [Matrix.trace_diagonal]
      exact_mod_cast h1
  exact ⟨f _ hZ.1.1 hZ.1.2, f _ hZ.2.1.1 hZ.2.1.2⟩

lemma tensor_state (A : Pair) (hA : A.IsState) (C : Pair) (hC : C.IsState) :
    (A.tensor C).IsState := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hA.1.1.kronecker hC.1.1
  · change (Matrix.trace (kroneckerMap (· * ·) A.ρ C.ρ)) = 1
    have := Matrix.trace_kronecker A.ρ C.ρ
    rw [hA.1.2, hC.1.2, one_mul] at this
    exact this
  · exact hA.2.1.kronecker hC.2.1
  · change (Matrix.trace (kroneckerMap (· * ·) A.σ C.σ)) = 1
    have := Matrix.trace_kronecker A.σ C.σ
    rw [hA.2.2, hC.2.2, one_mul] at this
    exact this

lemma qok_of_state (A : Pair) (hA : A.IsState) : E32.QOK A :=
  ⟨hA.1.1, hA.2.1, hA.1.2, hA.2.2⟩

lemma isEff_iff {ι : Type} [Fintype ι] [DecidableEq ι] (Λ : Matrix ι ι ℂ) :
    Pair.IsEffect Λ ↔ E32.IsEff Λ := by
  unfold Pair.IsEffect E32.IsEff
  rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]

lemma pguess_eq (A : Pair) (hQ : E32.QOK A) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    A.pguess t = (1 - t) + t * A.hockey ((1 - t) / t) := by
  set s := (1 - t) / t with hs
  have hts : t * s = 1 - t := by rw [hs]; field_simp
  have hval : ∀ Λ : Matrix A.ι A.ι ℂ,
      t * (Λ * A.ρ).trace.re + (1 - t) * ((1 - Λ) * A.σ).trace.re =
        (1 - t) + t * ((Λ * A.ρ).trace.re - s * (Λ * A.σ).trace.re) := by
    intro Λ
    have : ((1 - Λ) * A.σ).trace.re = 1 - (Λ * A.σ).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hQ.trs]; simp
    rw [this]
    have : t * (s * (Λ * A.σ).trace.re) = (1 - t) * (Λ * A.σ).trace.re := by
      rw [← mul_assoc, hts]
    nlinarith [this]
  unfold Pair.pguess
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · obtain ⟨Λ, hΛ, hE⟩ := E32.hockey_ex A hQ s
    refine ⟨Λ, (isEff_iff Λ).2 hΛ, ?_⟩
    rw [hval, hE]
  · rintro v ⟨Λ, hΛ, rfl⟩
    rw [hval]
    have := E32.hockey_ge A hQ s Λ ((isEff_iff Λ).1 hΛ)
    nlinarith [this]

lemma hockey_le_of_lorenz (A B : Pair) (hA : A.IsState) (hB : B.IsState) (h : LorenzGE A B)
    (γ : ℝ) (hγ : 0 ≤ γ) : B.hockey γ ≤ A.hockey γ := by
  set t : ℝ := 1 / (1 + γ) with ht
  have h1 : 0 < 1 + γ := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one h1]; linarith
  have hs : (1 - t) / t = γ := by
    rw [ht]; field_simp; ring
  have := h t ⟨ht0.le, ht1⟩
  rw [pguess_eq A (qok_of_state A hA) t ht0 ht1, pguess_eq B (qok_of_state B hB) t ht0 ht1, hs] at this
  nlinarith [this]

lemma D_mono (α : ℝ) (hα0 : 0 < α) (P P' : Pair)
    (iP : IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (P.hockey γ - trivCurve γ)) (Set.Ioi 0))
    (iP' : IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (P'.hockey γ - trivCurve γ)) (Set.Ioi 0))
    (hle : ∀ γ : ℝ, 0 ≤ γ → P'.hockey γ ≤ P.hockey γ)
    (hQ : α ≠ 1 → 0 < Qalpha α P.hockey ∧ 0 < Qalpha α P'.hockey) :
    htRenyi α P' ≤ htRenyi α P := by
  have hI : Iα α P'.hockey ≤ Iα α P.hockey := by
    unfold Iα
    refine setIntegral_mono_on iP' iP measurableSet_Ioi (fun γ hγ => ?_)
    have hγ' : (0:ℝ) < γ := hγ
    exact mul_le_mul_of_nonneg_left (by linarith [hle γ hγ'.le]) (Real.rpow_pos_of_pos hγ' _).le
  by_cases hα : α = 1
  · subst hα
    unfold htRenyi
    simp only [if_true]
    rw [Jfun_eq, Jfun_eq]
    exact mul_le_mul_of_nonneg_left hI (by have := Real.log_pos (one_lt_two); positivity)
  · obtain ⟨hQ1, hQ2⟩ := hQ hα
    have e1 : Qalpha α P.hockey = 1 + α * (α - 1) * Iα α P.hockey := rfl
    have e2 : Qalpha α P'.hockey = 1 + α * (α - 1) * Iα α P'.hockey := rfl
    unfold htRenyi
    simp only [if_neg hα]
    rcases lt_or_gt_of_ne hα with h1 | h1
    · have hneg : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
      have hQle : Qalpha α P.hockey ≤ Qalpha α P'.hockey := by
        rw [e1, e2]; nlinarith
      exact div_le_div_of_nonpos_of_le (by linarith)
        (Real.logb_le_logb_of_le one_lt_two hQ1 hQle)
    · have hpos : 0 < α * (α - 1) := mul_pos hα0 (by linarith)
      have hQle : Qalpha α P'.hockey ≤ Qalpha α P.hockey := by
        rw [e1, e2]; nlinarith
      exact div_le_div_of_nonneg_right
        (Real.logb_le_logb_of_le one_lt_two hQ2 hQle) (by linarith)

lemma Q_tensor_pos (α : ℝ) (hα0 : 0 < α) (hα : α ≠ 1) (A : Pair) (hA : A.IsQ) (Z : CPair)
    (hZ : Z.IsFin) : 0 < Qalpha α (A.tensor Z.toPair).hockey := by
  obtain ⟨R, hadm⟩ := adm_of_Q A hA
  rw [Q_tensor α hα0 hα A hA Z hZ]
  exact mul_pos (S_pos α hα0 Z hZ) (Q_pos α hα0 hα A.hockey R hadm)

theorem cat_mono (α : ℝ) (hα0 : 0 < α) (A B : Pair) (hA : A.IsQ) (hB : B.IsQ) (Z : CPair)
    (hZ : Z.IsFin) (h : LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair)) :
    htRenyi α B ≤ htRenyi α A := by
  have hmono := D_mono α hα0 (A.tensor Z.toPair) (B.tensor Z.toPair)
    (I_tensor α hα0 A hA Z hZ).1 (I_tensor α hα0 B hB Z hZ).1
    (hockey_le_of_lorenz _ _ (tensor_state A hA.1 _ (toPair_state Z hZ))
      (tensor_state B hB.1 _ (toPair_state Z hZ)) h)
    (fun hα => ⟨Q_tensor_pos α hα0 hα A hA Z hZ, Q_tensor_pos α hα0 hα B hB Z hZ⟩)
  rw [additive α hα0 A hA Z hZ, additive α hα0 B hB Z hZ] at hmono
  linarith

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma isFin_of_InLR (R : ℝ) (X : CPair) (hX : X.InLR R) : X.IsFin := by
  refine ⟨hX.1, hX.2.1, fun i hq => ?_⟩
  have h1 := hX.2.2 i
  rw [hq, mul_zero] at h1
  exact le_antisymm h1 (hX.1.1 i)

lemma adm_of_InLR (R : ℝ) (hR : 1 ≤ R) (X : CPair) (hX : X.InLR R) : E32.Adm X.curve R := by
  have hF := isFin_of_InLR R X hX
  have hQ := qok_of_state _ (toPair_state X hF)
  have hle : X.toPair.ρ ≤ (R : ℂ) • X.toPair.σ := by
    have h0 : (0 : Matrix (Fin X.n) (Fin X.n) ℂ) ≤ diagonal (fun i => ((R * X.q i - X.p i : ℝ) : ℂ)) :=
      diag_nonneg _ (fun i => by linarith [hX.2.2 i])
    have e : (diagonal (fun i => ((R * X.q i - X.p i : ℝ) : ℂ)) : Matrix (Fin X.n) (Fin X.n) ℂ) =
        (R : ℂ) • (diagonal (fun i => (X.q i : ℂ)) : Matrix (Fin X.n) (Fin X.n) ℂ) -
          diagonal (fun i => (X.p i : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [diagonal_apply, h]
    rw [e] at h0
    exact sub_nonneg.1 h0
  have := E32.adm_hockey X.toPair hQ R (by linarith) hle
  have hc : X.toPair.hockey = X.curve := funext (hockey_toPair X)
  rwa [hc] at this

lemma adm_le_one (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (γ : ℝ) (hγ : 0 ≤ γ) : h γ ≤ 1 := by
  have := adm_up h R hA γ hγ
  refine this.trans ?_
  unfold trivCurve
  refine max_le ?_ (by norm_num)
  have : 0 ≤ 1 / R * γ := mul_nonneg (by have := hA.hR; positivity) hγ
  linarith

lemma adm_diff (h k : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (hB : E32.Adm k R) (δ : ℝ) (γ : ℝ)
    (hγ : 0 ≤ γ) (hδ : |h γ - k γ| ≤ δ) : |h γ - k γ| ≤ min δ γ := by
  refine le_min hδ ?_
  have a1 := adm_low h R hA γ hγ
  have a2 := adm_low k R hB γ hγ
  have b1 := adm_le_one h R hA γ hγ
  have b2 := adm_le_one k R hB γ hγ
  have : 1 - γ ≤ trivCurve γ := le_max_left _ _
  rw [abs_le]; constructor <;> linarith

noncomputable def Tint (α R δ : ℝ) : ℝ := ∫ γ in Set.Ioc (0:ℝ) R, γ ^ (α - 2) * min δ γ

lemma Tint_integrable (α R δ : ℝ) (hα0 : 0 < α) (hR : 0 < R) (hδ : 0 < δ) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * min δ γ) (Set.Ioc 0 R) := by
  have hb : IntegrableOn (fun γ : ℝ => γ ^ (α - 1)) (Set.Ioc 0 R) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := α - 1) (by linarith)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at this
  refine Integrable.mono' hb ?_ ?_
  · have : AEMeasurable (fun γ : ℝ => γ ^ (α - 2) * min δ γ) (volume.restrict (Set.Ioc (0:ℝ) R)) :=
      (measurable_id.pow_const _).aemeasurable.mul
        ((measurable_const.min measurable_id).aemeasurable)
    exact this.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
    have hγ' : (0:ℝ) < γ := hγ.1
    have hp : 0 < γ ^ (α - 2) := Real.rpow_pos_of_pos hγ' _
    have h1 : 0 ≤ min δ γ := le_min hδ.le hγ'.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le h1)]
    have : γ ^ (α - 1) = γ ^ (α - 2) * γ := by
      rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hγ', Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le

lemma Tint_nonneg (α R δ : ℝ) (hδ : 0 < δ) : 0 ≤ Tint α R δ := by
  unfold Tint
  refine setIntegral_nonneg measurableSet_Ioc (fun γ hγ => ?_)
  have hγ' : (0:ℝ) < γ := hγ.1
  exact mul_nonneg (Real.rpow_pos_of_pos hγ' _).le (le_min hδ.le hγ'.le)

lemma Tint_small (α R ε : ℝ) (hα0 : 0 < α) (hR : 0 < R) (hε : 0 < ε) :
    ∃ δ > 0, Tint α R δ ≤ ε := by
  have hb : IntegrableOn (fun γ : ℝ => γ ^ (α - 1)) (Set.Ioc 0 R) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := α - 1) (by linarith)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at this
  have hlim : Tendsto (fun δ : ℝ => ∫ γ in Set.Ioc (0:ℝ) R, γ ^ (α - 2) * min δ γ) (𝓝[>] 0)
      (𝓝 (∫ γ in Set.Ioc (0:ℝ) R, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun γ => γ ^ (α - 1)) ?_ ?_ hb ?_
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have : AEMeasurable (fun γ : ℝ => γ ^ (α - 2) * min δ γ)
          (volume.restrict (Set.Ioc (0:ℝ) R)) :=
        (measurable_id.pow_const _).aemeasurable.mul
          ((measurable_const.min measurable_id).aemeasurable)
      exact this.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
      have hγ' : (0:ℝ) < γ := hγ.1
      have hp : 0 < γ ^ (α - 2) := Real.rpow_pos_of_pos hγ' _
      have h1 : 0 ≤ min δ γ := le_min (le_of_lt hδ) hγ'.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le h1)]
      have : γ ^ (α - 1) = γ ^ (α - 2) * γ := by
        rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hγ', Real.rpow_one]
      rw [this]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
      have hγ' : (0:ℝ) < γ := hγ.1
      have hc : Continuous (fun δ : ℝ => γ ^ (α - 2) * min δ γ) :=
        continuous_const.mul (continuous_id.min continuous_const)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa [min_eq_left hγ'.le] using this
  have h0 : (∫ γ in Set.Ioc (0:ℝ) R, (0:ℝ)) = 0 := by simp
  rw [h0] at hlim
  have hev : ∀ᶠ δ in 𝓝[>] (0:ℝ), (∫ γ in Set.Ioc (0:ℝ) R, γ ^ (α - 2) * min δ γ) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨δ, h1, h2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, h1.le⟩

lemma I_close (α : ℝ) (hα0 : 0 < α) (h k : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) (hB : E32.Adm k R)
    (δ : ℝ) (hδ : 0 < δ) (hd : ∀ γ : ℝ, 0 ≤ γ → |h γ - k γ| ≤ δ) :
    |Iα α h - Iα α k| ≤ Tint α R δ := by
  have hR := hA.hR
  have e1 : Iα α h - Iα α k = ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (h γ - k γ) := by
    unfold Iα
    rw [← integral_sub (G_int α hα0 h R hA) (G_int α hα0 k R hB)]
    refine setIntegral_congr_fun measurableSet_Ioi (fun γ _ => ?_)
    ring
  have e2 : ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (h γ - k γ) =
      ∫ γ in Set.Ioc (0:ℝ) R, γ ^ (α - 2) * (h γ - k γ) := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
    intro x hx
    simp only [Set.mem_diff, Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hx
    have := hx.2 hx.1
    simp [hA.van x this.le, hB.van x this.le]
  rw [e1, e2]
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioc (0:ℝ) R))
    (f := fun γ : ℝ => γ ^ (α - 2) * (h γ - k γ)) (g := fun γ : ℝ => γ ^ (α - 2) * min δ γ)
    (Tint_integrable α R δ hα0 hR hδ) (by
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun γ hγ => ?_))
      have hγ' : (0:ℝ) < γ := hγ.1
      have hp : 0 < γ ^ (α - 2) := Real.rpow_pos_of_pos hγ' _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (adm_diff h k R hA hB δ γ hγ'.le (hd γ hγ'.le)) hp.le)
  rw [Real.norm_eq_abs] at this
  exact this

lemma log_close (x y m : ℝ) (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  have hy0 : 0 < y := lt_of_lt_of_le hm hy
  have key : ∀ a b : ℝ, m ≤ a → m ≤ b → Real.log a - Real.log b ≤ |a - b| / m := by
    intro a b ha hb
    have ha0 : 0 < a := lt_of_lt_of_le hm ha
    have hb0 : 0 < b := lt_of_lt_of_le hm hb
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : a / b - 1 = (a - b) / b := by field_simp
    rw [h2] at h1
    refine h1.trans ?_
    calc (a - b) / b ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a - b| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hb
  rw [abs_le]
  constructor
  · have := key y x hy hx
    rw [abs_sub_comm] at this
    linarith
  · exact (key x y hx hy)

lemma Q_lb (α : ℝ) (hα0 : 0 < α) (hα : α ≠ 1) (h : ℝ → ℝ) (R : ℝ) (hR1 : 1 ≤ R)
    (hA : E32.Adm h R) : 1 / R ≤ Qalpha α h := by
  have hR := hA.hR
  have hc : (0:ℝ) < 1 / R := by positivity
  have hc1 : 1 / R ≤ 1 := by rw [div_le_one hR]; exact hR1
  obtain ⟨iK, vK⟩ := Kint α (1 / R) hα0 hc
  rw [if_neg hα] at vK
  have hI0 := I_nonneg α h R hA
  have hIK : Iα α h ≤ ((1 / R) ^ (1 - α) - 1) / (α * (α - 1)) := by
    rw [← vK]
    unfold Iα
    refine setIntegral_mono_on (G_int α hα0 h R hA) iK measurableSet_Ioi (fun γ hγ => ?_)
    have hγ' : (0:ℝ) < γ := hγ
    exact mul_le_mul_of_nonneg_left (by linarith [adm_up h R hA γ hγ'.le])
      (Real.rpow_pos_of_pos hγ' _).le
  unfold Qalpha
  change 1 / R ≤ 1 + α * (α - 1) * Iα α h
  rcases lt_or_gt_of_ne hα with h1 | h1
  · have hneg : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
    have := mul_le_mul_of_nonpos_left hIK hneg.le
    rw [mul_div_cancel₀ _ hneg.ne] at this
    have hp : 1 / R ≤ (1 / R) ^ (1 - α) := by
      calc 1 / R = (1 / R) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / R) ^ (1 - α) :=
          Real.rpow_le_rpow_of_exponent_ge hc hc1 (by linarith)
    linarith
  · have hpos : 0 < α * (α - 1) := mul_pos hα0 (by linarith)
    nlinarith

lemma D_close (α : ℝ) (hα0 : 0 < α) (R : ℝ) (hR1 : 1 ≤ R) (X Y : CPair) (hX : X.InLR R)
    (hY : Y.InLR R) (δ : ℝ) (hδ : 0 < δ) (hd : UnifClose X.curve Y.curve δ) :
    |htRenyi α X.toPair - htRenyi α Y.toPair| ≤ ((α + 1) * R / Real.log 2) * Tint α R δ := by
  have hA := adm_of_InLR R hR1 X hX
  have hB := adm_of_InLR R hR1 Y hY
  have hI := I_close α hα0 X.curve Y.curve R hA hB δ hδ hd
  have hT := Tint_nonneg α R δ hδ
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR0 : 0 < R := by linarith
  have hcX : X.toPair.hockey = X.curve := funext (hockey_toPair X)
  have hcY : Y.toPair.hockey = Y.curve := funext (hockey_toPair Y)
  by_cases hα : α = 1
  · subst hα
    unfold htRenyi
    simp only [if_true]
    rw [hcX, hcY, Jfun_eq, Jfun_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.log 2)]
    calc 1 / Real.log 2 * |Iα 1 X.curve - Iα 1 Y.curve| ≤ 1 / Real.log 2 * Tint 1 R δ :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ ≤ ((1 + 1) * R / Real.log 2) * Tint 1 R δ := by
          apply mul_le_mul_of_nonneg_right _ hT
          rw [div_le_div_iff_of_pos_right hl2]; linarith
  · have hQX := Q_lb α hα0 hα X.curve R hR1 hA
    have hQY := Q_lb α hα0 hα Y.curve R hR1 hB
    have hm : 0 < 1 / R := by positivity
    have hlc := log_close _ _ _ hm hQX hQY
    unfold htRenyi
    simp only [if_neg hα]
    rw [hcX, hcY]
    have e1 : Qalpha α X.curve - Qalpha α Y.curve = α * (α - 1) * (Iα α X.curve - Iα α Y.curve) := by
      unfold Qalpha Iα; ring
    rw [e1, abs_mul] at hlc
    have hαm : 0 < |α - 1| := abs_pos.2 (sub_ne_zero.2 hα)
    have e2 : Real.logb 2 (Qalpha α X.curve) / (α - 1) - Real.logb 2 (Qalpha α Y.curve) / (α - 1)
        = (Real.log (Qalpha α X.curve) - Real.log (Qalpha α Y.curve)) / Real.log 2 / (α - 1) := by
      unfold Real.logb; ring
    rw [e2, abs_div, abs_div, abs_of_pos hl2]
    have hα' : |α * (α - 1)| = α * |α - 1| := by rw [abs_mul, abs_of_pos hα0]
    rw [hα'] at hlc
    rw [div_div, div_le_iff₀ (by positivity)]
    have hh : α * |α - 1| * |Iα α X.curve - Iα α Y.curve| / (1 / R) ≤ α * |α - 1| * Tint α R δ / (1 / R) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI (by positivity)) hm.le
    have hh2 : α * |α - 1| * Tint α R δ / (1 / R) = α * R * |α - 1| * Tint α R δ := by
      field_simp
    have hfin : α * R * Tint α R δ ≤ (α + 1) * R * Tint α R δ := by
      apply mul_le_mul_of_nonneg_right _ hT
      nlinarith
    calc |Real.log (Qalpha α X.curve) - Real.log (Qalpha α Y.curve)|
        ≤ α * |α - 1| * |Iα α X.curve - Iα α Y.curve| / (1 / R) := hlc
      _ ≤ α * R * |α - 1| * Tint α R δ := hh.trans hh2.le
      _ = (α * R * Tint α R δ) * |α - 1| := by ring
      _ ≤ ((α + 1) * R * Tint α R δ) * |α - 1| := mul_le_mul_of_nonneg_right hfin hαm.le
      _ = (α + 1) * R / Real.log 2 * Tint α R δ * (Real.log 2 * |α - 1|) := by
          field_simp

lemma lorenzCont_ht (α : ℝ) (hα0 : 0 < α) : LorenzCont (restr (htRenyi α)) := by
  intro R hR1 ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR0 : 0 < R := by linarith
  have hK : 0 < (α + 1) * R / Real.log 2 := by positivity
  obtain ⟨δ, hδ, hT⟩ := Tint_small α R (ε / ((α + 1) * R / Real.log 2)) hα0 hR0 (by positivity)
  refine ⟨δ, hδ, fun X Y hX hY hd => ?_⟩
  have := D_close α hα0 R hR1 X Y hX hY δ hδ hd
  refine this.trans ?_
  calc (α + 1) * R / Real.log 2 * Tint α R δ
      ≤ (α + 1) * R / Real.log 2 * (ε / ((α + 1) * R / Real.log 2)) :=
        mul_le_mul_of_nonneg_left hT hK.le
    _ = ε := by field_simp

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma adm_mono (h : ℝ → ℝ) (R R' : ℝ) (hA : E32.Adm h R) (hRR : R ≤ R') : E32.Adm h R' :=
  ⟨by linarith [hA.hR], hA.h0, hA.anti, hA.conv, hA.lip, fun s hs => hA.van s (hRR.trans hs)⟩

lemma adm_of_Q1 (A : Pair) (hA : A.IsQ) : ∃ R : ℝ, 1 ≤ R ∧ E32.Adm A.hockey R := by
  obtain ⟨R, hR⟩ := adm_of_Q A hA
  exact ⟨max R 1, le_max_right _ _, adm_mono _ R _ hR (le_max_left _ _)⟩

lemma I_le (α : ℝ) (hα0 : 0 < α) (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) :
    Iα α h ≤ ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (trivCurve (1 / R * γ) - trivCurve γ) := by
  have hR := hA.hR
  have hc : (0:ℝ) < 1 / R := by positivity
  unfold Iα
  refine setIntegral_mono_on (G_int α hα0 h R hA) (Kint α (1 / R) hα0 hc).1 measurableSet_Ioi
    (fun γ hγ => ?_)
  have hγ' : (0:ℝ) < γ := hγ
  exact mul_le_mul_of_nonneg_left (by linarith [adm_up h R hA γ hγ'.le])
    (Real.rpow_pos_of_pos hγ' _).le

lemma D_bounds (α : ℝ) (hα0 : 0 < α) (P : Pair) (R : ℝ) (hR1 : 1 ≤ R) (hA : E32.Adm P.hockey R) :
    0 ≤ htRenyi α P ∧ htRenyi α P ≤ Real.logb 2 R := by
  have hR := hA.hR
  have hc : (0:ℝ) < 1 / R := by positivity
  have hI0 := I_nonneg α P.hockey R hA
  have hIK := I_le α hα0 P.hockey R hA
  obtain ⟨_, vK⟩ := Kint α (1 / R) hα0 hc
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hα : α = 1
  · subst hα
    rw [if_pos rfl] at vK
    rw [vK] at hIK
    have e : -Real.log (1 / R) = Real.log R := by rw [one_div, Real.log_inv]; ring
    rw [e] at hIK
    unfold htRenyi
    simp only [if_true]
    rw [Jfun_eq]
    refine ⟨by positivity, ?_⟩
    unfold Real.logb
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hIK hl2.le
  · rw [if_neg hα] at vK
    rw [vK] at hIK
    set q : ℝ := (1 / R) ^ (1 - α) with hq
    have hq0 : 0 < q := Real.rpow_pos_of_pos hc _
    have hlq : Real.logb 2 q = (α - 1) * Real.logb 2 R := by
      rw [hq, Real.logb_rpow_eq_mul_logb_of_pos hc, one_div, Real.logb_inv]; ring
    have e1 : Qalpha α P.hockey = 1 + α * (α - 1) * Iα α P.hockey := rfl
    unfold htRenyi
    simp only [if_neg hα]
    rcases lt_or_gt_of_ne hα with h1 | h1
    · have hneg : α * (α - 1) < 0 := mul_neg_of_pos_of_neg hα0 (by linarith)
      have hb := mul_le_mul_of_nonpos_left hIK hneg.le
      rw [mul_div_cancel₀ _ hneg.ne] at hb
      have hQ1 : Qalpha α P.hockey ≤ 1 := by rw [e1]; nlinarith
      have hQ2 : q ≤ Qalpha α P.hockey := by rw [e1]; linarith
      have hQ0 : 0 < Qalpha α P.hockey := lt_of_lt_of_le hq0 hQ2
      refine ⟨div_nonneg_of_nonpos (Real.logb_nonpos one_lt_two hQ0.le hQ1) (by linarith), ?_⟩
      rw [div_le_iff_of_neg (by linarith)]
      have := Real.logb_le_logb_of_le one_lt_two hq0 hQ2
      rw [hlq] at this; linarith
    · have hpos : 0 < α * (α - 1) := mul_pos hα0 (by linarith)
      have hb := mul_le_mul_of_nonneg_left hIK hpos.le
      rw [mul_div_cancel₀ _ hpos.ne'] at hb
      have hQ1 : 1 ≤ Qalpha α P.hockey := by rw [e1]; nlinarith
      have hQ2 : Qalpha α P.hockey ≤ q := by rw [e1]; linarith
      have hQ0 : 0 < Qalpha α P.hockey := by linarith
      refine ⟨div_nonneg (Real.logb_nonneg one_lt_two hQ1) (by linarith), ?_⟩
      rw [div_le_iff₀ (by linarith)]
      have := Real.logb_le_logb_of_le one_lt_two hQ0 hQ2
      rw [hlq] at this; linarith

lemma meas_I (h : ℝ → ℝ) (R : ℝ) (hA : E32.Adm h R) : Measurable (fun α : ℝ => Iα α h) := by
  set ht : ℝ → ℝ := fun γ => h (max γ 0) with hht
  have hm : Measurable ht := by
    refine Antitone.measurable (fun a b hab => ?_)
    exact hA.anti (Set.mem_Ici.2 (le_max_right a 0)) (Set.mem_Ici.2 (le_max_right b 0))
      (max_le_max hab le_rfl)
  have e : ∀ α : ℝ, Iα α h = ∫ γ in Set.Ioi (0:ℝ), γ ^ (α - 2) * (ht γ - trivCurve γ) := by
    intro α
    unfold Iα
    refine setIntegral_congr_fun measurableSet_Ioi (fun γ hγ => ?_)
    have hγ' : (0:ℝ) < γ := hγ
    simp only [hht, max_eq_left hγ'.le]
  simp only [e]
  have hf : Measurable (fun p : ℝ × ℝ => p.2 ^ (p.1 - 2) * (ht p.2 - trivCurve p.2)) := by
    refine (measurable_snd.pow (measurable_fst.sub_const 2)).mul ?_
    refine (hm.comp measurable_snd).sub ?_
    exact (show Continuous trivCurve by unfold trivCurve; fun_prop).measurable.comp measurable_snd
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioi (0:ℝ)))).measurable

lemma meas_ht (P : Pair) (R : ℝ) (hA : E32.Adm P.hockey R) :
    Measurable (fun α : ℝ => htRenyi α P) := by
  have hI := meas_I P.hockey R hA
  have hQ : Measurable (fun α : ℝ => Qalpha α P.hockey) := by
    have : (fun α : ℝ => Qalpha α P.hockey) = fun α => 1 + α * (α - 1) * Iα α P.hockey := rfl
    rw [this]
    exact measurable_const.add ((measurable_id.mul (measurable_id.sub_const 1)).mul hI)
  unfold htRenyi
  refine Measurable.ite (measurableSet_singleton (1:ℝ)) measurable_const ?_
  unfold Real.logb
  exact ((Real.measurable_log.comp hQ).div_const _).div (measurable_id.sub_const 1)

lemma ae_pos (π : Measure ℝ) (hπ : IsProbOnPos π) : ∀ᵐ α ∂π, 0 < α := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 < a} = Set.Iic 0 := by ext a; simp
  rw [this]; exact hπ.2

lemma ht_integrable (π : Measure ℝ) (hπ : IsProbOnPos π) (P : Pair) (R : ℝ) (hR1 : 1 ≤ R)
    (hA : E32.Adm P.hockey R) : Integrable (fun α : ℝ => htRenyi α P) π := by
  haveI := hπ.1
  refine Integrable.of_bound (meas_ht P R hA).aestronglyMeasurable (Real.logb 2 R) ?_
  filter_upwards [ae_pos π hπ] with α hα
  obtain ⟨h1, h2⟩ := D_bounds α hα P R hR1 hA
  rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma mix_integrable (π : Measure ℝ) (hπ : IsProbOnPos π) (A : Pair) (hA : A.IsQ) :
    Integrable (fun α : ℝ => htRenyi α A) π := by
  obtain ⟨R, hR1, hR⟩ := adm_of_Q1 A hA
  exact ht_integrable π hπ A R hR1 hR

lemma mix_unit (π : Measure ℝ) : htRenyiMix π unitPair = 0 := by
  unfold htRenyiMix
  simp [htRenyi_unit]

lemma mix_mono (π : Measure ℝ) (hπ : IsProbOnPos π) (A B : Pair) (hA : A.IsQ) (hB : B.IsQ)
    (Z : CPair) (hZ : Z.IsFin) (h : LorenzGE (A.tensor Z.toPair) (B.tensor Z.toPair)) :
    htRenyiMix π B ≤ htRenyiMix π A := by
  unfold htRenyiMix
  refine integral_mono_ae (mix_integrable π hπ B hB) (mix_integrable π hπ A hA) ?_
  filter_upwards [ae_pos π hπ] with α hα
  exact cat_mono α hα A B hA hB Z hZ h

lemma inLR_unif (d : ℕ) (p : Fin d → ℝ) (hp : IsProb p) :
    (⟨d, p, unif d⟩ : CPair).InLR (d : ℝ) := by
  have hF := unif_fin d p hp
  refine ⟨hF.1, hF.2.1, fun i => ?_⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exact i.elim0
    · exact h
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : p i ≤ 1 := by
    rw [← hp.2]
    exact Finset.single_le_sum (f := fun j => p j) (fun j _ => hp.1 j) (Finset.mem_univ i)
  show p i ≤ (d : ℝ) * unif d i
  unfold unif
  rw [mul_one_div_cancel hdpos.ne']
  exact h1

lemma assoc_mix (π : Measure ℝ) (hπ : IsProbOnPos π) (d : ℕ) (p : Fin d → ℝ) (hp : IsProb p) :
    assocEntropy (restr (htRenyiMix π)) d p = ∫ α, renyiEntropy α p ∂π := by
  haveI := hπ.1
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; have := hp.2; simp at this
    · exact h
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hint : Integrable (fun α : ℝ => htRenyi α (⟨d, p, unif d⟩ : CPair).toPair) π := by
    have hA := adm_of_InLR (d : ℝ) hd1 _ (inLR_unif d p hp)
    have hc : (⟨d, p, unif d⟩ : CPair).toPair.hockey = (⟨d, p, unif d⟩ : CPair).curve :=
      funext (hockey_toPair _)
    refine ht_integrable π hπ _ (d : ℝ) hd1 ?_
    rw [hc]; exact hA
  have hae : ∀ᵐ α ∂π, renyiEntropy α p =
      Real.logb 2 d - htRenyi α (⟨d, p, unif d⟩ : CPair).toPair := by
    filter_upwards [ae_pos π hπ] with α hα
    have := assoc_eq α hα d p hp
    unfold assocEntropy restr at this
    rw [← this]
  rw [integral_congr_ae hae, integral_sub (integrable_const _) hint]
  unfold assocEntropy restr htRenyiMix
  simp

lemma mix_expansible (π : Measure ℝ) (hπ : IsProbOnPos π) : Expansible (restr (htRenyiMix π)) := by
  intro d m p hp
  rw [assoc_mix π hπ _ _ (isProb_append d m p hp), assoc_mix π hπ d p hp]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos π hπ] with α hα
  exact renyiEntropy_append α hα d m p

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma Tint_mono (α R δ δ' : ℝ) (hα0 : 0 < α) (hR : 0 < R) (hδ : 0 < δ) (hδδ : δ ≤ δ') :
    Tint α R δ ≤ Tint α R δ' := by
  unfold Tint
  refine setIntegral_mono_on (Tint_integrable α R δ hα0 hR hδ)
    (Tint_integrable α R δ' hα0 hR (lt_of_lt_of_le hδ hδδ)) measurableSet_Ioc (fun γ hγ => ?_)
  have hγ' : (0:ℝ) < γ := hγ.1
  exact mul_le_mul_of_nonneg_left (min_le_min hδδ le_rfl) (Real.rpow_pos_of_pos hγ' _).le

lemma Tint_expo (α a b R δ : ℝ) (ha : 0 < a) (haα : a ≤ α) (hαb : α ≤ b) (hR : 0 < R)
    (hδ : 0 < δ) : Tint α R δ ≤ Tint a R δ + Tint b R δ := by
  have hα0 : 0 < α := lt_of_lt_of_le ha haα
  have hb0 : 0 < b := lt_of_lt_of_le hα0 hαb
  unfold Tint
  rw [← integral_add (Tint_integrable a R δ ha hR hδ) (Tint_integrable b R δ hb0 hR hδ)]
  refine setIntegral_mono_on (Tint_integrable α R δ hα0 hR hδ)
    ((Tint_integrable a R δ ha hR hδ).add (Tint_integrable b R δ hb0 hR hδ))
    measurableSet_Ioc (fun γ hγ => ?_)
  have hγ' : (0:ℝ) < γ := hγ.1
  have hm : 0 ≤ min δ γ := le_min hδ.le hγ'.le
  have pa : 0 ≤ γ ^ (a - 2) := (Real.rpow_pos_of_pos hγ' _).le
  have pb : 0 ≤ γ ^ (b - 2) := (Real.rpow_pos_of_pos hγ' _).le
  have : γ ^ (α - 2) ≤ γ ^ (a - 2) + γ ^ (b - 2) := by
    rcases le_total γ 1 with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_ge hγ' h1 (show a - 2 ≤ α - 2 by linarith)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le h1 (show α - 2 ≤ b - 2 by linarith)
      linarith
  show γ ^ (α - 2) * min δ γ ≤ γ ^ (a - 2) * min δ γ + γ ^ (b - 2) * min δ γ
  nlinarith

lemma exhaust (π : Measure ℝ) (hπ : IsProbOnPos π) (η : ℝ) (hη : 0 < η) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ π.real (Set.Icc a b)ᶜ ≤ η := by
  haveI := hπ.1
  set s : ℕ → Set ℝ := fun n => Set.Icc (1 / ((n:ℝ) + 1)) ((n:ℝ) + 1) with hs
  have hmono : Monotone s := by
    intro m n hmn
    have h1 : (m : ℝ) ≤ n := by exact_mod_cast hmn
    refine Set.Icc_subset_Icc ?_ (by linarith)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hIoi : π (Set.Ioi 0) = 1 := by
    have : Set.Ioi (0:ℝ) = (Set.Iic 0)ᶜ := by ext x; simp
    rw [this, prob_compl_eq_one_sub measurableSet_Iic, hπ.2]; simp
  have hun : π (⋃ n, s n) = 1 := by
    apply le_antisymm prob_le_one
    rw [← hIoi]
    refine measure_mono (fun x hx => ?_)
    have hx' : (0:ℝ) < x := hx
    obtain ⟨n, hn⟩ := exists_nat_ge (max x (1 / x))
    refine Set.mem_iUnion.2 ⟨n, ?_, ?_⟩
    · have h2 : 1 / x ≤ n := (le_max_right _ _).trans hn
      have : 1 / ((n:ℝ) + 1) ≤ x := by
        rw [div_le_iff₀ (by positivity)]
        have : 1 ≤ x * n := by
          have := mul_le_mul_of_nonneg_left h2 hx'.le
          rwa [mul_one_div_cancel hx'.ne'] at this
        nlinarith
      exact this
    · have := (le_max_left x (1 / x)).trans hn
      linarith
  have hT := tendsto_measure_iUnion_atTop (μ := π) hmono
  rw [hun] at hT
  have hT2 : Tendsto (fun n => π.real (s n)) atTop (𝓝 1) := by
    have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hT
    simpa [Measure.real, Function.comp_def] using this
  obtain ⟨n, hn⟩ := (hT2.eventually (lt_mem_nhds (show 1 - η < 1 by linarith))).exists
  refine ⟨1 / ((n:ℝ) + 1), (n:ℝ) + 1, by positivity, by positivity, ?_⟩
  have := measureReal_compl (μ := π) (measurableSet_Icc (a := 1 / ((n:ℝ) + 1)) (b := (n:ℝ) + 1))
  rw [this]
  simp only [hs] at hn
  have h1 : π.real Set.univ = 1 := by simp
  rw [h1]; linarith

end E35
end CatalyticLorenzRE

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

namespace CatalyticLorenzRE
namespace E35

lemma adm_toPair (R : ℝ) (hR1 : 1 ≤ R) (X : CPair) (hX : X.InLR R) : E32.Adm X.toPair.hockey R := by
  have hc : X.toPair.hockey = X.curve := funext (hockey_toPair X)
  rw [hc]; exact adm_of_InLR R hR1 X hX

lemma mix_lorenzCont (π : Measure ℝ) (hπ : IsProbOnPos π) : LorenzCont (restr (htRenyiMix π)) := by
  intro R hR1 ε hε
  haveI := hπ.1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hR0 : 0 < R := by linarith
  set B : ℝ := Real.logb 2 R with hB
  have hB0 : 0 ≤ B := Real.logb_nonneg one_lt_two hR1
  obtain ⟨a, b, ha, hb, hab⟩ := exhaust π hπ (ε / (4 * (B + 1))) (by positivity)
  set K : ℝ := (b + 1) * R / Real.log 2 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨δ1, hδ1, hT1⟩ := Tint_small a R (ε / (4 * K)) ha hR0 (by positivity)
  obtain ⟨δ2, hδ2, hT2⟩ := Tint_small b R (ε / (4 * K)) hb hR0 (by positivity)
  set δ : ℝ := min δ1 δ2 with hδ
  have hδ0 : 0 < δ := lt_min hδ1 hδ2
  have hTa : Tint a R δ ≤ ε / (4 * K) :=
    (Tint_mono a R δ δ1 ha hR0 hδ0 (min_le_left _ _)).trans hT1
  have hTb : Tint b R δ ≤ ε / (4 * K) :=
    (Tint_mono b R δ δ2 hb hR0 hδ0 (min_le_right _ _)).trans hT2
  refine ⟨δ, hδ0, fun X Y hX hY hd => ?_⟩
  have hAX := adm_toPair R hR1 X hX
  have hAY := adm_toPair R hR1 Y hY
  have fX := ht_integrable π hπ X.toPair R hR1 hAX
  have fY := ht_integrable π hπ Y.toPair R hR1 hAY
  unfold restr htRenyiMix
  rw [← integral_sub fX fY]
  set G : ℝ → ℝ := fun α => K * (Tint a R δ + Tint b R δ) +
    (Set.Icc a b)ᶜ.indicator (fun _ => B) α with hG
  have hGi : Integrable G π :=
    (integrable_const _).add ((integrable_const B).indicator measurableSet_Icc.compl)
  have hTa0 := Tint_nonneg a R δ hδ0
  have hTb0 := Tint_nonneg b R δ hδ0
  have hbound := norm_integral_le_of_norm_le hGi (μ := π)
    (f := fun α => htRenyi α X.toPair - htRenyi α Y.toPair) (by
      filter_upwards [ae_pos π hπ] with α hα
      by_cases hmem : α ∈ Set.Icc a b
      · have h1 := D_close α hα R hR1 X Y hX hY δ hδ0 hd
        have h2 := Tint_expo α a b R δ ha hmem.1 hmem.2 hR0 hδ0
        have h3 : (α + 1) * R / Real.log 2 ≤ K := by
          rw [hK]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hmem.2])
            hR0.le) hl2.le
        have h4 := Tint_nonneg α R δ hδ0
        rw [Real.norm_eq_abs]
        have : G α = K * (Tint a R δ + Tint b R δ) := by
          simp [hG, hmem]
        rw [this]
        calc |htRenyi α X.toPair - htRenyi α Y.toPair|
            ≤ (α + 1) * R / Real.log 2 * Tint α R δ := h1
          _ ≤ K * Tint α R δ := mul_le_mul_of_nonneg_right h3 h4
          _ ≤ K * (Tint a R δ + Tint b R δ) := mul_le_mul_of_nonneg_left h2 hK0.le
      · have hX' := D_bounds α hα X.toPair R hR1 hAX
        have hY' := D_bounds α hα Y.toPair R hR1 hAY
        rw [Real.norm_eq_abs]
        have : G α = K * (Tint a R δ + Tint b R δ) + B := by
          simp [hG, hmem]
        rw [this, abs_le]
        have : 0 ≤ K * (Tint a R δ + Tint b R δ) := by positivity
        constructor <;> linarith [hX'.1, hX'.2, hY'.1, hY'.2])
  rw [Real.norm_eq_abs] at hbound
  refine hbound.trans ?_
  have hint : ∫ α, G α ∂π = K * (Tint a R δ + Tint b R δ) + B * π.real (Set.Icc a b)ᶜ := by
    simp only [hG]
    rw [integral_add (integrable_const _) ((integrable_const B).indicator measurableSet_Icc.compl),
      integral_const, integral_indicator_const _ measurableSet_Icc.compl]
    simp [smul_eq_mul, mul_comm]
  rw [hint]
  have e1 : K * Tint a R δ ≤ ε / 4 := by
    calc K * Tint a R δ ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left hTa hK0.le
      _ = ε / 4 := by field_simp
  have e2 : K * Tint b R δ ≤ ε / 4 := by
    calc K * Tint b R δ ≤ K * (ε / (4 * K)) := mul_le_mul_of_nonneg_left hTb hK0.le
      _ = ε / 4 := by field_simp
  have e3 : B * π.real (Set.Icc a b)ᶜ ≤ ε / 4 := by
    calc B * π.real (Set.Icc a b)ᶜ ≤ B * (ε / (4 * (B + 1))) :=
          mul_le_mul_of_nonneg_left hab hB0
      _ ≤ (B + 1) * (ε / (4 * (B + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  nlinarith

end E35
end CatalyticLorenzRE

open CatalyticLorenzRE Matrix MeasureTheory


section AC3p2
open MeasureTheory
namespace CatalyticLorenzRE
namespace AC3

noncomputable def FF (x y : ℝ) : ℝ := Real.logb 2 (((2:ℝ) ^ x + (2:ℝ) ^ y) / 2)

lemma FF_mono {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') : FF x y ≤ FF x' y' := by
  unfold FF
  have h1 : (0:ℝ) < (2:ℝ) ^ x := Real.rpow_pos_of_pos two_pos _
  have h2 : (0:ℝ) < (2:ℝ) ^ y := Real.rpow_pos_of_pos two_pos _
  apply Real.logb_le_logb_of_le one_lt_two (by positivity)
  have a1 := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1:ℝ) ≤ 2) hx
  have a2 := Real.rpow_le_rpow_of_exponent_le (one_le_two : (1:ℝ) ≤ 2) hy
  linarith

lemma FF_shift (x y c : ℝ) : FF (x + c) (y + c) = FF x y + c := by
  unfold FF
  rw [Real.rpow_add two_pos, Real.rpow_add two_pos]
  have h1 : (0:ℝ) < (2:ℝ) ^ x := Real.rpow_pos_of_pos two_pos _
  have h2 : (0:ℝ) < (2:ℝ) ^ y := Real.rpow_pos_of_pos two_pos _
  have h3 : (0:ℝ) < (2:ℝ) ^ c := Real.rpow_pos_of_pos two_pos _
  have : ((2:ℝ) ^ x * (2:ℝ) ^ c + (2:ℝ) ^ y * (2:ℝ) ^ c) / 2 =
      (((2:ℝ) ^ x + (2:ℝ) ^ y) / 2) * (2:ℝ) ^ c := by ring
  rw [this, Real.logb_mul (by positivity) h3.ne', Real.logb_rpow two_pos (by norm_num)]

lemma FF_lip {x y x' y' c : ℝ} (hx : x' ≤ x + c) (hy : y' ≤ y + c) :
    FF x' y' ≤ FF x y + c := by
  have := FF_mono hx hy
  rw [FF_shift] at this
  exact this

lemma Dstar_eq (X : CPair) : Dstar X = FF (renyiCl 1 X) (renyiCl 2 X) := rfl

open E35 in
lemma int_curve (α : ℝ) (hα0 : 0 < α) (X : CPair) (hX : X.IsFin) :
    IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * (X.toPair.hockey γ - trivCurve γ)) (Set.Ioi 0) := by
  have hT : ∀ x ∈ (Finset.univ : Finset (Fin X.n)),
      IntegrableOn (fun γ : ℝ => γ ^ (α - 2) * tm X x γ) (Set.Ioi 0) :=
    fun x _ => tm_int2 α hα0 X hX x
  have iT : IntegrableOn (fun γ : ℝ => ∑ x, γ ^ (α - 2) * tm X x γ) (Set.Ioi 0) :=
    integrable_finset_sum _ hT
  refine IntegrableOn.congr_fun iT (fun γ hγ => ?_) measurableSet_Ioi
  rw [hockey_toPair, curve_sub X hX γ (le_of_lt hγ), Finset.mul_sum]

open E35 in
lemma renyi_mono_curve (α : ℝ) (hα0 : 0 < α) (X Y : CPair) (hX : X.IsFin) (hY : Y.IsFin)
    (h : ∀ γ : ℝ, 0 ≤ γ → Y.curve γ ≤ X.curve γ) : renyiCl α Y ≤ renyiCl α X := by
  rw [← htRenyi_cl α hα0 X hX, ← htRenyi_cl α hα0 Y hY]
  refine D_mono α hα0 X.toPair Y.toPair (int_curve α hα0 X hX) (int_curve α hα0 Y hY)
    (fun γ hγ => ?_) (fun hα => ?_)
  · rw [hockey_toPair, hockey_toPair]; exact h γ hγ
  · have e : ∀ Z : CPair, Z.IsFin → Qalpha α Z.toPair.hockey = Sα α Z := by
      intro Z hZ
      have : Z.toPair.hockey = Z.curve := funext (hockey_toPair Z)
      rw [this, Q_curve α hα hα0 Z hZ, term_eq α hα0 Z hZ]
    rw [e X hX, e Y hY]
    exact ⟨S_pos α hα0 X hX, S_pos α hα0 Y hY⟩

lemma dstar_mono_curve (X Y : CPair) (hX : X.IsFin) (hY : Y.IsFin)
    (h : ∀ γ : ℝ, 0 ≤ γ → Y.curve γ ≤ X.curve γ) : Dstar Y ≤ Dstar X := by
  rw [Dstar_eq, Dstar_eq]
  exact FF_mono (renyi_mono_curve 1 one_pos X Y hX hY h) (renyi_mono_curve 2 two_pos X Y hX hY h)

lemma part_lorenz : ClassLorenzMono Dstar := by
  intro X Y hX hY h
  refine dstar_mono_curve X Y hX hY (fun γ hγ => ?_)
  have := E35.hockey_le_of_lorenz _ _ (E35.toPair_state X hX) (E35.toPair_state Y hY) h γ hγ
  rwa [E35.hockey_toPair, E35.hockey_toPair] at this

lemma curve_relmaj (X Y : CPair) (h : ClassRelMaj X Y) (γ : ℝ) : Y.curve γ ≤ X.curve γ := by
  obtain ⟨M, hM0, hM1, hp, hq⟩ := h
  unfold CPair.curve
  have key : ∀ y : Fin Y.n, max (Y.p y - γ * Y.q y) 0 ≤
      ∑ x, M y x * max (X.p x - γ * X.q x) 0 := by
    intro y
    have e1 : Y.p y = ∑ x, M y x * X.p x := by rw [← hp]; rfl
    have e2 : Y.q y = ∑ x, M y x * X.q x := by rw [← hq]; rfl
    have hnn : 0 ≤ ∑ x, M y x * max (X.p x - γ * X.q x) 0 :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (hM0 y x) (le_max_right _ _))
    refine max_le ?_ hnn
    have : Y.p y - γ * Y.q y = ∑ x, M y x * (X.p x - γ * X.q x) := by
      rw [e1, e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    rw [this]
    exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hM0 y x))
  calc ∑ y, max (Y.p y - γ * Y.q y) 0 ≤ ∑ y, ∑ x, M y x * max (X.p x - γ * X.q x) 0 :=
        Finset.sum_le_sum (fun y _ => key y)
    _ = ∑ x, (∑ y, M y x) * max (X.p x - γ * X.q x) 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_mul])
    _ = ∑ x, max (X.p x - γ * X.q x) 0 := by
        exact Finset.sum_congr rfl (fun x _ => by rw [hM1 x, one_mul])

lemma isFin_relmaj (X Y : CPair) (hX : X.IsFin) (h : ClassRelMaj X Y) : Y.IsFin := by
  obtain ⟨M, hM0, hM1, hp, hq⟩ := h
  have ep : ∀ y, Y.p y = ∑ x, M y x * X.p x := fun y => by rw [← hp]; rfl
  have eq' : ∀ y, Y.q y = ∑ x, M y x * X.q x := fun y => by rw [← hq]; rfl
  have sum1 : ∀ v : Fin X.n → ℝ, ∑ x, v x = 1 → ∑ y, ∑ x, M y x * v x = 1 := by
    intro v hv
    rw [Finset.sum_comm]
    calc ∑ x, ∑ y, M y x * v x = ∑ x, (∑ y, M y x) * v x :=
          Finset.sum_congr rfl (fun x _ => by rw [Finset.sum_mul])
      _ = 1 := by simpa [hM1] using hv
  refine ⟨⟨fun y => ?_, ?_⟩, ⟨fun y => ?_, ?_⟩, fun y hy => ?_⟩
  · rw [ep]; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hM0 y x) (hX.1.1 x))
  · simp only [ep]; exact sum1 _ hX.1.2
  · rw [eq']; exact Finset.sum_nonneg (fun x _ => mul_nonneg (hM0 y x) (hX.2.1.1 x))
  · simp only [eq']; exact sum1 _ hX.2.1.2
  · rw [ep]
    rw [eq'] at hy
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (hM0 y x) (hX.2.1.1 x))).1 hy
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have := h0 x hx
    rcases mul_eq_zero.1 this with h1 | h1
    · rw [h1, zero_mul]
    · rw [hX.2.2 x h1, mul_zero]

lemma part_rel : ClassRelMajMono Dstar := by
  intro X Y hX h
  exact dstar_mono_curve X Y hX (isFin_relmaj X Y hX h) (fun γ _ => curve_relmaj X Y h γ)

end AC3
end CatalyticLorenzRE
end AC3p2

section AC3p3
open MeasureTheory
namespace CatalyticLorenzRE
namespace AC3

lemma renyi1_def (X : CPair) : renyiCl 1 X = klCl X := by simp [renyiCl]

lemma renyi2_def (X : CPair) :
    renyiCl 2 X = Real.logb 2 (∑ x, if 0 < X.q x then X.p x ^ (2:ℝ) * X.q x ^ (1 - (2:ℝ)) else 0) := by
  unfold renyiCl
  rw [if_neg (by norm_num)]; norm_num

lemma FF_zero : FF 0 0 = 0 := by
  unfold FF; norm_num

lemma part_zero (n : ℕ) (p : Fin n → ℝ) (hp : IsProb p) : Dstar ⟨n, p, p⟩ = 0 := by
  rw [Dstar_eq]
  have h1 : renyiCl 1 ⟨n, p, p⟩ = 0 := by
    rw [renyi1_def]; unfold klCl
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases h : p x = 0
    · simp [h]
    · simp [div_self h]
  have h2 : renyiCl 2 ⟨n, p, p⟩ = 0 := by
    rw [renyi2_def]
    have : ∀ x, (if 0 < p x then p x ^ (2:ℝ) * p x ^ (1 - (2:ℝ)) else 0) = p x := by
      intro x
      by_cases h : 0 < p x
      · rw [if_pos h, ← Real.rpow_add h]; norm_num
      · rw [if_neg h]; exact (le_antisymm (not_lt.1 h) (hp.1 x)).symm
    simp only [this, hp.2]; simp
  rw [h1, h2]; exact FF_zero

lemma part_binary (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    Dstar (CPair.binary t) = -Real.logb 2 t := by
  rw [Dstar_eq]
  have h1 : renyiCl 1 (CPair.binary t) = -Real.logb 2 t := by
    rw [renyi1_def]; unfold klCl CPair.binary
    simp [Fin.sum_univ_two, Real.logb_inv]
  have h2 : renyiCl 2 (CPair.binary t) = -Real.logb 2 t := by
    rw [renyi2_def]; unfold CPair.binary
    simp [Fin.sum_univ_two, ht0]
    rw [show (1:ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, Real.logb_inv]
  rw [h1, h2]
  unfold FF
  have : ((2:ℝ) ^ (-Real.logb 2 t) + (2:ℝ) ^ (-Real.logb 2 t)) / 2 = (2:ℝ) ^ (-Real.logb 2 t) := by ring
  rw [this, Real.logb_rpow two_pos (by norm_num)]

lemma part_cont : LorenzCont Dstar := by
  intro R hR ε hε
  obtain ⟨δ1, hδ1, H1⟩ := E35.lorenzCont_ht 1 one_pos R hR ε hε
  obtain ⟨δ2, hδ2, H2⟩ := E35.lorenzCont_ht 2 two_pos R hR ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun X Y hX hY hd => ?_⟩
  have hXf := E35.isFin_of_InLR R X hX
  have hYf := E35.isFin_of_InLR R Y hY
  have a1 := H1 X Y hX hY (fun γ hγ => (hd γ hγ).trans (min_le_left _ _))
  have a2 := H2 X Y hX hY (fun γ hγ => (hd γ hγ).trans (min_le_right _ _))
  unfold restr at a1 a2
  rw [E35.htRenyi_cl 1 one_pos X hXf, E35.htRenyi_cl 1 one_pos Y hYf] at a1
  rw [E35.htRenyi_cl 2 two_pos X hXf, E35.htRenyi_cl 2 two_pos Y hYf] at a2
  rw [Dstar_eq, Dstar_eq]
  rw [abs_le] at a1 a2 ⊢
  constructor
  · have := FF_lip (x := renyiCl 1 X) (y := renyiCl 2 X) (x' := renyiCl 1 Y) (y' := renyiCl 2 Y)
      (c := ε) (by linarith [a1.1]) (by linarith [a2.1])
    linarith
  · have := FF_lip (x := renyiCl 1 Y) (y := renyiCl 2 Y) (x' := renyiCl 1 X) (y' := renyiCl 2 X)
      (c := ε) (by linarith [a1.2]) (by linarith [a2.2])
    linarith

end AC3
end CatalyticLorenzRE
end AC3p3

section AC3p4
open MeasureTheory
namespace CatalyticLorenzRE
namespace AC3

lemma assoc_dstar (d : ℕ) (p : Fin d → ℝ) (hp : IsProb p) :
    assocEntropy Dstar d p = - FF (-renyiEntropy 1 p) (-renyiEntropy 2 p) := by
  have hf := E35.unif_fin d p hp
  have e : ∀ α : ℝ, 0 < α → renyiCl α ⟨d, p, unif d⟩ = Real.logb 2 d - renyiEntropy α p := by
    intro α hα
    have := E35.assoc_eq α hα d p hp
    unfold assocEntropy restr at this
    rw [E35.htRenyi_cl α hα _ hf] at this
    linarith
  unfold assocEntropy
  rw [Dstar_eq, e 1 one_pos, e 2 two_pos]
  have : FF (Real.logb 2 d - renyiEntropy 1 p) (Real.logb 2 d - renyiEntropy 2 p) =
      FF (-renyiEntropy 1 p) (-renyiEntropy 2 p) + Real.logb 2 d := by
    rw [← FF_shift]; congr 1 <;> ring
  rw [this]; ring

lemma part_exp : Expansible Dstar := by
  intro d m p hp
  rw [assoc_dstar _ _ (E35.isProb_append d m p hp), assoc_dstar d p hp,
    E35.renyiEntropy_append 1 one_pos d m p, E35.renyiEntropy_append 2 two_pos d m p]

lemma isProb_unif (k : ℕ) (hk : 1 ≤ k) : IsProb (unif k) := by
  have : (k : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => ?_, ?_⟩
  · unfold unif; positivity
  · unfold unif; simp; field_simp

lemma part_expU : ExpansibleUnif Dstar := by
  intro k m hk
  exact part_exp k m (unif k) (isProb_unif k hk)

end AC3
end CatalyticLorenzRE
end AC3p4

section AC3p5
open MeasureTheory
namespace CatalyticLorenzRE
namespace AC3

lemma sum_tensor {n m : ℕ} (H : Fin n × Fin m → ℝ) :
    ∑ i : Fin (n * m), H (finProdFinEquiv.symm i) = ∑ a, ∑ b, H (a, b) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm H, Fintype.sum_prod_type]

lemma kl_tensor (X : CPair) (hX : X.IsFin) : klCl (X.tensor X) = 2 * klCl X := by
  unfold klCl CPair.tensor
  simp only
  rw [sum_tensor (fun ab : Fin X.n × Fin X.n => (X.p ab.1 * X.p ab.2) *
    Real.logb 2 ((X.p ab.1 * X.p ab.2) / (X.q ab.1 * X.q ab.2)))]
  have key : ∀ a b : Fin X.n, (X.p a * X.p b) * Real.logb 2 ((X.p a * X.p b) / (X.q a * X.q b)) =
      X.p b * (X.p a * Real.logb 2 (X.p a / X.q a)) + X.p a * (X.p b * Real.logb 2 (X.p b / X.q b)) := by
    intro a b
    by_cases ha : X.p a = 0
    · simp [ha]
    by_cases hb : X.p b = 0
    · simp [hb]
    have ha' : 0 < X.p a := lt_of_le_of_ne (hX.1.1 a) (Ne.symm ha)
    have hb' : 0 < X.p b := lt_of_le_of_ne (hX.1.1 b) (Ne.symm hb)
    have qa : 0 < X.q a := by
      rcases (hX.2.1.1 a).eq_or_lt with h | h
      · exact absurd (hX.2.2 a h.symm) ha
      · exact h
    have qb : 0 < X.q b := by
      rcases (hX.2.1.1 b).eq_or_lt with h | h
      · exact absurd (hX.2.2 b h.symm) hb
      · exact h
    rw [show X.p a * X.p b / (X.q a * X.q b) = (X.p a / X.q a) * (X.p b / X.q b) by
      field_simp, Real.logb_mul (by positivity) (by positivity)]
    ring
  simp only [key, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, hX.1.2, one_mul]
  ring

lemma r2_tensor (X : CPair) (hX : X.IsFin) :
    renyiCl 2 (X.tensor X) = 2 * renyiCl 2 X := by
  rw [renyi2_def, renyi2_def]
  set f : Fin X.n → ℝ := fun x => if 0 < X.q x then X.p x ^ (2:ℝ) * X.q x ^ (1 - (2:ℝ)) else 0 with hf
  have key : ∀ a b : Fin X.n,
      (if 0 < X.q a * X.q b then (X.p a * X.p b) ^ (2:ℝ) * (X.q a * X.q b) ^ (1 - (2:ℝ)) else 0) =
      f a * f b := by
    intro a b
    have qa := hX.2.1.1 a
    have qb := hX.2.1.1 b
    have pa := hX.1.1 a
    have pb := hX.1.1 b
    by_cases ha : 0 < X.q a
    · by_cases hb : 0 < X.q b
      · rw [if_pos (mul_pos ha hb)]
        simp only [hf, if_pos ha, if_pos hb]
        rw [Real.mul_rpow pa pb, Real.mul_rpow qa qb]; ring
      · have : X.q b = 0 := le_antisymm (not_lt.1 hb) qb
        simp [hf, this, hb]
    · have : X.q a = 0 := le_antisymm (not_lt.1 ha) qa
      simp [hf, this, ha]
  have hsum : (∑ i : Fin (X.tensor X).n,
      if 0 < (X.tensor X).q i then (X.tensor X).p i ^ (2:ℝ) * (X.tensor X).q i ^ (1 - (2:ℝ)) else 0)
      = (∑ x, f x) * (∑ x, f x) := by
    unfold CPair.tensor
    simp only
    rw [sum_tensor (fun ab : Fin X.n × Fin X.n =>
      if 0 < X.q ab.1 * X.q ab.2 then (X.p ab.1 * X.p ab.2) ^ (2:ℝ) * (X.q ab.1 * X.q ab.2) ^ (1 - (2:ℝ)) else 0)]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => key a b))
  rw [hsum, ← pow_two]
  unfold Real.logb
  rw [Real.log_pow]; push_cast; ring

lemma final_part (X : CPair) (hX : X.IsFin) :
    Dstar (X.tensor X) - 2 * Dstar X =
          Real.logb 2 (1 + ((2 : ℝ) ^ renyiCl 1 X - (2 : ℝ) ^ renyiCl 2 X) ^ 2 /
            ((2 : ℝ) ^ renyiCl 1 X + (2 : ℝ) ^ renyiCl 2 X) ^ 2) ∧
        (renyiCl 1 X ≠ renyiCl 2 X → 0 < Dstar (X.tensor X) - 2 * Dstar X) := by
  have h1 : renyiCl 1 (X.tensor X) = 2 * renyiCl 1 X := by rw [renyi1_def, renyi1_def, kl_tensor X hX]
  have h2 := r2_tensor X hX
  set a : ℝ := (2:ℝ) ^ renyiCl 1 X with ha
  set b : ℝ := (2:ℝ) ^ renyiCl 2 X with hb
  have apos : 0 < a := Real.rpow_pos_of_pos two_pos _
  have bpos : 0 < b := Real.rpow_pos_of_pos two_pos _
  have hD : Dstar (X.tensor X) = Real.logb 2 ((a ^ 2 + b ^ 2) / 2) := by
    rw [Dstar_eq, h1, h2]; unfold FF
    have e1 : (2:ℝ) ^ (2 * renyiCl 1 X) = a ^ 2 := by
      rw [ha, mul_comm, Real.rpow_mul (by norm_num)]; norm_cast
    have e2 : (2:ℝ) ^ (2 * renyiCl 2 X) = b ^ 2 := by
      rw [hb, mul_comm, Real.rpow_mul (by norm_num)]; norm_cast
    rw [e1, e2]
  have hD2 : 2 * Dstar X = Real.logb 2 (((a + b) / 2) ^ 2) := by
    rw [Dstar_eq]; unfold FF; unfold Real.logb; rw [Real.log_pow]; push_cast; ring
  have hq : 0 < (a + b) ^ 2 := by positivity
  have hratio : (a ^ 2 + b ^ 2) / 2 / (((a + b) / 2) ^ 2) = 1 + (a - b) ^ 2 / (a + b) ^ 2 := by
    field_simp; ring
  have hmain : Dstar (X.tensor X) - 2 * Dstar X = Real.logb 2 (1 + (a - b) ^ 2 / (a + b) ^ 2) := by
    rw [hD, hD2, ← Real.logb_div (by positivity) (by positivity), hratio]
  refine ⟨hmain, fun hne => ?_⟩
  rw [hmain]
  apply Real.logb_pos one_lt_two
  have : a ≠ b := by
    intro h
    apply hne
    have := congrArg (Real.logb 2) h
    rwa [ha, hb, Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at this
  have : 0 < (a - b) ^ 2 / (a + b) ^ 2 := by
    apply div_pos _ hq
    have := sub_ne_zero.2 this
    positivity
  linarith

end AC3
end CatalyticLorenzRE
end AC3p5

open CatalyticLorenzRE

theorem solution :
    ClassRelMajMono Dstar ∧ ClassLorenzMono Dstar ∧
    (∀ (n : ℕ) (p : Fin n → ℝ), IsProb p → Dstar ⟨n, p, p⟩ = 0) ∧
    LorenzCont Dstar ∧
    (∀ t : ℝ, 0 < t → t ≤ 1 → Dstar (CPair.binary t) = -Real.logb 2 t) ∧
    ExpansibleUnif Dstar ∧ Expansible Dstar ∧
    ∀ X : CPair, X.IsFin →
      Dstar (X.tensor X) - 2 * Dstar X =
          Real.logb 2 (1 + ((2 : ℝ) ^ renyiCl 1 X - (2 : ℝ) ^ renyiCl 2 X) ^ 2 /
            ((2 : ℝ) ^ renyiCl 1 X + (2 : ℝ) ^ renyiCl 2 X) ^ 2) ∧
        (renyiCl 1 X ≠ renyiCl 2 X → 0 < Dstar (X.tensor X) - 2 * Dstar X) :=
  ⟨AC3.part_rel, AC3.part_lorenz, AC3.part_zero, AC3.part_cont,
    fun t h0 h1 => AC3.part_binary t h0 h1, AC3.part_expU, AC3.part_exp,
    fun X hX => AC3.final_part X hX⟩
