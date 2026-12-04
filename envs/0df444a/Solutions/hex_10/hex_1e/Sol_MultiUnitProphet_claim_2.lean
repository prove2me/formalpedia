-- Prove2me | solution 1 for MultiUnitProphet.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:11:27.210945+00:00
-- url     : https://prove2.me/submissions/6a7c4c2f-b842-466e-91a9-bdaeb3d81ba3

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Definitions.hex_3c.hex_69.Def_MultiUnitProphet_MinRevenue

open MultiUnitProphet

private theorem level_bounds {a b x y v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (he : x * y * (a - b) + (x + y) * b = v) : 0 ≤ v ∧ v ≤ a + b := by
  have hp := mul_nonneg hx.1 hy.1
  have hpx : x * y ≤ x := by simpa using mul_le_mul_of_nonneg_left hy.2 hx.1
  have hc := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  constructor
  · nlinarith only [he, mul_nonneg ha hp, mul_nonneg hb (show 0 ≤ x + y - x*y by linarith [hy.1])]
  · nlinarith only [he, mul_nonneg ha (show 0 ≤ 1 - x*y by linarith [hx.2]),
      mul_nonneg hb hc]

private theorem diagonal_product {a b d x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (he : x*y*(a-b) + (x+y)*b = d*d*(a-b) + (d+d)*b) : x*y ≤ d*d := by
  let u := Real.sqrt (x*y)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have huu : u*u = x*y := Real.mul_self_sqrt (mul_nonneg hx.1 hy.1)
  have hu1 : u ≤ 1 := by
    have hxy : x*y ≤ x := by simpa using mul_le_mul_of_nonneg_left hy.2 hx.1
    nlinarith only [huu, hxy, hx.2, sq_nonneg (u-1)]
  have ham : u+u ≤ x+y := by
    by_contra! h
    have hpos : 0 < u+u+(x+y) := by linarith [hx.1, hy.1]
    nlinarith only [mul_pos (sub_pos.mpr h) hpos, huu, sq_nonneg (x-y)]
  by_contra! h
  have hdu : d < u := by
    by_contra! hh
    nlinarith only [huu, h, mul_self_le_mul_self hu hh]
  have hfactor : 0 < a*(u+d) + b*(2-u-d) := by
    have hleft := mul_nonneg ha (add_nonneg hu hd.1)
    have hright := mul_pos hb (show 0 < 2-u-d by linarith)
    linarith
  rw [← huu] at he
  nlinarith only [he, mul_pos (sub_pos.mpr hdu) hfactor,
    mul_nonneg hb.le (sub_nonneg.mpr ham)]

private theorem objective_diff {a b c v : ℝ} {r s : ℝ × ℝ}
    (hr : r ∈ minRevFeasible a b c v) (hs : s ∈ minRevFeasible a b c v) :
    b * (minRevObj a b c r - minRevObj a b c s) =
      (b^2 - c*(a-b)) * (r.1*r.2 - s.1*s.2) := by
  unfold minRevObj
  linear_combination (b+c) * (hr.2.2 - hs.2.2)

theorem solution (Q1 Q2 Q3 φ : ℝ) (hQ1 : 0 ≤ Q1) (hQ2 : 0 ≤ Q2) (hQ3 : 0 ≤ Q3)
    (hK : (minRevFeasible Q1 Q2 Q3 φ).Nonempty) :
    (∃ r ∈ minRevFeasible Q1 Q2 Q3 φ,
        IsMaxOn (minRevObj Q1 Q2 Q3) (minRevFeasible Q1 Q2 Q3 φ) r ∧
        (r.1 = r.2 ∨ r.1 = 0 ∨ r.1 = 1 ∨ r.2 = 0 ∨ r.2 = 1)) ∧
    (0 < Q2 ^ 2 - Q3 * (Q1 - Q2) →
      ∃ r ∈ minRevFeasible Q1 Q2 Q3 φ,
        IsMaxOn (minRevObj Q1 Q2 Q3) (minRevFeasible Q1 Q2 Q3 φ) r ∧ r.1 = r.2 ∧
        ∀ s ∈ minRevFeasible Q1 Q2 Q3 φ,
          IsMaxOn (minRevObj Q1 Q2 Q3) (minRevFeasible Q1 Q2 Q3 φ) s → s = r) := by
  obtain ⟨w, hw⟩ := hK
  obtain ⟨hv0, hv1⟩ := level_bounds hQ1 hQ2 hw.1 hw.2.1 hw.2.2
  rcases eq_or_lt_of_le hQ2 with hz | hb
  · subst Q2
    refine ⟨?_, fun h => False.elim (by nlinarith [mul_nonneg hQ3 hQ1])⟩
    rcases eq_or_lt_of_le hQ1 with hz | ha
    · subst Q1
      refine ⟨(1,1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by dsimp; linarith⟩,
        isMaxOn_iff.mpr ?_, Or.inl rfl⟩
      intro s hs
      simp only [minRevObj, zero_add, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (add_le_add hs.1.2 hs.2.1.2) hQ3
    · let t := w.1*w.2
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hw.1.1 hw.2.1.1,
        (mul_le_mul hw.1.2 hw.2.1.2 hw.2.1.1 zero_le_one).trans_eq (one_mul 1)⟩
      refine ⟨(1,t), ⟨⟨zero_le_one, le_rfl⟩, ht, by simpa [t] using hw.2.2⟩,
        isMaxOn_iff.mpr ?_, Or.inr (Or.inr (Or.inl rfl))⟩
      intro s hs
      have he : s.1*s.2 = t := by
        apply mul_right_cancel₀ ha.ne'
        simpa [t] using hs.2.2.trans hw.2.2.symm
      have hsum : s.1+s.2 ≤ 1+t := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hs.1.2) (sub_nonneg.mpr hs.2.1.2), he]
      simp only [minRevObj, zero_add, mul_one]
      nlinarith only [mul_le_mul_of_nonneg_left hsum hQ3, congrArg (Q1 * ·) he]
  by_cases hpos : 0 < Q2^2 - Q3*(Q1-Q2)
  · let f := fun z : ℝ => z*z*(Q1-Q2)+(z+z)*Q2
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hbetween : φ-Q3 ∈ Set.Icc (f 0) (f 1) := by
      constructor <;> dsimp [f] <;> linarith
    obtain ⟨d, hd, he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hf.continuousOn hbetween
    have hr : (d,d) ∈ minRevFeasible Q1 Q2 Q3 φ := ⟨hd, hd, he⟩
    have hprod (s) (hs : s ∈ minRevFeasible Q1 Q2 Q3 φ) : s.1*s.2 ≤ d*d :=
      diagonal_product hQ1 hb hd hs.1 hs.2.1 (hs.2.2.trans he.symm)
    have hmax : IsMaxOn (minRevObj Q1 Q2 Q3) (minRevFeasible Q1 Q2 Q3 φ) (d,d) := by
      apply isMaxOn_iff.mpr
      intro s hs
      have diff := objective_diff hr hs
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hb).mp
        (diff.symm ▸ mul_nonneg hpos.le (sub_nonneg.mpr (hprod s hs))))
    refine ⟨⟨_, hr, hmax, Or.inl rfl⟩, fun _ => ⟨_, hr, hmax, rfl, ?_⟩⟩
    intro s hs hsmax
    have eqobj := le_antisymm (isMaxOn_iff.mp hmax s hs) (isMaxOn_iff.mp hsmax _ hr)
    have diff := objective_diff hs hr
    rw [eqobj, sub_self, mul_zero] at diff
    have hp := sub_eq_zero.mp ((mul_eq_zero.mp diff.symm).resolve_left hpos.ne')
    change s.1*s.2 = d*d at hp
    have hh := hs.2.2.trans hr.2.2.symm
    change s.1*s.2*(Q1-Q2)+(s.1+s.2)*Q2 = d*d*(Q1-Q2)+(d+d)*Q2 at hh
    rw [hp] at hh
    have hsum := mul_right_cancel₀ hb.ne' (add_left_cancel hh)
    have hsq : (s.1-d)^2 = 0 := by
      nlinarith only [hp, congrArg (s.1 * ·) hsum]
    have hx : s.1 = d := by nlinarith only [hsq]
    exact Prod.ext hx (by linarith)
  · have ha : 0 < Q1 := by
      by_contra! hz
      have ha0 := le_antisymm hz hQ1
      rw [ha0] at hpos
      nlinarith [mul_nonneg hQ3 hQ2, mul_pos hb hb]
    have hmax (r) (hr : r ∈ minRevFeasible Q1 Q2 Q3 φ)
        (hmin : ∀ s ∈ minRevFeasible Q1 Q2 Q3 φ, r.1*r.2 ≤ s.1*s.2) :
        IsMaxOn (minRevObj Q1 Q2 Q3) (minRevFeasible Q1 Q2 Q3 φ) r := by
      apply isMaxOn_iff.mpr
      intro s hs
      apply sub_nonneg.mp
      apply (mul_nonneg_iff_of_pos_left hb).mp
      rw [objective_diff hr hs]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hpos) (sub_nonpos.mpr (hmin s hs))
    refine ⟨?_, fun bad => (hpos bad).elim⟩
    by_cases hv : φ-Q3 ≤ Q2
    · let t := (φ-Q3)/Q2
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hv0 hb.le, (div_le_one hb).mpr hv⟩
      have hr : (0,t) ∈ minRevFeasible Q1 Q2 Q3 φ :=
        ⟨⟨le_rfl, zero_le_one⟩, ht, by simp [t, hb.ne']⟩
      refine ⟨_, hr, hmax _ hr ?_, Or.inr (Or.inl rfl)⟩
      intro s hs
      simpa using mul_nonneg hs.1.1 hs.2.1.1
    · let t := (φ-Q3-Q2)/Q1
      have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) ha.le, (div_le_one ha).mpr (by linarith)⟩
      have he : t*Q1 = φ-Q3-Q2 := div_mul_cancel₀ _ ha.ne'
      have hr : (1,t) ∈ minRevFeasible Q1 Q2 Q3 φ :=
        ⟨⟨zero_le_one, le_rfl⟩, ht, by dsimp; linarith only [he]⟩
      refine ⟨_, hr, hmax _ hr ?_, Or.inr (Or.inr (Or.inl rfl))⟩
      intro s hs
      change 1*t ≤ s.1*s.2
      rw [one_mul, ← mul_le_mul_iff_left₀ ha]
      nlinarith only [he, hs.2.2, mul_nonneg hQ2
        (mul_nonneg (sub_nonneg.mpr hs.1.2) (sub_nonneg.mpr hs.2.1.2))]
