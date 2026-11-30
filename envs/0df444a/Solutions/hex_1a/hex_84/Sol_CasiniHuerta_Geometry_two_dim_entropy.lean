-- Prove2me | solution 1 for CasiniHuerta.Geometry.two_dim_entropy
-- status  : ACCEPTED   (prove)
-- author  : @naimengye
-- created : 2026-11-25T18:41:22.989421+00:00
-- url     : https://prove2.me/submissions/d18bbd59-9d9e-4200-93fd-a59ff7616a48

import Mathlib
import Definitions.hex_ab.hex_42.Def_CasiniHuerta_Entropy_IntervalFamily
import Definitions.hex_de.hex_29.Def_CasiniHuerta_Current_hFunction
import Definitions.hex_f4.hex_f6.Def_CasiniHuerta_Geometry_TwoDim

section  -- helper module CHTwoDim
namespace CHTwoDim
open Filter Topology CasiniHuerta.Entropy CasiniHuerta.Current CasiniHuerta.Geometry

theorem part1 (H : ℝ → ℝ) (a b ε : ℝ) (hab : a < b) (hε : 0 < ε) :
    intervalCutoffEntropy H {(a, b)} ε = H (b - a + ε) - H ε := by
  unfold intervalCutoffEntropy endpointForm boundaryPts cutoffBoundaryPts
  simp only [Finset.image_singleton]
  rw [Finset.sum_union (by simp; norm_num), Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_union (by simp; norm_num), Finset.sum_union (by simp; norm_num)]
  simp only [Finset.sum_singleton]
  have e1 : |a - (a - ε)| = ε := by rw [show a - (a - ε) = ε by ring, abs_of_pos hε]
  have e2 : |a - (b + ε)| = b - a + ε := by rw [abs_of_neg (by linarith)]; ring
  have e3 : |b - (a - ε)| = b - a + ε := by rw [abs_of_pos (by linarith)]; ring
  have e4 : |b - (b + ε)| = ε := by rw [show b - (b + ε) = -ε by ring, abs_neg, abs_of_pos hε]
  rw [e1, e2, e3, e4]; ring

theorem part2 (H : ℝ → ℝ) (S₁ : ℝ → ℝ) (k : ℝ) (hS : ∀ l : ℝ, 0 < l → S₁ l = H l + k)
    (C : ℝ → ℝ) : IsHFor 2 C H ↔ ∀ l : ℝ, 0 < l → C l = l * deriv S₁ l := by
  have hd : ∀ l : ℝ, 0 < l → deriv S₁ l = deriv H l := by
    intro l hl
    have : S₁ =ᶠ[𝓝 l] fun x => H x + k := by
      filter_upwards [Ioi_mem_nhds hl] with x hx using hS x hx
    rw [this.deriv_eq, deriv_add_const]
  unfold IsHFor
  constructor
  · intro h l hl; rw [h l hl, hd l hl]; norm_num
  · intro h l hl; rw [h l hl, hd l hl]; norm_num

theorem inj1 {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) :
    ∀ x ∈ X, ∀ y ∈ X, x.1 = y.1 → x = y := by
  intro x hx y hy h
  by_contra hne
  have := hX.1 x hx; have := hX.1 y hy
  rcases hX.2 x hx y hy hne with h' | h' <;> linarith

theorem inj2 {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) :
    ∀ x ∈ X, ∀ y ∈ X, x.2 = y.2 → x = y := by
  intro x hx y hy h
  by_contra hne
  have := hX.1 x hx; have := hX.1 y hy
  rcases hX.2 x hx y hy hne with h' | h' <;> linarith

theorem sumB {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) (g : ℝ × ℝ → ℝ) :
    ∑ p ∈ boundaryPts X, g p = ∑ x ∈ X, (g (x.1, -1) + g (x.2, 1)) := by
  unfold boundaryPts
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  · intro x hx y hy h; exact inj2 hX x hx y hy (by simpa using h)
  · intro x hx y hy h; exact inj1 hX x hx y hy (by simpa using h)
  · rw [Finset.disjoint_left]; intro p hp hq
    simp only [Finset.mem_image] at hp hq
    obtain ⟨x, _, rfl⟩ := hp; obtain ⟨y, _, h⟩ := hq
    have := congrArg Prod.snd h; norm_num at this

theorem sumC {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) (ε : ℝ) (g : ℝ × ℝ → ℝ) :
    ∑ q ∈ cutoffBoundaryPts X ε, g q = ∑ x ∈ X, (g (x.1 - ε, 1) + g (x.2 + ε, -1)) := by
  unfold cutoffBoundaryPts
  rw [Finset.sum_union, Finset.sum_image, Finset.sum_image, ← Finset.sum_add_distrib]
  · intro x hx y hy h; exact inj2 hX x hx y hy (by simpa using h)
  · intro x hx y hy h; exact inj1 hX x hx y hy (by simpa using h)
  · rw [Finset.disjoint_left]; intro p hp hq
    simp only [Finset.mem_image] at hp hq
    obtain ⟨x, _, rfl⟩ := hp; obtain ⟨y, _, h⟩ := hq
    have := congrArg Prod.snd h; norm_num at this

def T (H : ℝ → ℝ) (x y : ℝ × ℝ) (ε : ℝ) : ℝ :=
  -H |x.1 - (y.1 - ε)| + H |x.1 - (y.2 + ε)| + H |x.2 - (y.1 - ε)| - H |x.2 - (y.2 + ε)|

theorem S_eq (H : ℝ → ℝ) {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) (ε : ℝ) :
    intervalCutoffEntropy H X ε = ∑ x ∈ X, ∑ y ∈ X, T H x y ε / 2 := by
  unfold intervalCutoffEntropy endpointForm
  rw [sumB hX]
  simp only [sumC hX, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  simp only [T]; ring

theorem pos12 {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) :
    ∀ x ∈ X, ∀ y ∈ X, x.1 - y.2 ≠ 0 := by
  intro x hx y hy
  have := hX.1 x hx; have := hX.1 y hy
  by_cases h : x = y
  · subst h; intro h'; linarith
  · rcases hX.2 x hx y hy h with h' | h' <;> intro h'' <;> linarith

noncomputable def R (H : ℝ → ℝ) (x y : ℝ × ℝ) (ε : ℝ) : ℝ :=
  T H x y ε / 2 - (H (|x.1 - y.2| + ε) - H ε) +
    (if x.1 < y.1 then (H (|x.1 - y.1| + ε) - H ε) + (H (|x.2 - y.2| + ε) - H ε) else 0)

theorem diff_eq (H : ℝ → ℝ) {X : Finset (ℝ × ℝ)} (hX : IsSeparatedIntervalFamily X) (ε : ℝ)
    (hε : 0 < ε) :
    intervalCutoffEntropy H X ε - hrEntropy (fun l => intervalCutoffEntropy H {(0, l)} ε) X
      = ∑ x ∈ X, ∑ y ∈ X, R H x y ε := by
  rw [S_eq H hX]
  unfold hrEntropy
  simp only [Finset.sum_filter]
  have h1 : ∀ x ∈ X, ∀ y ∈ X, intervalCutoffEntropy H {(0, |x.1 - y.2|)} ε = H (|x.1 - y.2| + ε) - H ε := by
    intro x hx y hy
    rw [part1 H 0 _ ε (abs_pos.mpr (pos12 hX x hx y hy)) hε]; ring_nf
  have h2 : ∀ x ∈ X, ∀ y ∈ X, (if x.1 < y.1 then intervalCutoffEntropy H {(0, |x.1 - y.1|)} ε else 0)
      = if x.1 < y.1 then H (|x.1 - y.1| + ε) - H ε else 0 := by
    intro x hx y hy
    split_ifs with h
    · rw [part1 H 0 _ ε (abs_pos.mpr (by linarith)) hε]; ring_nf
    · rfl
  have h3 : ∀ x ∈ X, ∀ y ∈ X, (if x.1 < y.1 then intervalCutoffEntropy H {(0, |x.2 - y.2|)} ε else 0)
      = if x.1 < y.1 then H (|x.2 - y.2| + ε) - H ε else 0 := by
    intro x hx y hy
    split_ifs with h
    · have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ h
      have : x.2 - y.2 ≠ 0 := fun h' => hne (inj2 hX x hx y hy (by linarith))
      rw [part1 H 0 _ ε (abs_pos.mpr this) hε]; ring_nf
    · rfl
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => h1 x hx y hy)),
    Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => h2 x hx y hy)),
    Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => h3 x hx y hy))]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  unfold R; split_ifs <;> ring

theorem R_diag (H : ℝ → ℝ) (x : ℝ × ℝ) (hx : x.1 < x.2) (ε : ℝ) (hε : 0 < ε) : R H x x ε = 0 := by
  unfold R T
  have e1 : |x.1 - (x.1 - ε)| = ε := by rw [show x.1 - (x.1 - ε) = ε by ring, abs_of_pos hε]
  have e2 : |x.1 - (x.2 + ε)| = x.2 - x.1 + ε := by rw [abs_of_neg (by linarith)]; ring
  have e3 : |x.2 - (x.1 - ε)| = x.2 - x.1 + ε := by rw [abs_of_pos (by linarith)]; ring
  have e4 : |x.2 - (x.2 + ε)| = ε := by rw [show x.2 - (x.2 + ε) = -ε by ring, abs_neg, abs_of_pos hε]
  have e5 : |x.1 - x.2| + ε = x.2 - x.1 + ε := by rw [abs_of_neg (by linarith)]; ring
  rw [e1, e2, e3, e4, e5, if_neg (lt_irrefl _)]; ring

noncomputable def Ψ (H : ℝ → ℝ) (x y : ℝ × ℝ) (ε : ℝ) : ℝ :=
  (T H x y ε + T H y x ε) / 2 - H (|x.1 - y.2| + ε) - H (|y.1 - x.2| + ε)
    + H (|x.1 - y.1| + ε) + H (|x.2 - y.2| + ε)

theorem R_off (H : ℝ → ℝ) (x y : ℝ × ℝ) (hne : x.1 ≠ y.1) (ε : ℝ) :
    R H x y ε + R H y x ε = Ψ H x y ε := by
  unfold R Ψ
  rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.2]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]; ring
  · rw [if_neg (not_lt.mpr h.le), if_pos h]; ring

theorem Ψ_zero (H : ℝ → ℝ) (x y : ℝ × ℝ) : Ψ H x y 0 = 0 := by
  unfold Ψ T
  simp only [sub_zero, add_zero]
  rw [abs_sub_comm y.1 x.1, abs_sub_comm y.2 x.1, abs_sub_comm y.2 x.2, abs_sub_comm x.2 y.1]
  ring

theorem cterm (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Ioi 0)) (a : ℝ → ℝ) (ha : Continuous a)
    (h0 : 0 < a 0) : ContinuousAt (fun ε => H (a ε)) 0 :=
  (hH.continuousAt (isOpen_Ioi.mem_nhds h0)).comp ha.continuousAt

theorem Ψ_cont (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Ioi 0)) (x y : ℝ × ℝ)
    (h11 : x.1 - y.1 ≠ 0) (h12 : x.1 - y.2 ≠ 0) (h21 : x.2 - y.1 ≠ 0) (h22 : x.2 - y.2 ≠ 0)
    (h12' : y.1 - x.2 ≠ 0) (h21' : y.2 - x.1 ≠ 0) :
    ContinuousAt (Ψ H x y) 0 := by
  have c1 := cterm H hH (fun ε => |x.1 - (y.1 - ε)|) (by fun_prop) (by simpa using h11)
  have c2 := cterm H hH (fun ε => |x.1 - (y.2 + ε)|) (by fun_prop) (by simpa using h12)
  have c3 := cterm H hH (fun ε => |x.2 - (y.1 - ε)|) (by fun_prop) (by simpa using h21)
  have c4 := cterm H hH (fun ε => |x.2 - (y.2 + ε)|) (by fun_prop) (by simpa using h22)
  have d1 := cterm H hH (fun ε => |y.1 - (x.1 - ε)|) (by fun_prop) (by simpa [sub_eq_zero, eq_comm] using h11)
  have d2 := cterm H hH (fun ε => |y.1 - (x.2 + ε)|) (by fun_prop) (by simpa using h12')
  have d3 := cterm H hH (fun ε => |y.2 - (x.1 - ε)|) (by fun_prop) (by simpa using h21')
  have d4 := cterm H hH (fun ε => |y.2 - (x.2 + ε)|) (by fun_prop) (by simpa [sub_eq_zero, eq_comm] using h22)
  have e1 := cterm H hH (fun ε => |x.1 - y.2| + ε) (by fun_prop) (by simpa using h12)
  have e2 := cterm H hH (fun ε => |y.1 - x.2| + ε) (by fun_prop) (by simpa using h12')
  have e3 := cterm H hH (fun ε => |x.1 - y.1| + ε) (by fun_prop) (by simpa using h11)
  have e4 := cterm H hH (fun ε => |x.2 - y.2| + ε) (by fun_prop) (by simpa using h22)
  unfold Ψ T
  exact (((((((c1.neg.add c2).add c3).sub c4).add (((d1.neg.add d2).add d3).sub d4)).div_const 2).sub e1).sub e2).add e3 |>.add e4

theorem part3 (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Ioi 0)) (X : Finset (ℝ × ℝ))
    (hX : IsSeparatedIntervalFamily X) :
    Tendsto (fun ε => intervalCutoffEntropy H X ε -
          hrEntropy (fun l => intervalCutoffEntropy H {(0, l)} ε) X)
        (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun ε => ∑ x ∈ X, ∑ y ∈ X, (R H x y ε + R H y x ε) / 2) =ᶠ[𝓝[>] 0]
      (fun ε => intervalCutoffEntropy H X ε -
          hrEntropy (fun l => intervalCutoffEntropy H {(0, l)} ε) X) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [diff_eq H hX ε hε]
    simp only [add_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => R H y x ε / 2)]
    simp only [← Finset.sum_div]; ring
  apply Tendsto.congr' hev
  rw [show (𝓝 (0:ℝ)) = 𝓝 (∑ x ∈ X, ∑ y ∈ X, (0:ℝ)) by simp]
  apply tendsto_finset_sum; intro x hx
  apply tendsto_finset_sum; intro y hy
  by_cases hxy : x = y
  · subst hxy
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [R_diag H x (hX.1 x hx) ε hε]; ring
  · have hne1 : x.1 ≠ y.1 := fun h => hxy (inj1 hX x hx y hy h)
    have hne2 : x.2 ≠ y.2 := fun h => hxy (inj2 hX x hx y hy h)
    have h12 := pos12 hX x hx y hy
    have h21' : y.2 - x.1 ≠ 0 := fun h' => h12 (by linarith)
    have hx1 := hX.1 x hx; have hy1 := hX.1 y hy
    have hsep := hX.2 x hx y hy hxy
    have h21 : x.2 - y.1 ≠ 0 := by rcases hsep with h | h <;> intro h' <;> linarith
    have h12' : y.1 - x.2 ≠ 0 := pos12 hX y hy x hx
    have hc := Ψ_cont H hH x y (sub_ne_zero.mpr hne1) h12 h21 (sub_ne_zero.mpr hne2) h12' h21'
    have := (hc.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [Ψ_zero] at this
    have h2 := this.div_const 2
    rw [zero_div] at h2
    apply h2.congr
    intro ε
    rw [R_off H x y hne1 ε]

end CHTwoDim
end

open Filter Topology CasiniHuerta.Entropy CasiniHuerta.Current CasiniHuerta.Geometry

theorem solution (H : ℝ → ℝ) (hH : ContinuousOn H (Set.Ioi 0)) :
    (∀ a b ε : ℝ, a < b → 0 < ε →
      intervalCutoffEntropy H {(a, b)} ε = H (b - a + ε) - H ε) ∧
    (∀ (S₁ : ℝ → ℝ) (k : ℝ), (∀ l : ℝ, 0 < l → DifferentiableAt ℝ H l) →
      (∀ l : ℝ, 0 < l → S₁ l = H l + k) →
      ∀ C : ℝ → ℝ, (IsHFor 2 C H ↔ ∀ l : ℝ, 0 < l → C l = l * deriv S₁ l)) ∧
    (∀ X : Finset (ℝ × ℝ), IsSeparatedIntervalFamily X →
      Tendsto (fun ε => intervalCutoffEntropy H X ε -
          hrEntropy (fun l => intervalCutoffEntropy H {(0, l)} ε) X)
        (𝓝[>] 0) (𝓝 0)) :=
  ⟨fun a b ε hab hε => CHTwoDim.part1 H a b ε hab hε,
   fun S₁ k _ hS C => CHTwoDim.part2 H S₁ k hS C,
   fun X hX => CHTwoDim.part3 H hH X hX⟩
