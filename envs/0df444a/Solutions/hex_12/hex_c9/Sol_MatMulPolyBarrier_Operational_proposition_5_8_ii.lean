-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.proposition_5_8_ii
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:51:54.305031+00:00
-- url     : https://prove2.me/submissions/99b191ec-4ea7-4fd0-8586-c6e6d29ec293

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

open MatMulPolyBarrier.Operational

namespace P2M_12c9cb66

open MatMulPolyBarrier.Operational
open Set Filter Topology

lemma theta_lt_one {θ : Fin 3 → ℝ} (hθ : InTheta θ) (s : Fin 3) : θ s < 1 := by
  obtain ⟨hpos, hsum⟩ := hθ
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  fin_cases s <;> simp <;> linarith

lemma pExp0 (θ : Fin 3 → ℝ) : pExp θ 0 = θ 0 / ((1 - θ 1) * (1 - θ 2)) := rfl
lemma pExp1 (θ : Fin 3 → ℝ) : pExp θ 1 = θ 1 / ((1 - θ 2) * (1 - θ 0)) := rfl

/-- The unified formula for `F⋆_θ(X, Y, X + Y - 1)`. -/
noncomputable def Phi (a b p q X Y : ℝ) : ℝ :=
  if (X - a) / (1 - a) ≤ (Y - b) / (1 - b) then
    ((X - a) / (1 - a)) ^ (1 - p) * (b * ((X - a) / (1 - a)) + (1 - b) * ((Y - b) / (1 - b))) ^ p
  else
    ((Y - b) / (1 - b)) ^ (1 - q) * (a * ((Y - b) / (1 - b)) + (1 - a) * ((X - a) / (1 - a))) ^ q

lemma F_eq (θ : Fin 3 → ℝ) (hθ : InTheta θ) (X Y : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    FstarTriple θ ![X, Y, X + Y - 1] = Phi (θ 0) (θ 1) (pExp θ 0) (pExp θ 1) X Y := by
  have ha := theta_lt_one hθ 0
  have hb := theta_lt_one hθ 1
  have hc := theta_lt_one hθ 2
  have ha0 := hθ.1 0
  have hb0 := hθ.1 1
  have hc0 := hθ.1 2
  have hsum := hθ.2
  have ha' : (1 - θ 0) ≠ 0 := by linarith
  have hb' : (1 - θ 1) ≠ 0 := by linarith
  have hc' : (1 - θ 2) ≠ 0 := by linarith
  rcases eq_or_lt_of_le hY with hY1 | hY1
  · -- Y = 1
    subst hY1
    have hmax : maxIdx ![X, 1, X + 1 - 1] = 0 := by
      unfold maxIdx; simp [hX]
    have hA1 : Acoord θ ![X, 1, X + 1 - 1] 1 = 1 := by
      unfold Acoord; simp [hb']
    have hA2 : Acoord θ ![X, 1, X + 1 - 1] 2 = (X - θ 2) / (1 - θ 2) := by
      unfold Acoord; simp
    have hA2' : 1 ≤ (X - θ 2) / (1 - θ 2) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have hI : idxI θ ![X, 1, X + 1 - 1] = 1 := by
      unfold idxI; rw [hmax, zero_add, zero_add, hA1, hA2]; simp [hA2']
    have hJ : idxJ θ ![X, 1, X + 1 - 1] = 2 := by
      unfold idxJ; rw [hmax, zero_add, zero_add, hA1, hA2]; simp [hA2']
    unfold FstarTriple
    rw [hI, hJ, hA1, hA2]
    have e1 : θ 2 * 1 + (1 - θ 2) * ((X - θ 2) / (1 - θ 2)) = X := by field_simp; ring
    rw [e1]
    unfold Phi
    have e2 : ((1:ℝ) - θ 1) / (1 - θ 1) = 1 := by field_simp
    rw [e2]
    split_ifs with h
    · have hX1 : X = 1 := by
        rw [div_le_one (by linarith)] at h; linarith
      subst hX1
      rw [div_self ha']
      simp
    · have e3 : θ 0 * 1 + (1 - θ 0) * ((X - θ 0) / (1 - θ 0)) = X := by field_simp; ring
      rw [e3]
  · rcases eq_or_lt_of_le hX with hX1 | hX1
    · -- X = 1, Y > 1
      subst hX1
      have hmax : maxIdx ![1, Y, 1 + Y - 1] = 1 := by
        unfold maxIdx; simp [not_le.mpr hY1]
      have hA0 : Acoord θ ![1, Y, 1 + Y - 1] 0 = 1 := by
        unfold Acoord; simp [ha']
      have hA2 : Acoord θ ![1, Y, 1 + Y - 1] 2 = (Y - θ 2) / (1 - θ 2) := by
        unfold Acoord; simp
      have hA2' : 1 < (Y - θ 2) / (1 - θ 2) := by
        rw [lt_div_iff₀ (by linarith)]; linarith
      have e11 : (1 : Fin 3) + 1 = 2 := rfl
      have e12 : (1 : Fin 3) + 2 = 0 := rfl
      have hI : idxI θ ![1, Y, 1 + Y - 1] = 0 := by
        unfold idxI; rw [hmax, e11, e12, hA0, hA2]; simp [not_le.mpr hA2']
      have hJ : idxJ θ ![1, Y, 1 + Y - 1] = 2 := by
        unfold idxJ; rw [hmax, e11, e12, hA0, hA2]; simp [not_le.mpr hA2']
      unfold FstarTriple
      rw [hI, hJ, hA0, hA2]
      have e1 : θ 2 * 1 + (1 - θ 2) * ((Y - θ 2) / (1 - θ 2)) = Y := by field_simp; ring
      rw [e1]
      unfold Phi
      have e2 : ((1:ℝ) - θ 0) / (1 - θ 0) = 1 := by field_simp
      rw [e2]
      have hle : (1:ℝ) ≤ (Y - θ 1) / (1 - θ 1) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [if_pos hle]
      have e3 : θ 1 * 1 + (1 - θ 1) * ((Y - θ 1) / (1 - θ 1)) = Y := by field_simp; ring
      rw [e3]
    · -- X > 1, Y > 1
      have hmax : maxIdx ![X, Y, X + Y - 1] = 2 := by
        unfold maxIdx
        have h1 : ¬ (X + Y - 1 ≤ X) := by intro h; linarith
        have h2 : ¬ (X + Y - 1 ≤ Y) := by intro h; linarith
        simp [h1, h2]
      have hA0 : Acoord θ ![X, Y, X + Y - 1] 0 = (X - θ 0) / (1 - θ 0) := by
        unfold Acoord; simp
      have hA1 : Acoord θ ![X, Y, X + Y - 1] 1 = (Y - θ 1) / (1 - θ 1) := by
        unfold Acoord; simp
      have e21 : (2 : Fin 3) + 1 = 0 := rfl
      have e22 : (2 : Fin 3) + 2 = 1 := rfl
      unfold FstarTriple idxI idxJ Phi
      rw [hmax, e21, e22, hA0, hA1]
      split_ifs with h
      · rw [hA0, hA1]
      · rw [hA0, hA1]


noncomputable def phi (a s α β : ℝ) (t : ℝ) : ℝ := t ^ α * (a * t + (1 - a) * s) ^ β

noncomputable def d1 (a s α β : ℝ) (t : ℝ) : ℝ :=
  α * t ^ (α - 1) * (a * t + (1 - a) * s) ^ β +
    a * β * t ^ α * (a * t + (1 - a) * s) ^ (β - 1)

noncomputable def d2 (a s α β : ℝ) (t : ℝ) : ℝ :=
  α * (α - 1) * t ^ (α - 1 - 1) * (a * t + (1 - a) * s) ^ β
  + 2 * a * α * β * t ^ (α - 1) * (a * t + (1 - a) * s) ^ (β - 1)
  + a ^ 2 * β * (β - 1) * t ^ α * (a * t + (1 - a) * s) ^ (β - 1 - 1)

lemma hasDerivAt_lin (a s t : ℝ) : HasDerivAt (fun t : ℝ => a * t + (1 - a) * s) a t := by
  simpa using ((hasDerivAt_id t).const_mul a).add_const ((1 - a) * s)

lemma hasDerivAt_phi (a s α β t : ℝ) (ht : 0 < t) (hu : 0 < a * t + (1 - a) * s) :
    HasDerivAt (phi a s α β) (d1 a s α β t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h3 := (hasDerivAt_lin a s t).rpow_const (p := β) (Or.inl hu.ne')
  exact (h1.mul h3).congr_deriv (by unfold d1; ring)

lemma hasDerivAt_d1 (a s α β t : ℝ) (ht : 0 < t) (hu : 0 < a * t + (1 - a) * s) :
    HasDerivAt (d1 a s α β) (d2 a s α β t) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (α - 1)) ((α - 1) * t ^ (α - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h1' : HasDerivAt (fun t : ℝ => t ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h3 := (hasDerivAt_lin a s t).rpow_const (p := β) (Or.inl hu.ne')
  have h4 := (hasDerivAt_lin a s t).rpow_const (p := β - 1) (Or.inl hu.ne')
  have A := (h1.const_mul α).mul h3
  have B := (h1'.const_mul (a * β)).mul h4
  exact (A.add B).congr_deriv (by unfold d2; ring)

lemma glue {g h : ℝ → ℝ} {s f' : ℝ} (hg : HasDerivAt g f' s) (hh : HasDerivAt h f' s)
    (hgs : g s = h s) :
    HasDerivAt (fun t => if s ≤ t then h t else g t) f' s := by
  have h1 : HasDerivWithinAt (fun t => if s ≤ t then h t else g t) f' (Ici s) s :=
    hh.hasDerivWithinAt.congr (fun t ht => by simp [show s ≤ t from ht]) (by simp)
  have h2 : HasDerivWithinAt (fun t => if s ≤ t then h t else g t) f' (Iic s) s := by
    refine hg.hasDerivWithinAt.congr (fun t ht => ?_) (by simp [hgs])
    rcases eq_or_lt_of_le (show t ≤ s from ht) with h | h
    · subst h; simp [hgs]
    · simp [not_le.mpr h]
  have := h2.union h1
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

lemma pw_right {g h : ℝ → ℝ} {s t f' : ℝ} (hst : s < t) (hh : HasDerivAt h f' t) :
    HasDerivAt (fun t => if s ≤ t then h t else g t) f' t := by
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hst] with x hx
  simp [le_of_lt (show s < x from hx)]

lemma pw_left {g h : ℝ → ℝ} {s t f' : ℝ} (hts : t < s) (hg : HasDerivAt g f' t) :
    HasDerivAt (fun t => if s ≤ t then h t else g t) f' t := by
  apply hg.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hts] with x hx
  simp [not_le.mpr (show x < s from hx)]

lemma pw_deriv {g h g' h' : ℝ → ℝ} {s t : ℝ} (ht : 0 < t)
    (hg : ∀ t, 0 < t → t ≤ s → HasDerivAt g (g' t) t)
    (hh : ∀ t, s ≤ t → HasDerivAt h (h' t) t)
    (hgs : g s = h s) (hgs' : g' s = h' s) :
    HasDerivAt (fun t => if s ≤ t then h t else g t) (if s ≤ t then h' t else g' t) t := by
  rcases lt_trichotomy t s with hts | heq | hst
  · rw [if_neg (not_le.mpr hts)]
    exact pw_left hts (hg t ht hts.le)
  · subst heq
    rw [if_pos le_rfl]
    have := hg t ht le_rfl
    rw [hgs'] at this
    exact glue this (hh t le_rfl) hgs
  · rw [if_pos hst.le]
    exact pw_right hst (hh t hst.le)

lemma d2_nonpos (a s α β t : ℝ) (ha1 : a ≤ 1) (ht : 0 < t) (hts : t ≤ s)
    (hu : 0 < a * t + (1 - a) * s)
    (HQ : ∀ t u : ℝ, 0 < t → t ≤ u →
      α * (α - 1) * u ^ 2 + 2 * a * α * β * t * u + a ^ 2 * β * (β - 1) * t ^ 2 ≤ 0) :
    d2 a s α β t ≤ 0 := by
  set u := a * t + (1 - a) * s with hu_def
  have htu : t ≤ u := by rw [hu_def]; nlinarith
  have et1 : t ^ (α - 1) = t ^ (α - 1 - 1) * t := by
    rw [← Real.rpow_add_one ht.ne']; ring_nf
  have et2 : t ^ α = t ^ (α - 1 - 1) * t * t := by
    rw [← Real.rpow_add_one ht.ne', ← Real.rpow_add_one ht.ne']; ring_nf
  have eu1 : u ^ (β - 1) = u ^ (β - 1 - 1) * u := by
    rw [← Real.rpow_add_one hu.ne']; ring_nf
  have eu2 : u ^ β = u ^ (β - 1 - 1) * u * u := by
    rw [← Real.rpow_add_one hu.ne', ← Real.rpow_add_one hu.ne']; ring_nf
  have e : d2 a s α β t = (t ^ (α - 1 - 1) * u ^ (β - 1 - 1)) *
      (α * (α - 1) * u ^ 2 + 2 * a * α * β * t * u + a ^ 2 * β * (β - 1) * t ^ 2) := by
    unfold d2
    rw [← hu_def, et1, et2, eu1, eu2]; ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hu.le _)) (HQ t u ht htu)

lemma vals_at_s (a s α β : ℝ) (hs : 0 < s) (b : ℝ)
    (E1 : α + a * β = 1 - b) (E2 : α + a ^ 2 * β = (1 - b) ^ 2) :
    phi a s α β s = s ^ (α + β - 1) * (b * s + (1 - b) * s) ∧
    d1 a s α β s = s ^ (α + β - 1) * (1 - b) ∧
    d2 a s α β s = 0 := by
  have hw : a * s + (1 - a) * s = s := by ring
  have e1 : s ^ (α - 1) * s ^ β = s ^ (α + β - 1) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e2 : s ^ α * s ^ (β - 1) = s ^ (α + β - 1) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e3 : s ^ (α - 1 - 1) * s ^ β = s ^ (α + β - 1 - 1) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e4 : s ^ (α - 1) * s ^ (β - 1) = s ^ (α + β - 1 - 1) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e5 : s ^ α * s ^ (β - 1 - 1) = s ^ (α + β - 1 - 1) := by
    rw [← Real.rpow_add hs]; ring_nf
  have e6 : s ^ α * s ^ β = s ^ (α + β - 1) * s := by
    rw [← Real.rpow_add hs, ← Real.rpow_add_one hs.ne']; ring_nf
  refine ⟨?_, ?_, ?_⟩
  · unfold phi; rw [hw, e6]; ring
  · unfold d1; rw [hw]
    calc α * s ^ (α - 1) * s ^ β + a * β * s ^ α * s ^ (β - 1)
        = (α + a * β) * s ^ (α + β - 1) := by
          rw [mul_assoc α, e1, mul_assoc (a * β), e2]; ring
      _ = _ := by rw [E1]; ring
  · unfold d2; rw [hw]
    calc α * (α - 1) * s ^ (α - 1 - 1) * s ^ β + 2 * a * α * β * s ^ (α - 1) * s ^ (β - 1)
          + a ^ 2 * β * (β - 1) * s ^ α * s ^ (β - 1 - 1)
        = ((α + a * β) ^ 2 - (α + a ^ 2 * β)) * s ^ (α + β - 1 - 1) := by
          rw [mul_assoc (α * (α - 1)), e3, mul_assoc (2 * a * α * β), e4,
            mul_assoc (a ^ 2 * β * (β - 1)), e5]; ring
      _ = 0 := by rw [E1, E2]; ring

lemma G_concave (a b s α β : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s)
    (E1 : α + a * β = 1 - b) (E2 : α + a ^ 2 * β = (1 - b) ^ 2)
    (HQ : ∀ t u : ℝ, 0 < t → t ≤ u →
      α * (α - 1) * u ^ 2 + 2 * a * α * β * t * u + a ^ 2 * β * (β - 1) * t ^ 2 ≤ 0) :
    ConcaveOn ℝ (Ioi 0)
      (fun t => if s ≤ t then s ^ (α + β - 1) * (b * s + (1 - b) * t) else phi a s α β t) := by
  have hu : ∀ t : ℝ, 0 < t → 0 < a * t + (1 - a) * s := by
    intro t ht
    have : 0 < 1 - a := by linarith
    positivity
  obtain ⟨V0, V1, V2⟩ := vals_at_s a s α β hs b E1 E2
  set K := s ^ (α + β - 1) with hK
  have hL : ∀ t : ℝ, HasDerivAt (fun t => K * (b * s + (1 - b) * t)) (K * (1 - b)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (1 - b)).const_add (b * s) |>.const_mul K
    simpa using this
  have hC : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => K * (1 - b)) 0 t := fun t => hasDerivAt_const _ _
  have hD1 : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => if s ≤ t then K * (b * s + (1 - b) * t) else phi a s α β t)
        (if s ≤ t then K * (1 - b) else d1 a s α β t) t := by
    intro t ht
    exact pw_deriv ht (fun t ht _ => hasDerivAt_phi a s α β t ht (hu t ht))
      (fun t _ => hL t) V0 V1
  have hD2 : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun t => if s ≤ t then K * (1 - b) else d1 a s α β t)
        (if s ≤ t then 0 else d2 a s α β t) t := by
    intro t ht
    exact pw_deriv ht (fun t ht _ => hasDerivAt_d1 a s α β t ht (hu t ht))
      (fun t _ => hC t) V1 V2
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ioi 0) ?_ ?_ ?_ ?_
    (f' := fun t => if s ≤ t then K * (1 - b) else d1 a s α β t)
    (f'' := fun t => if s ≤ t then 0 else d2 a s α β t)
  · intro t ht
    exact (hD1 t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht ⊢
    exact (hD1 t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht ⊢
    exact (hD2 t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    show (if s ≤ t then (0 : ℝ) else d2 a s α β t) ≤ 0
    split_ifs with h
    · exact le_rfl
    · exact d2_nonpos a s α β t ha1.le ht (le_of_lt (lt_of_not_ge h)) (hu t ht) HQ


noncomputable def Gf (a b s α β : ℝ) (t : ℝ) : ℝ :=
  if s ≤ t then s ^ (α + β - 1) * (b * s + (1 - b) * t) else phi a s α β t

lemma Gf_concave (a b s α β : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s)
    (E1 : α + a * β = 1 - b) (E2 : α + a ^ 2 * β = (1 - b) ^ 2)
    (HQ : ∀ t u : ℝ, 0 < t → t ≤ u →
      α * (α - 1) * u ^ 2 + 2 * a * α * β * t * u + a ^ 2 * β * (β - 1) * t ^ 2 ≤ 0) :
    ConcaveOn ℝ (Set.Ioi 0) (Gf a b s α β) :=
  G_concave a b s α β ha0 ha1 hs E1 E2 HQ

lemma params (a b c p q : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a + b + c = 1)
    (hp : p = a / ((1 - b) * (1 - c))) (hq : q = b / ((1 - c) * (1 - a))) :
    0 < p ∧ (1 - q) / p + a * (q / p) = 1 - b ∧
    (1 - q) / p + a ^ 2 * (q / p) = (1 - b) ^ 2 ∧
    (∀ t u : ℝ, 0 < t → t ≤ u →
      (1 - q) / p * ((1 - q) / p - 1) * u ^ 2 + 2 * a * ((1 - q) / p) * (q / p) * t * u
        + a ^ 2 * (q / p) * (q / p - 1) * t ^ 2 ≤ 0) := by
  obtain rfl : c = 1 - a - b := by linarith
  have ha1 : 0 < 1 - a := by linarith
  have hb1 : 0 < 1 - b := by linarith
  have hc1 : 0 < 1 - (1 - a - b) := by linarith
  have hp0 : 0 < p := by rw [hp]; positivity
  have hα : (1 - q) / p = (1 - a - b) * (1 - b) / (1 - a) := by
    rw [hp, hq]; field_simp; ring
  have hβ : q / p = b * (1 - b) / (a * (1 - a)) := by
    rw [hp, hq]; field_simp
  refine ⟨hp0, ?_, ?_, ?_⟩
  · rw [hα, hβ]; field_simp; ring
  · rw [hα, hβ]; field_simp; ring
  · intro t u ht htu
    have key : (1 - q) / p * ((1 - q) / p - 1) * u ^ 2 + 2 * a * ((1 - q) / p) * (q / p) * t * u
        + a ^ 2 * (q / p) * (q / p - 1) * t ^ 2
        = b * (1 - a - b) * (1 - b) / (1 - a) ^ 2 *
          (-((u - t) * ((1 + (1 - a - b)) * u + (b - a) * t))) := by
      rw [hα, hβ]; field_simp; ring
    rw [key]
    have h1 : 0 ≤ (u - t) * ((1 + (1 - a - b)) * u + (b - a) * t) := by
      apply mul_nonneg (by linarith)
      nlinarith
    have h2 : 0 ≤ b * (1 - a - b) * (1 - b) / (1 - a) ^ 2 := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos h2 (neg_nonpos.mpr h1)

lemma Phi_pow (a b p q X Y : ℝ) (ha0 : 0 < a) (ha1 : a < 1) (hb1 : b < 1) (hb0 : 0 ≤ b)
    (hp : 0 < p) (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (Phi a b p q X Y) ^ (1 / p) =
      Gf a b ((X - a) / (1 - a)) ((1 - q) / p) (q / p) ((Y - b) / (1 - b)) := by
  have hs : 0 < (X - a) / (1 - a) := div_pos (by linarith) (by linarith)
  have ht : 0 < (Y - b) / (1 - b) := div_pos (by linarith) (by linarith)
  unfold Phi Gf phi
  split_ifs with h
  · have hW : 0 ≤ b * ((X - a) / (1 - a)) + (1 - b) * ((Y - b) / (1 - b)) := by
      have : 0 ≤ 1 - b := by linarith
      positivity
    rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg hW _), ← Real.rpow_mul hs.le,
      ← Real.rpow_mul hW, mul_one_div_cancel hp.ne', Real.rpow_one]
    congr 2
    field_simp
    ring
  · have hV : 0 ≤ a * ((Y - b) / (1 - b)) + (1 - a) * ((X - a) / (1 - a)) := by
      have : 0 < 1 - a := by linarith
      positivity
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hV _), ← Real.rpow_mul ht.le,
      ← Real.rpow_mul hV, mul_one_div, mul_one_div]

end P2M_12c9cb66

open P2M_12c9cb66 in
theorem solution (θ : Fin 3 → ℝ) (hθ : InTheta θ) (x : ℕ) (hx : 1 ≤ x) (y : ℕ)
    (hy : 1 ≤ y) :
    FstarTriple θ ![(x : ℝ), (y : ℝ), (x : ℝ) + y - 1] ^ (1 / pExp θ 0) +
        FstarTriple θ ![(x : ℝ), (y : ℝ) + 2, (x : ℝ) + ((y : ℝ) + 2) - 1] ^
          (1 / pExp θ 0) ≤
      2 * FstarTriple θ ![(x : ℝ), (y : ℝ) + 1, (x : ℝ) + ((y : ℝ) + 1) - 1] ^
          (1 / pExp θ 0) := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hY : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hY1 : (1 : ℝ) ≤ y + 1 := by linarith
  have hY2 : (1 : ℝ) ≤ y + 2 := by linarith
  have ha0 := hθ.1 0
  have hb0 := hθ.1 1
  have hc0 := hθ.1 2
  have ha1 := theta_lt_one hθ 0
  have hb1 := theta_lt_one hθ 1
  obtain ⟨hp0, E1, E2, HQ⟩ :=
    params (θ 0) (θ 1) (θ 2) (pExp θ 0) (pExp θ 1) ha0 hb0 hc0 hθ.2 rfl rfl
  rw [F_eq θ hθ _ _ hX hY, F_eq θ hθ _ _ hX hY2, F_eq θ hθ _ _ hX hY1,
    Phi_pow _ _ _ _ _ _ ha0 ha1 hb1 hb0.le hp0 hX hY,
    Phi_pow _ _ _ _ _ _ ha0 ha1 hb1 hb0.le hp0 hX hY2,
    Phi_pow _ _ _ _ _ _ ha0 ha1 hb1 hb0.le hp0 hX hY1]
  have hs : 0 < ((x : ℝ) - θ 0) / (1 - θ 0) := div_pos (by linarith) (by linarith)
  have hconc := Gf_concave (θ 0) (θ 1) _ _ _ ha0 ha1 hs E1 E2 HQ
  have ht0 : (0 : ℝ) < ((y : ℝ) - θ 1) / (1 - θ 1) :=
    div_pos (by linarith) (by linarith)
  have ht2 : (0 : ℝ) < ((y : ℝ) + 2 - θ 1) / (1 - θ 1) :=
    div_pos (by linarith) (by linarith)
  have key := hconc.2 (Set.mem_Ioi.mpr ht0) (Set.mem_Ioi.mpr ht2) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at key
  have hmid : (1 / 2 : ℝ) * (((y : ℝ) - θ 1) / (1 - θ 1))
      + (1 / 2) * (((y : ℝ) + 2 - θ 1) / (1 - θ 1)) = ((y : ℝ) + 1 - θ 1) / (1 - θ 1) := by
    have : (1 - θ 1) ≠ 0 := by linarith
    field_simp; ring
  rw [hmid] at key
  linarith
