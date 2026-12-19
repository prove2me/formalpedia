-- Prove2me | solution 1 for ProperEqExtensive.Cor38.optimizer_proper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:04:44.535777+00:00
-- url     : https://prove2.me/submissions/06a479a7-90fd-4940-a965-3ef6c7114178

import Mathlib
import Definitions.hex_2d.hex_b2.Def_ProperEqExtensive_PartRed
import Theorems.hex_96.hex_53.Thm_ProperEqExtensive_Sec3_partX_vertex_pm1

open Filter Topology



namespace ProperEqExtensive.CorB
open ProperEqExtensive
variable {yb : Bool}

noncomputable def cyxs {d : ℕ} (w : Fin d → ℤ) : Fin (d + 1) → ℝ :=
  ratVec (Fin.cons (0 : ℚ) (fun i : Fin d => ((w i).sign : ℚ) / wnorm1Q w) : Fin (d + 1) → ℚ)

theorem cy_wnorm {d : ℕ} (w : Fin d → ℤ) : ((wnorm1Q w : ℚ) : ℝ) = wnorm1 w := by
  simp [wnorm1Q, wnorm1]

theorem cy_xs0 {d : ℕ} (w : Fin d → ℤ) : cyxs w 0 = 0 := by simp [cyxs, ratVec]

theorem cy_xss {d : ℕ} (w : Fin d → ℤ) (i : Fin d) :
    cyxs w i.succ = ((w i).sign : ℝ) / wnorm1 w := by
  simp [cyxs, ratVec, ← cy_wnorm]

theorem cy_wnorm_nonneg {d : ℕ} (w : Fin d → ℤ) : 0 ≤ wnorm1 w :=
  Finset.sum_nonneg (fun i _ => abs_nonneg _)

theorem cy_mul_sign (a : ℤ) : (a : ℝ) * ((a.sign : ℤ) : ℝ) = |(a : ℝ)| := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg (by exact_mod_cast h)]; simp
  · subst h; simp
  · rw [Int.sign_eq_one_of_pos h, abs_of_pos (by exact_mod_cast h)]; simp

theorem cy_wnorm_zero {d : ℕ} (w : Fin d → ℤ) (h : wnorm1 w = 0) (i : Fin d) : w i = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg ((w i : ℝ)))).1 h i
    (Finset.mem_univ _)
  exact_mod_cast abs_eq_zero.1 this

theorem cy_wnorm_ge_one {d : ℕ} (w : Fin d → ℤ) (h : wnorm1 w ≠ 0) : 1 ≤ wnorm1 w := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra hc; push Not at hc; apply h; simp [wnorm1, hc]
  have h1 : (1 : ℝ) ≤ |(w i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  exact h1.trans (Finset.single_le_sum (f := fun j => |(w j : ℝ)|) (fun j _ => abs_nonneg _)
    (Finset.mem_univ i))

noncomputable def cyW {d : ℕ} (w : Fin d → ℤ) : ℝ := if wnorm1 w = 0 then 0 else 1

theorem cy_wz_xs {d : ℕ} (w : Fin d → ℤ) : wz w (cyxs w) = cyW w := by
  unfold wz cyW
  simp_rw [cy_xss, mul_div_assoc', cy_mul_sign, ← Finset.sum_div]
  change wnorm1 w / wnorm1 w = _
  split_ifs with h
  · rw [h]; simp
  · exact div_self h

theorem cy_wz_le {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (hv : v ∈ partX w) :
    wz w v ≤ cyW w := by
  unfold cyW
  split_ifs with h
  · have : wz w v = 0 := by
      unfold wz; simp [cy_wnorm_zero w h]
    rw [this]
  · linarith [hv.2.2.2, hv.1]

theorem cy_xs_mem {d : ℕ} (w : Fin d → ℤ) : cyxs w ∈ partX w := by
  refine ⟨by rw [cy_xs0], by rw [cy_xs0]; norm_num, fun i => ?_, ?_⟩
  · rw [cy_xs0, cy_xss, sub_zero]
    by_cases h : wnorm1 w = 0
    · rw [h]; simp
    · have h1 := cy_wnorm_ge_one w h
      rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < wnorm1 w), div_le_one (by linarith)]
      have : |(((w i).sign : ℤ) : ℝ)| ≤ 1 := by
        rcases Int.sign_trichotomy (w i) with h2 | h2 | h2 <;> rw [h2] <;> simp
      linarith
  · rw [cy_wz_xs, cy_xs0, sub_zero]; unfold cyW; split_ifs <;> norm_num

theorem cy_wz_comb {d : ℕ} (w : Fin d → ℤ) (a b : ℝ) (x y : Fin (d + 1) → ℝ) :
    wz w (a • x + b • y) = a * wz w x + b * wz w y := by
  unfold wz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring

theorem cy_wz_cont {d : ℕ} (w : Fin d → ℤ) : Continuous (wz w) := by
  unfold wz; fun_prop

def cyF {d : ℕ} (w : Fin d → ℤ) : Set (Fin (d + 1) → ℝ) :=
  {v | v ∈ partX w ∧ v 0 = 0 ∧ wz w v = cyW w}

theorem cy_xs_F {d : ℕ} (w : Fin d → ℤ) : cyxs w ∈ cyF w :=
  ⟨cy_xs_mem w, cy_xs0 w, cy_wz_xs w⟩

theorem cy_partX_convex {d : ℕ} (w : Fin d → ℤ) : Convex ℝ (partX w) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hxz, hxw⟩ := hx
  obtain ⟨hy0, hy1, hyz, hyw⟩ := hy
  have e0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  refine ⟨?_, ?_, fun i => ?_, ?_⟩
  · rw [e0]; positivity
  · rw [e0]; nlinarith
  · have ei : (a • x + b • y) i.succ = a * x i.succ + b * y i.succ := by simp
    rw [ei, e0]
    calc |a * x i.succ + b * y i.succ| ≤ |a * x i.succ| + |b * y i.succ| := abs_add_le _ _
      _ = a * |x i.succ| + b * |y i.succ| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (1 - x 0) + b * (1 - y 0) := by
          have := hxz i; have := hyz i; nlinarith
      _ = 1 - (a * x 0 + b * y 0) := by linear_combination hab
  · rw [cy_wz_comb, e0]
    nlinarith

theorem cy_F_convex {d : ℕ} (w : Fin d → ℤ) : Convex ℝ (cyF w) := by
  intro x hx y hy a b ha hb hab
  refine ⟨cy_partX_convex w hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · simp [hx.2.1, hy.2.1]
  · rw [cy_wz_comb, hx.2.2, hy.2.2, ← add_mul, hab, one_mul]

theorem cy_F_compact {d : ℕ} (w : Fin d → ℤ) : IsCompact (cyF w) := by
  have hc : IsClosed (cyF w) := by
    have : cyF w = {v | 0 ≤ v 0} ∩ {v | v 0 ≤ 1} ∩ (⋂ i : Fin d, {v | |v i.succ| ≤ 1 - v 0}) ∩
        {v | wz w v ≤ 1 - v 0} ∩ {v | v 0 = 0} ∩ {v | wz w v = cyW w} := by
      ext v; simp [cyF, partX, and_assoc]
    rw [this]
    have hw := cy_wz_cont w
    refine (((((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)).inter
      (isClosed_iInter fun i => isClosed_le ?_ ?_)).inter (isClosed_le ?_ ?_)).inter
      (isClosed_eq ?_ ?_)).inter (isClosed_eq ?_ ?_) <;> fun_prop
  refine Metric.isCompact_of_isClosed_isBounded hc ((Metric.isBounded_closedBall (x := 0) (r := 1)).subset ?_)
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro k
  obtain ⟨⟨h0, h1, hz, _⟩, _, _⟩ := hv
  rw [Real.norm_eq_abs]
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [abs_le]; constructor <;> linarith
  · linarith [hz i]

theorem cy_F_extreme {d : ℕ} (w : Fin d → ℤ) : IsExtreme ℝ (partX w) (cyF w) := by
  refine ⟨fun v hv => hv.1, ?_⟩
  intro x hx y hy z hz hseg
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
  have hxl := cy_wz_le w x hx
  have hyl := cy_wz_le w y hy
  have e0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
  have h0 := hz.2.1
  have h1 := hz.2.2
  rw [e0] at h0
  rw [cy_wz_comb] at h1
  have hx0 := hx.1
  have hy0 := hy.1
  have hx0' : x 0 = 0 := by nlinarith
  have hy0' : y 0 = 0 := by nlinarith
  have hW : wz w x = cyW w := by
    have : a * (cyW w - wz w x) + b * (cyW w - wz w y) = 0 := by
      have : cyW w = (a + b) * cyW w := by rw [hab, one_mul]
      linarith
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 hxl), mul_nonneg hb.le (sub_nonneg.2 hyl)]
  exact ⟨hx, hx0', hW⟩

open Classical in
theorem cy_xs_hull {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w)) :
    cyxs w ∈ convexHull ℝ (↑(V0.filter (fun v => v ∈ cyF w)) : Set (Fin (d + 1) → ℝ)) := by
  classical
  have hKM := closure_convexHull_extremePoints (cy_F_compact w) (cy_F_convex w)
  have hsub : (cyF w).extremePoints ℝ ⊆ ↑(V0.filter (fun v => v ∈ cyF w)) := by
    intro v hv
    have h1 := (cy_F_extreme w).extremePoints_subset_extremePoints hv
    rw [← hV] at h1
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨h1, hv.1⟩
  have hcl : IsClosed (convexHull ℝ (↑(V0.filter (fun v => v ∈ cyF w)) : Set (Fin (d + 1) → ℝ))) :=
    (Set.Finite.isCompact_convexHull ℝ (Finset.finite_toSet _)).isClosed
  have : cyF w ⊆ convexHull ℝ (↑(V0.filter (fun v => v ∈ cyF w)) : Set (Fin (d + 1) → ℝ)) := by
    have h2 := closure_minimal (convexHull_mono hsub) hcl
    rwa [hKM] at h2
  exact this (cy_xs_F w)

end ProperEqExtensive.CorB



namespace ProperEqExtensive.CorB
open ProperEqExtensive
variable {yb : Bool}

noncomputable def cybot (d : ℕ) : Fin (d + 1) → ℝ := (Fin.cons (1 : ℝ) (fun _ : Fin d => (0 : ℝ)) : Fin (d + 1) → ℝ)

noncomputable def cyp {d : ℕ} (z : Fin d → ℤ) : Fin (d + 1) → ℝ :=
  (Fin.cons (0 : ℝ) (fun i : Fin d => ((z i : ℤ) : ℝ)) : Fin (d + 1) → ℝ)

theorem cy_seg_eq {n : ℕ} {a b : ℝ} {x y p : Fin n → ℝ} (h : a • x + b • y = p) (k : Fin n) :
    a * x k + b * y k = p k := by
  have := congrFun h k
  simpa using this

theorem cy_ext_cases {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ)
    (hv : v ∈ Set.extremePoints ℝ (partX w)) : v 0 = 0 ∨ v = cybot d := by
  obtain ⟨hX, hext⟩ := hv
  obtain ⟨h0, h1, hz, hw⟩ := hX
  set t := v 0 with ht
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  by_cases ht1 : t = 1
  · right
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [cybot, ← ht, ht1]
    · have := hz i
      rw [ht1, sub_self] at this
      simp [cybot, abs_nonpos_iff.1 this]
  exfalso
  have htp : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht0)
  have htq : t < 1 := lt_of_le_of_ne h1 ht1
  set h := min t (1 - t) / 2 with hh
  have hpos : 0 < h := by positivity
  have hle1 : h ≤ t / 2 := by rw [hh]; have := min_le_left t (1 - t); linarith
  have hle2 : h ≤ (1 - t) / 2 := by rw [hh]; have := min_le_right t (1 - t); linarith
  let s : ℝ → Fin (d + 1) → ℝ := fun a =>
    (Fin.cons (t + a) (fun i : Fin d => v i.succ * ((1 - (t + a)) / (1 - t))) : Fin (d + 1) → ℝ)
  have hs0 : ∀ a, s a 0 = t + a := fun a => by simp [s]
  have hss : ∀ a (i : Fin d), s a i.succ = v i.succ * ((1 - (t + a)) / (1 - t)) := fun a i => by
    simp [s]
  have hwz : ∀ a, wz w (s a) = wz w v * ((1 - (t + a)) / (1 - t)) := fun a => by
    unfold wz; simp_rw [hss, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmem : ∀ a, |a| ≤ h → s a ∈ partX w := by
    intro a ha
    rw [abs_le] at ha
    have hf : 0 ≤ (1 - (t + a)) / (1 - t) := div_nonneg (by linarith) (by linarith)
    have hf' : (1 - t) * ((1 - (t + a)) / (1 - t)) = 1 - (t + a) := by
      field_simp
    refine ⟨by rw [hs0]; linarith, by rw [hs0]; linarith, fun i => ?_, ?_⟩
    · rw [hss, hs0, abs_mul, abs_of_nonneg hf]
      exact (mul_le_mul_of_nonneg_right (hz i) hf).trans_eq hf'
    · rw [hwz, hs0]
      exact (mul_le_mul_of_nonneg_right hw hf).trans_eq hf'
  have hmid : (1 / 2 : ℝ) • s h + (1 / 2 : ℝ) • s (-h) = v := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs0]; rw [← ht]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hss]
      have : (1 - t) ≠ 0 := by linarith
      field_simp
      ring
  have hseg : v ∈ openSegment ℝ (s h) (s (-h)) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  have := hext (hmem h (by rw [abs_of_pos hpos])) (hmem (-h) (by rw [abs_neg, abs_of_pos hpos])) hseg
  have h0' := congrFun this 0
  rw [hs0, ← ht] at h0'
  linarith

theorem cy_p_ext {d : ℕ} (w : Fin d → ℤ) (z : Fin d → ℤ) (hz1 : ∀ i, z i = 1 ∨ z i = -1)
    (hz2 : ∑ i, w i * z i = 0) : cyp z ∈ Set.extremePoints ℝ (partX w) := by
  have hp0 : cyp z 0 = 0 := by simp [cyp]
  have hps : ∀ i, cyp z i.succ = ((z i : ℤ) : ℝ) := fun i => by simp [cyp]
  have hwzp : wz w (cyp z) = 0 := by
    unfold wz; simp_rw [hps]; exact_mod_cast hz2
  have habs : ∀ i, |((z i : ℤ) : ℝ)| = 1 := fun i => by
    rcases hz1 i with h | h <;> rw [h] <;> simp
  refine ⟨⟨by rw [hp0], by rw [hp0]; norm_num, fun i => by rw [hps, hp0, habs]; norm_num,
    by rw [hwzp, hp0]; norm_num⟩, ?_⟩
  intro x1 hx1 x2 hx2 hseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  have e0 := cy_seg_eq he 0
  rw [hp0] at e0
  have hx10 : x1 0 = 0 := by nlinarith [hx1.1, hx2.1]
  have hx20 : x2 0 = 0 := by nlinarith [hx1.1, hx2.1]
  funext k
  refine Fin.cases (by rw [hx10, hp0]) (fun i => ?_) k
  have ei := cy_seg_eq he i.succ
  rw [hps] at ei ⊢
  have b1 := hx1.2.2.1 i
  have b2 := hx2.2.2.1 i
  rw [hx10, sub_zero, abs_le] at b1
  rw [hx20, sub_zero, abs_le] at b2
  rcases hz1 i with h | h <;> rw [h] at ei ⊢ <;> push_cast at ei ⊢ <;> nlinarith

noncomputable def cyk {d : ℕ} (w : Fin d → ℤ) (y : ℝ) : ℝ := y / (3 * (1 + wnorm1 w))

theorem cy_k_bounds {d : ℕ} (w : Fin d → ℤ) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ cyk w y ∧ cyk w y ≤ 1 / 3 := by
  have hn := cy_wnorm_nonneg w
  unfold cyk
  constructor
  · positivity
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem cy_U {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (y : ℝ) :
    partU w v y = -(1 / 2) * v 0 + wz w v + cyk w y * (1 - wz w v - 2 * v 0) := by
  simp [partU, partUtilde, partDelta, cyk]

theorem cy_U_F {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (hv : v ∈ cyF w) (y : ℝ) :
    partU w v y = cyW w + cyk w y * (1 - cyW w) := by
  rw [cy_U, hv.2.1, hv.2.2]; ring

theorem cy_U_lt {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) (hv : v ∈ partX w)
    (hF : v ∉ cyF w) (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    partU w v y < cyW w + cyk w y * (1 - cyW w) := by
  rw [cy_U]
  obtain ⟨k0, k1⟩ := cy_k_bounds w y hy0 hy1
  have hle := cy_wz_le w v hv
  have h0 := hv.1
  by_cases hv0 : v 0 = 0
  · have hlt : wz w v < cyW w := by
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exact absurd ⟨hv, hv0, h⟩ hF
    rw [hv0]; nlinarith
  · have hp : 0 < v 0 := lt_of_le_of_ne h0 (Ne.symm hv0)
    nlinarith

theorem cy_U_p {d : ℕ} (w : Fin d → ℤ) (z : Fin d → ℤ) (hz2 : ∑ i, w i * z i = 0) (y : ℝ) :
    partU w (cyp z) y = cyk w y := by
  have hp0 : cyp z 0 = 0 := by simp [cyp]
  have hwzp : wz w (cyp z) = 0 := by
    unfold wz; simp [cyp]; exact_mod_cast hz2
  rw [cy_U, hp0, hwzp]; ring

theorem cy_U_bot {d : ℕ} (w : Fin d → ℤ) (y : ℝ) :
    partU w (cybot d) y = -(1 / 2) - cyk w y := by
  have h0 : cybot d 0 = 1 := by simp [cybot]
  have hw : wz w (cybot d) = 0 := by unfold wz; simp [cybot]
  rw [cy_U, h0, hw]; ring

theorem cy_U_diff {d : ℕ} (w : Fin d → ℤ) (v : Fin (d + 1) → ℝ) :
    partU w v 1 - partU w v 0 = cyk w 1 * (1 - wz w v - 2 * v 0) := by
  rw [cy_U, cy_U]; simp [cyk]

end ProperEqExtensive.CorB



namespace ProperEqExtensive.CorB
open ProperEqExtensive
variable {yb : Bool}

theorem cy_exp2 {S : Fin 2 → Type} [∀ i, Fintype (S i)] (G : NFGame (Fin 2) S) (i : Fin 2)
    (π : ∀ j, S j → ℝ) :
    G.expUtil i π = ∑ a : S 0, ∑ b : S 1, π 0 a * π 1 b * G.u i ((piFinTwoEquiv S).symm (a, b)) := by
  unfold NFGame.expUtil
  rw [← Fintype.sum_prod_type' (f := fun a b => π 0 a * π 1 b * G.u i ((piFinTwoEquiv S).symm (a, b)))]
  have h := Fintype.sum_equiv (piFinTwoEquiv S) (fun s => (∏ j, π j (s j)) * G.u i s)
    (fun p => π 0 p.1 * π 1 p.2 * G.u i ((piFinTwoEquiv S).symm (p.1, p.2)))
    (fun s => by
      have : (piFinTwoEquiv S).symm ((piFinTwoEquiv S) s) = s := Equiv.symm_apply_apply _ _
      simp only [Fin.prod_univ_two]
      rw [show ((piFinTwoEquiv S s).1, (piFinTwoEquiv S s).2) = piFinTwoEquiv S s from rfl, this]
      rfl)
  convert h using 2
  ext x; simp

theorem cy_dev0 {S : Fin 2 → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (G : NFGame (Fin 2) S) (π : ∀ j, S j → ℝ) (a : S 0) :
    G.devUtil 0 a π = ∑ b : S 1, π 1 b * G.u 0 ((piFinTwoEquiv S).symm (a, b)) := by
  unfold NFGame.devUtil
  rw [cy_exp2]
  simp only [Function.update_self]
  simp [pureMixed, ite_mul]

theorem cy_dev1 {S : Fin 2 → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (G : NFGame (Fin 2) S) (π : ∀ j, S j → ℝ) (b : S 1) :
    G.devUtil 1 b π = ∑ a : S 0, π 0 a * G.u 1 ((piFinTwoEquiv S).symm (a, b)) := by
  unfold NFGame.devUtil
  rw [cy_exp2]
  simp only [Function.update_self]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [pureMixed, mul_ite]

end ProperEqExtensive.CorB



namespace ProperEqExtensive.CorB
open ProperEqExtensive
variable {yb : Bool}
open Classical

def cyev {d : ℕ} (b : Fin (partDims d 1) → ℝ) : ℝ := b ⟨0, by simp [partDims]⟩

theorem cy_memV1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (s : Fin 1 → ℝ) :
    s ∈ (partGame w V0).V 1 ↔ s = (fun _ => 0) ∨ s = (fun _ => 1) := by
  show s ∈ (({fun _ => 0, fun _ => 1}) : Finset (Fin 1 → ℝ)) ↔ _
  simp

def cyy0 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) : ↥((partGame w V0).V 1) :=
  ⟨fun _ => 0, (cy_memV1 w V0 _).2 (Or.inl rfl)⟩

def cyy1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) : ↥((partGame w V0).V 1) :=
  ⟨fun _ => 1, (cy_memV1 w V0 _).2 (Or.inr rfl)⟩

theorem cy_y_cases {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (b : ↥((partGame w V0).V 1)) : b = cyy0 w V0 ∨ b = cyy1 w V0 := by
  rcases (cy_memV1 w V0 b.1).1 b.2 with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

theorem cy_y01 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) : cyy0 w V0 ≠ cyy1 w V0 := by
  intro h
  have := congrArg (fun b : ↥((partGame w V0).V 1) => cyev b.1) h
  simp [cyy0, cyy1, cyev] at this

theorem cy_sum1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (f : ↥((partGame w V0).V 1) → ℝ) : ∑ b, f b = f (cyy0 w V0) + f (cyy1 w V0) := by
  have huniv : (Finset.univ : Finset ↥((partGame w V0).V 1)) = {cyy0 w V0, cyy1 w V0} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact cy_y_cases w V0 b
  rw [huniv, Finset.sum_pair (cy_y01 w V0)]

theorem cy_u {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (i : Fin 2)
    (a : ↥((partGame w V0).V 0)) (b : ↥((partGame w V0).V 1)) :
    (partGame w V0).toNF.u i ((piFinTwoEquiv _).symm (a, b)) = partU w a.1 (cyev b.1) := rfl

noncomputable def cyq (yb : Bool) (ε : ℝ) : ℝ := if yb then 1 / (1 + ε) else ε / (1 + ε)

theorem cyq_bounds (yb : Bool) (ε : ℝ) (hε : 0 < ε) : 0 < cyq yb ε ∧ cyq yb ε < 1 := by
  unfold cyq
  cases yb
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  · simp only [if_true]
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩

noncomputable def cyV {d : ℕ} (w : Fin d → ℤ) (yb : Bool) (ε : ℝ) (v : Fin (d + 1) → ℝ) : ℝ :=
  (1 - cyq yb ε) * partU w v 0 + cyq yb ε * partU w v 1

noncomputable def cyrank {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (yb : Bool) (ε : ℝ)
    (a : ↥((partGame w V0).V 0)) : ℕ :=
  ((Finset.univ.image (fun a' : ↥((partGame w V0).V 0) => cyV w yb ε a'.1)).filter
    (fun t => cyV w yb ε a.1 < t)).card

noncomputable def cyraw {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (yb : Bool)
    (μ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ) (a : ↥((partGame w V0).V 0)) : ℝ :=
  if a.1 ∈ cyF w then μ a.1 + ε else ε ^ (cyrank w V0 yb ε a + 1)

noncomputable def cyπ0 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (yb : Bool)
    (μ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ) (a : ↥((partGame w V0).V 0)) : ℝ :=
  cyraw w V0 yb μ ε a / ∑ a', cyraw w V0 yb μ ε a'

noncomputable def cyπ1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (yb : Bool) (ε : ℝ)
    (b : ↥((partGame w V0).V 1)) : ℝ :=
  if cyev b.1 = 1 then cyq yb ε else 1 - cyq yb ε

noncomputable def cyπ {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (yb : Bool)
    (μ : (Fin (d + 1) → ℝ) → ℝ) (ε : ℝ) : ∀ i, ↥((partGame w V0).V i) → ℝ :=
  (piFinTwoEquiv (fun i => ↥((partGame w V0).V i) → ℝ)).symm (cyπ0 w V0 yb μ ε, cyπ1 w V0 yb ε)

theorem cyπ_0 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (μ) (ε : ℝ) :
    cyπ w V0 yb μ ε 0 = cyπ0 w V0 yb μ ε := rfl

theorem cyπ_1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (μ) (ε : ℝ) :
    cyπ w V0 yb μ ε 1 = cyπ1 w V0 yb ε := rfl

theorem cy_π1_y0 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (ε : ℝ) :
    cyπ1 w V0 yb ε (cyy0 w V0) = 1 - cyq yb ε := by simp [cyπ1, cyy0, cyev]

theorem cy_π1_y1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (ε : ℝ) :
    cyπ1 w V0 yb ε (cyy1 w V0) = cyq yb ε := by simp [cyπ1, cyy1, cyev]

theorem cy_dev0' {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (μ) (ε : ℝ)
    (a : ↥((partGame w V0).V 0)) :
    (partGame w V0).toNF.devUtil 0 a (cyπ w V0 yb μ ε) = cyV w yb ε a.1 := by
  rw [cy_dev0, cy_sum1]
  simp only [cy_u, cyπ_1, cy_π1_y0, cy_π1_y1, cyV]
  simp [cyy0, cyy1, cyev]

theorem cy_dev1' {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (μ) (ε : ℝ)
    (b : ↥((partGame w V0).V 1)) :
    (partGame w V0).toNF.devUtil 1 b (cyπ w V0 yb μ ε) =
      ∑ a, cyπ0 w V0 yb μ ε a * partU w a.1 (cyev b.1) := by
  rw [cy_dev1]
  rfl



theorem cy_V_lt_of {d : ℕ} (w : Fin d → ℤ) (ε : ℝ) (hε : 0 < ε) (v v' : Fin (d + 1) → ℝ)
    (h0 : partU w v' 0 < partU w v 0) (h1 : partU w v' 1 < partU w v 1) : cyV w yb ε v' < cyV w yb ε v := by
  unfold cyV
  obtain ⟨q0, q1⟩ := cyq_bounds yb ε hε
  have e1 : 0 < 1 - cyq yb ε := by linarith
  nlinarith [mul_lt_mul_of_pos_left h0 e1, mul_lt_mul_of_pos_left h1 q0]

theorem cy_V_F_lt {d : ℕ} (w : Fin d → ℤ) (ε : ℝ) (hε : 0 < ε) (v v' : Fin (d + 1) → ℝ)
    (hv : v ∈ cyF w) (hv' : v' ∈ partX w) (hF : v' ∉ cyF w) : cyV w yb ε v' < cyV w yb ε v := by
  apply cy_V_lt_of w ε hε
  · rw [cy_U_F w v hv]; exact cy_U_lt w v' hv' hF 0 le_rfl zero_le_one
  · rw [cy_U_F w v hv]; exact cy_U_lt w v' hv' hF 1 zero_le_one le_rfl

theorem cy_V_F_eq {d : ℕ} (w : Fin d → ℤ) (ε : ℝ) (v v' : Fin (d + 1) → ℝ)
    (hv : v ∈ cyF w) (hv' : v' ∈ cyF w) : cyV w yb ε v' = cyV w yb ε v := by
  unfold cyV; rw [cy_U_F w v hv, cy_U_F w v hv, cy_U_F w v' hv', cy_U_F w v' hv']

theorem cy_V_bot_p {d : ℕ} (w : Fin d → ℤ) (ε : ℝ) (hε : 0 < ε) (z : Fin d → ℤ)
    (hz2 : ∑ i, w i * z i = 0) : cyV w yb ε (cybot d) < cyV w yb ε (cyp z) := by
  apply cy_V_lt_of w ε hε
  · rw [cy_U_bot, cy_U_p w z hz2]; have := (cy_k_bounds w 0 le_rfl zero_le_one).1; linarith
  · rw [cy_U_bot, cy_U_p w z hz2]; have := (cy_k_bounds w 1 zero_le_one le_rfl).1; linarith

end ProperEqExtensive.CorB



namespace ProperEqExtensive.CorB
open ProperEqExtensive
variable {yb : Bool}
open Classical

theorem cy_inX {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (a : ↥((partGame w V0).V 0)) : a.1 ∈ Set.extremePoints ℝ (partX w) := by
  have : a.1 ∈ (V0 : Set (Fin (d + 1) → ℝ)) := a.2
  rwa [hV] at this

theorem cy_rank_lt {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ)) (ε : ℝ)
    (a a' : ↥((partGame w V0).V 0)) (h : cyV w yb ε a.1 < cyV w yb ε a'.1) :
    cyrank w V0 yb ε a' < cyrank w V0 yb ε a := by
  unfold cyrank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨cyV w yb ε a'.1, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_image.2 ⟨a', Finset.mem_univ _, rfl⟩, h⟩
    · rw [Finset.mem_filter]; exact fun h' => lt_irrefl _ h'.2
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, h.trans ht.2⟩

theorem cy_top_max {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w)) (ε : ℝ) (hε : 0 < ε)
    (a a' : ↥((partGame w V0).V 0)) (ha : a.1 ∈ cyF w) : ¬ cyV w yb ε a.1 < cyV w yb ε a'.1 := by
  intro h
  by_cases ha' : a'.1 ∈ cyF w
  · rw [cy_V_F_eq w ε a.1 a'.1 ha ha'] at h; exact lt_irrefl _ h
  · exact lt_asymm h (cy_V_F_lt w ε hε a.1 a'.1 ha (cy_inX w V0 hV a').1 ha')

theorem cy_rank_pos {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w)) (ε : ℝ) (hε : 0 < ε)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (a : ↥((partGame w V0).V 0)) (ha : a.1 ∉ cyF w) : 1 ≤ cyrank w V0 yb ε a := by
  obtain ⟨aT, haT⟩ := hT
  have hlt := cy_V_F_lt (yb := yb) w ε hε aT.1 a.1 haT (cy_inX w V0 hV a).1 ha
  unfold cyrank
  apply Finset.card_pos.2
  exact ⟨cyV w yb ε aT.1, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨aT, Finset.mem_univ _, rfl⟩, hlt⟩⟩

theorem cy_raw_pos {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v) (ε : ℝ) (hε : 0 < ε)
    (a : ↥((partGame w V0).V 0)) : 0 < cyraw w V0 yb μ ε a := by
  unfold cyraw
  split_ifs with h
  · have := hμ0 a.1 a.2 h; linarith
  · positivity

theorem cy_raw_le {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (a a' : ↥((partGame w V0).V 0)) (h : cyV w yb ε a.1 < cyV w yb ε a'.1) :
    cyraw w V0 yb μ ε a ≤ ε * cyraw w V0 yb μ ε a' := by
  have ha : a.1 ∉ cyF w := fun haF => cy_top_max w V0 hV ε hε0 a a' haF h
  have hr := cy_rank_pos (yb := yb) w V0 hV ε hε0 hT a ha
  unfold cyraw
  rw [if_neg ha]
  split_ifs with ha'
  · have hμ := hμ0 a'.1 a'.2 ha'
    calc ε ^ (cyrank w V0 yb ε a + 1) = ε * ε ^ (cyrank w V0 yb ε a) := by ring
      _ ≤ ε * ε := mul_le_mul_of_nonneg_left
          (pow_le_of_le_one hε0.le hε1 (by omega)) hε0.le
      _ ≤ ε * (μ a'.1 + ε) := by nlinarith
  · have := cy_rank_lt w V0 ε a a' h
    calc ε ^ (cyrank w V0 yb ε a + 1) ≤ ε ^ (cyrank w V0 yb ε a' + 2) :=
          pow_le_pow_of_le_one hε0.le hε1 (by omega)
      _ = ε * ε ^ (cyrank w V0 yb ε a' + 1) := by ring

theorem cy_sum_pos {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w) (ε : ℝ) (hε : 0 < ε) :
    0 < ∑ a, cyraw w V0 yb μ ε a := by
  obtain ⟨aT, _⟩ := hT
  exact Finset.sum_pos (fun a _ => cy_raw_pos w V0 μ hμ0 ε hε a) ⟨aT, Finset.mem_univ _⟩

theorem cy_BR0 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (partGame w V0).toNF.IsEpsProperBR ε 0 (cyπ w V0 yb μ ε) := by
  have hS := cy_sum_pos (yb := yb) w V0 μ hμ0 hT ε hε0
  refine ⟨⟨fun a => ?_, ?_⟩, fun a a' h => ?_⟩
  · rw [cyπ_0]; exact div_pos (cy_raw_pos w V0 μ hμ0 ε hε0 a) hS
  · rw [cyπ_0]; unfold cyπ0; rw [← Finset.sum_div, div_self hS.ne']
  · rw [cy_dev0', cy_dev0'] at h
    rw [cyπ_0]; unfold cyπ0
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (cy_raw_le w V0 hV μ hμ0 hT ε hε0 hε1 a a' h) hS.le

theorem cy_D {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (z : Fin d → ℤ) (hz1 : ∀ i, z i = 1 ∨ z i = -1) (hz2 : ∑ i, w i * z i = 0)
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∑ a, cyπ0 w V0 true μ ε a * partU w a.1 0 ≤ ∑ a, cyπ0 w V0 true μ ε a * partU w a.1 1 := by
  have hS := cy_sum_pos (yb := true) w V0 μ hμ0 hT ε hε0
  set raw := cyraw w V0 true μ ε with hraw
  have hpV : cyp z ∈ V0 := by
    have : cyp z ∈ (V0 : Set (Fin (d + 1) → ℝ)) := by rw [hV]; exact cy_p_ext w z hz1 hz2
    exact this
  let pS : ↥((partGame w V0).V 0) := ⟨cyp z, hpV⟩
  have hp0 : cyp z 0 = 0 := by simp [cyp]
  have hpw : wz w (cyp z) = 0 := by unfold wz; simp [cyp]; exact_mod_cast hz2
  have hb0 : cybot d 0 = 1 := by simp [cybot]
  have hbw : wz w (cybot d) = 0 := by unfold wz; simp [cybot]
  let g : (Fin (d + 1) → ℝ) → ℝ := fun v => 1 - wz w v - 2 * v 0
  have hpt : ∀ a : ↥((partGame w V0).V 0),
      (if a = pS then raw a else 0) - (if a.1 = cybot d then raw a else 0) ≤ raw a * g a.1 := by
    intro a
    have hra := cy_raw_pos (yb := true) w V0 μ hμ0 ε hε0 a
    rcases cy_ext_cases w a.1 (cy_inX w V0 hV a) with h0 | hb
    · have hnb : a.1 ≠ cybot d := fun h => by rw [h, hb0] at h0; norm_num at h0
      rw [if_neg hnb, sub_zero]
      split_ifs with hap
      · rw [hap]; simp only [g, pS, hp0, hpw]; norm_num
      · have hX := (cy_inX w V0 hV a).1
        have : 0 ≤ g a.1 := by
          simp only [g, h0]; have := hX.2.2.2; rw [h0] at this; linarith
        positivity
    · have hnp : a ≠ pS := fun h => by
        have e : cybot d = cyp z := hb.symm.trans (congrArg Subtype.val h)
        have := congrFun e 0
        rw [hb0, hp0] at this; norm_num at this
      rw [if_neg hnp]
      split_ifs with hb'
      · simp only [g, hb, hbw, hb0]; linarith
      · exact absurd hb hb'
  have hsum1 : ∑ a, (if a = pS then raw a else 0) = raw pS := by
    rw [Finset.sum_ite_eq']; simp
  have hsum2 : ∑ a : ↥((partGame w V0).V 0), (if a.1 = cybot d then raw a else 0) ≤ ε * raw pS := by
    by_cases hbV : cybot d ∈ V0
    · let bS : ↥((partGame w V0).V 0) := ⟨cybot d, hbV⟩
      have : ∀ a : ↥((partGame w V0).V 0), (if a.1 = cybot d then raw a else 0) =
          (if a = bS then raw a else 0) := fun a => by
        congr 1; exact propext ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
      rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      exact cy_raw_le (yb := true) w V0 hV μ hμ0 hT ε hε0 hε1 bS pS (cy_V_bot_p w ε hε0 z hz2)
    · have : ∀ a : ↥((partGame w V0).V 0), (if a.1 = cybot d then raw a else 0) = 0 := fun a => by
        rw [if_neg]; intro h; exact hbV (h ▸ a.2)
      rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_const_zero]
      exact mul_nonneg hε0.le (cy_raw_pos (yb := true) w V0 μ hμ0 ε hε0 pS).le
  have hmain : 0 ≤ ∑ a, raw a * g a.1 := by
    have h1 := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpt a)
    rw [Finset.sum_sub_distrib, hsum1] at h1
    have hpos := (cy_raw_pos (yb := true) w V0 μ hμ0 ε hε0 pS).le
    nlinarith
  have hk := (cy_k_bounds w 1 zero_le_one le_rfl).1
  rw [← sub_nonneg, ← Finset.sum_sub_distrib]
  have : ∀ a : ↥((partGame w V0).V 0), cyπ0 w V0 true μ ε a * partU w a.1 1 - cyπ0 w V0 true μ ε a * partU w a.1 0
      = (cyk w 1 / ∑ a', raw a') * (raw a * g a.1) := fun a => by
    have hd := cy_U_diff w (a.1 : Fin (d + 1) → ℝ)
    rw [← mul_sub, hd]; unfold cyπ0; simp only [g, hraw]; field_simp
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.mul_sum]
  exact mul_nonneg (div_nonneg hk hS.le) hmain

theorem cy_BR1 {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (z : Fin d → ℤ) (hz1 : ∀ i, z i = 1 ∨ z i = -1) (hz2 : ∑ i, w i * z i = 0)
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (partGame w V0).toNF.IsEpsProperBR ε 1 (cyπ w V0 true μ ε) := by
  have hD := cy_D w V0 hV z hz1 hz2 μ hμ0 hT ε hε0 hε1
  have e0 : cyev (cyy0 w V0).1 = 0 := by simp [cyev, cyy0]
  have e1 : cyev (cyy1 w V0).1 = 1 := by simp [cyev, cyy1]
  refine ⟨⟨fun b => ?_, ?_⟩, fun b b' h => ?_⟩
  · rw [cyπ_1]; unfold cyπ1
    have hq := cyq_bounds true ε hε0
    split_ifs
    · exact hq.1
    · linarith [hq.2]
  · rw [cyπ_1, cy_sum1, cy_π1_y0, cy_π1_y1]; ring
  · rw [cy_dev1', cy_dev1'] at h
    rw [cyπ_1]
    rcases cy_y_cases w V0 b with rfl | rfl <;> rcases cy_y_cases w V0 b' with rfl | rfl
    · exact absurd h (lt_irrefl _)
    · rw [cy_π1_y0, cy_π1_y1]; apply le_of_eq; simp only [cyq, if_true]; field_simp; ring
    · rw [e0, e1] at h; exact absurd hD (not_le.2 h)
    · exact absurd h (lt_irrefl _)

theorem cy_eq {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (z : Fin d → ℤ) (hz1 : ∀ i, z i = 1 ∨ z i = -1) (hz2 : ∑ i, w i * z i = 0)
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (partGame w V0).toNF.IsEpsProperEq ε (cyπ w V0 true μ ε) := by
  intro i
  fin_cases i
  · exact cy_BR0 w V0 hV μ hμ0 hT ε hε0 hε1
  · exact cy_BR1 w V0 hV z hz1 hz2 μ hμ0 hT ε hε0 hε1

end ProperEqExtensive.CorB



namespace ProperEqExtensive.CorB
open ProperEqExtensive
variable {yb : Bool}
open Classical

end ProperEqExtensive.CorB



namespace ProperEqExtensive.CorB
open ProperEqExtensive
open Classical

theorem cy_eps_tendsto : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + 2)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => (t : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h

theorem cy_bot_ext {d : ℕ} (w : Fin d → ℤ) : cybot d ∈ Set.extremePoints ℝ (partX w) := by
  have hb0 : cybot d 0 = 1 := by simp [cybot]
  have hbs : ∀ i : Fin d, cybot d i.succ = 0 := fun i => by simp [cybot]
  have hbw : wz w (cybot d) = 0 := by unfold wz; simp [hbs]
  refine ⟨⟨by rw [hb0]; norm_num, by rw [hb0], fun i => by rw [hbs, hb0]; norm_num,
    by rw [hbw, hb0]; norm_num⟩, ?_⟩
  intro x1 hx1 x2 hx2 hseg
  obtain ⟨a, b, ha, hb, hab, he⟩ := hseg
  have e0 := cy_seg_eq he 0
  rw [hb0] at e0
  have hx10 : x1 0 = 1 := by nlinarith [hx1.2.1, hx2.2.1]
  funext k
  refine Fin.cases (by rw [hx10, hb0]) (fun i => ?_) k
  have := hx1.2.2.1 i
  rw [hx10, sub_self] at this
  rw [hbs, abs_nonpos_iff.1 this]

theorem cy_W_one {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) : cyW w = 1 := by
  unfold cyW
  rw [if_neg]
  intro h
  exact hw0 (funext fun i => cy_wnorm_zero w h i)

theorem cy_wnorm_one {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) : 1 ≤ wnorm1 w := by
  apply cy_wnorm_ge_one
  intro h
  exact hw0 (funext fun i => cy_wnorm_zero w h i)

/-- In a no-instance, every vertex at `t = 0` outside the optimal face has `⟨w,z⟩ ≤ -1`. -/
theorem cy_rest_wz {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (hno : ¬ HasPartition w)
    (v : Fin (d + 1) → ℝ) (hv : v ∈ Set.extremePoints ℝ (partX w)) (h0 : v 0 = 0) (hF : v ∉ cyF w) :
    wz w v ≤ -1 ∧ -wnorm1 w ≤ wz w v := by
  have hX := hv.1
  have hle : wz w v ≤ 1 := by have := hX.2.2.2; rw [h0] at this; linarith
  have hlt : wz w v < 1 := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd ⟨hX, h0, by rw [h, cy_W_one w hw0]⟩ hF
  have hpm := Sec3.partX_vertex_pm1 w v hv h0 hlt
  let z : Fin d → ℤ := fun i => if v i.succ = 1 then 1 else -1
  have hz : ∀ i, (z i : ℝ) = v i.succ := fun i => by
    simp only [z]
    rcases hpm i with h | h
    · rw [if_pos h, h]; norm_num
    · rw [if_neg (by rw [h]; norm_num), h]; norm_num
  have hwz : wz w v = ((∑ i, w i * z i : ℤ) : ℝ) := by
    unfold wz; push_cast; simp_rw [hz]
  have hne : ∑ i, w i * z i ≠ 0 := by
    intro h
    apply hno
    refine ⟨z, fun i => ?_, h⟩
    simp only [z]; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rw [hwz] at hlt ⊢
    have : ∑ i, w i * z i < 1 := by exact_mod_cast hlt
    have : ∑ i, w i * z i ≤ -1 := by omega
    exact_mod_cast this
  · have hab : |wz w v| ≤ wnorm1 w := by
      unfold wz wnorm1
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      have : |v i.succ| ≤ 1 := by have := hX.2.2.1 i; rw [h0] at this; linarith
      nlinarith [abs_nonneg ((w i : ℝ))]
    linarith [neg_abs_le (wz w v)]

theorem cy_V_rest_bot {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (hno : ¬ HasPartition w)
    (ε : ℝ) (hε : 0 < ε) (v : Fin (d + 1) → ℝ) (hv : v ∈ Set.extremePoints ℝ (partX w))
    (h0 : v 0 = 0) (hF : v ∉ cyF w) : cyV w false ε v < cyV w false ε (cybot d) := by
  obtain ⟨hw1, -⟩ := cy_rest_wz w hw0 hno v hv h0 hF
  have hn := cy_wnorm_one w hw0
  have hk0 : cyk w 0 = 0 := by simp [cyk]
  have hk1 : cyk w 1 ≤ 1 / 6 := by
    unfold cyk; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hk1' : 0 ≤ cyk w 1 := (cy_k_bounds w 1 zero_le_one le_rfl).1
  have e0 : partU w v 0 < partU w (cybot d) 0 := by
    rw [cy_U, cy_U_bot, h0, hk0]; linarith
  have e1 : partU w v 1 ≤ partU w (cybot d) 1 := by
    rw [cy_U, cy_U_bot, h0]; nlinarith
  unfold cyV
  obtain ⟨q0, q1⟩ := cyq_bounds false ε hε
  have e1' : 0 < 1 - cyq false ε := by linarith
  nlinarith [mul_lt_mul_of_pos_left e0 e1', mul_le_mul_of_nonneg_left e1 q0.le]

theorem cy_Dn {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (hno : ¬ HasPartition w)
    (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : ε * (Fintype.card ↥((partGame w V0).V 0) : ℝ) * (1 + wnorm1 w) < 1) :
    ∑ a, cyπ0 w V0 false μ ε a * partU w a.1 1 < ∑ a, cyπ0 w V0 false μ ε a * partU w a.1 0 := by
  have hS := cy_sum_pos (yb := false) w V0 μ hμ0 hT ε hε0
  set raw := cyraw w V0 false μ ε with hraw
  have hbV : cybot d ∈ V0 := by
    have : cybot d ∈ (V0 : Set (Fin (d + 1) → ℝ)) := by rw [hV]; exact cy_bot_ext w
    exact this
  let bS : ↥((partGame w V0).V 0) := ⟨cybot d, hbV⟩
  have hb0 : cybot d 0 = 1 := by simp [cybot]
  have hbw : wz w (cybot d) = 0 := by unfold wz; simp [cybot]
  have hbF : cybot d ∉ cyF w := fun h => by have := h.2.1; rw [hb0] at this; norm_num at this
  let g : (Fin (d + 1) → ℝ) → ℝ := fun v => 1 - wz w v - 2 * v 0
  set r := raw bS with hr
  have hrpos : 0 < r := cy_raw_pos (yb := false) w V0 μ hμ0 ε hε0 bS
  set c := ε * r * (1 + wnorm1 w) with hc
  have hn := cy_wnorm_nonneg w
  have hc0 : 0 ≤ c := by positivity
  have hpt : ∀ a : ↥((partGame w V0).V 0),
      raw a * g a.1 ≤ (if a = bS then -r - c else 0) + c := by
    intro a
    have hra := cy_raw_pos (yb := false) w V0 μ hμ0 ε hε0 a
    by_cases hab : a = bS
    · rw [if_pos hab, hab]; simp only [g, bS, hbw, hb0]; rw [← hr]; linarith
    · rw [if_neg hab, zero_add]
      rcases cy_ext_cases w a.1 (cy_inX w V0 hV a) with h0 | hb
      · by_cases haF : a.1 ∈ cyF w
        · have : g a.1 = 0 := by simp only [g, haF.2.1, haF.2.2, cy_W_one w hw0]; ring
          rw [this, mul_zero]; exact hc0
        · obtain ⟨hw1, hwl⟩ := cy_rest_wz w hw0 hno a.1 (cy_inX w V0 hV a) h0 haF
          have hle := cy_raw_le (yb := false) w V0 hV μ hμ0 hT ε hε0 hε1 a bS
            (cy_V_rest_bot w hw0 hno ε hε0 a.1 (cy_inX w V0 hV a) h0 haF)
          have hg0 : 0 ≤ g a.1 := by simp only [g, h0]; linarith
          have hg1 : g a.1 ≤ 1 + wnorm1 w := by simp only [g, h0]; linarith
          calc raw a * g a.1 ≤ (ε * r) * (1 + wnorm1 w) :=
                mul_le_mul hle hg1 hg0 (by positivity)
            _ = c := by rw [hc]
      · exact absurd (Subtype.ext hb) hab
  have hsum : ∑ a, raw a * g a.1 < 0 := by
    have h1 := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => hpt a)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1
    simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have : (Fintype.card ↥((partGame w V0).V 0) : ℝ) * c < r := by
      rw [hc]; nlinarith
    linarith
  have hk := cy_k_bounds w 1 zero_le_one le_rfl
  have hkpos : 0 < cyk w 1 := by unfold cyk; have := cy_wnorm_nonneg w; positivity
  rw [← sub_neg, ← Finset.sum_sub_distrib]
  have : ∀ a : ↥((partGame w V0).V 0), cyπ0 w V0 false μ ε a * partU w a.1 1 -
      cyπ0 w V0 false μ ε a * partU w a.1 0 = (cyk w 1 / ∑ a', raw a') * (raw a * g a.1) := fun a => by
    have hd := cy_U_diff w (a.1 : Fin (d + 1) → ℝ)
    rw [← mul_sub, hd]; unfold cyπ0; simp only [g, hraw]; field_simp
  rw [Finset.sum_congr rfl (fun a _ => this a), ← Finset.mul_sum]
  exact mul_neg_of_pos_of_neg (div_pos hkpos hS) hsum

theorem cy_BR1n {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (hno : ¬ HasPartition w)
    (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : ε * (Fintype.card ↥((partGame w V0).V 0) : ℝ) * (1 + wnorm1 w) < 1) :
    (partGame w V0).toNF.IsEpsProperBR ε 1 (cyπ w V0 false μ ε) := by
  have hD := cy_Dn w hw0 hno V0 hV μ hμ0 hT ε hε0 hε1 hsmall
  have e0 : cyev (cyy0 w V0).1 = 0 := by simp [cyev, cyy0]
  have e1 : cyev (cyy1 w V0).1 = 1 := by simp [cyev, cyy1]
  refine ⟨⟨fun b => ?_, ?_⟩, fun b b' h => ?_⟩
  · rw [cyπ_1]; unfold cyπ1
    have hq := cyq_bounds false ε hε0
    split_ifs
    · exact hq.1
    · linarith [hq.2]
  · rw [cyπ_1, cy_sum1, cy_π1_y0, cy_π1_y1]; ring
  · rw [cy_dev1', cy_dev1'] at h
    rw [cyπ_1]
    rcases cy_y_cases w V0 b with rfl | rfl <;> rcases cy_y_cases w V0 b' with rfl | rfl
    · exact absurd h (lt_irrefl _)
    · rw [e0, e1] at h; exact absurd hD (not_lt.2 h.le)
    · rw [cy_π1_y0, cy_π1_y1]; apply le_of_eq; simp only [cyq, Bool.false_eq_true, if_false]
      field_simp; ring
    · exact absurd h (lt_irrefl _)

theorem cy_eqn {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (hno : ¬ HasPartition w)
    (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (μ : (Fin (d + 1) → ℝ) → ℝ) (hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v)
    (hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : ε * (Fintype.card ↥((partGame w V0).V 0) : ℝ) * (1 + wnorm1 w) < 1) :
    (partGame w V0).toNF.IsEpsProperEq ε (cyπ w V0 false μ ε) := by
  intro i
  fin_cases i
  · exact cy_BR0 w V0 hV μ hμ0 hT ε hε0 hε1
  · exact cy_BR1n w hw0 hno V0 hV μ hμ0 hT ε hε0 hε1 hsmall

open Classical in
theorem cy_hull {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (xs : Fin (d + 1) → ℝ) (hxs : xs ∈ cyF w) :
    xs ∈ convexHull ℝ (↑(V0.filter (fun v => v ∈ cyF w)) : Set (Fin (d + 1) → ℝ)) := by
  classical
  have hKM := closure_convexHull_extremePoints (cy_F_compact w) (cy_F_convex w)
  have hsub : (cyF w).extremePoints ℝ ⊆ ↑(V0.filter (fun v => v ∈ cyF w)) := by
    intro v hv
    have h1 := (cy_F_extreme w).extremePoints_subset_extremePoints hv
    rw [← hV] at h1
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨h1, hv.1⟩
  have hcl : IsClosed (convexHull ℝ (↑(V0.filter (fun v => v ∈ cyF w)) : Set (Fin (d + 1) → ℝ))) :=
    (Set.Finite.isCompact_convexHull ℝ (Finset.finite_toSet _)).isClosed
  have : cyF w ⊆ convexHull ℝ (↑(V0.filter (fun v => v ∈ cyF w)) : Set (Fin (d + 1) → ℝ)) := by
    have h2 := closure_minimal (convexHull_mono hsub) hcl
    rwa [hKM] at h2
  exact this hxs

theorem cyq_tendsto (yb : Bool) (εt : ℕ → ℝ) (hεpos : ∀ t, 0 < εt t) (hεlim : Tendsto εt atTop (𝓝 0)) :
    Tendsto (fun t => cyq yb (εt t)) atTop (𝓝 (if yb then 1 else 0)) := by
  cases yb
  · simp only [cyq, Bool.false_eq_true, if_false]
    have h : Tendsto (fun t => εt t / (1 + εt t)) atTop (𝓝 (0 / (1 + 0))) :=
      hεlim.div (tendsto_const_nhds.add hεlim) (by norm_num)
    rwa [zero_div] at h
  · simp only [cyq, if_true]
    have h : Tendsto (fun t => (1 : ℝ) / (1 + εt t)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hεlim) (by norm_num)
    rwa [add_zero, div_one] at h

/-- Generic limit step: if the constructed profiles are `ε(t)`-proper equilibria along a sequence
`ε(t) → 0`, then `(xs, y)` is a proper equilibrium point, `y = 1` when player 2 favours `1`. -/
theorem cy_point {d : ℕ} (w : Fin d → ℤ) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (xs : Fin (d + 1) → ℝ) (hxs : xs ∈ cyF w) (yb : Bool) (εt : ℕ → ℝ)
    (hεpos : ∀ t, 0 < εt t) (hεle : ∀ t, εt t ≤ 1) (hεlim : Tendsto εt atTop (𝓝 0))
    (heq : ∀ μ : (Fin (d + 1) → ℝ) → ℝ, (∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v) →
      (∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w) → ∀ t,
      (partGame w V0).toNF.IsEpsProperEq (εt t) (cyπ w V0 yb μ (εt t))) :
    (partGame w V0).IsProperEqPoint
      (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs
        (fun _ _ => if yb then 1 else 0)) := by
  have hx := cy_hull w V0 hV xs hxs
  obtain ⟨μ, hμ0', hμ1, hμx⟩ := Finset.mem_convexHull'.1 hx
  have hμ0 : ∀ v ∈ V0, v ∈ cyF w → 0 ≤ μ v := fun v hv hF =>
    hμ0' v (Finset.mem_filter.2 ⟨hv, hF⟩)
  have hT : ∃ a : ↥((partGame w V0).V 0), a.1 ∈ cyF w := by
    obtain ⟨v, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hμ1 ▸ one_ne_zero)
    have hv1 := Finset.mem_filter.1 hv.1
    exact ⟨⟨v, hv1.1⟩, hv1.2⟩
  let m : ↥((partGame w V0).V 0) → ℝ := fun a => if a.1 ∈ cyF w then μ a.1 else 0
  let qL : ℝ := if yb then 1 else 0
  let m1 : ↥((partGame w V0).V 1) → ℝ := fun b => if cyev b.1 = 1 then qL else 1 - qL
  let πs : ∀ i, ↥((partGame w V0).V i) → ℝ :=
    (piFinTwoEquiv (fun i => ↥((partGame w V0).V i) → ℝ)).symm (m, m1)
  have hsumm : ∑ a, m a = 1 := by
    have h1 : ∑ a : ↥((partGame w V0).V 0), m a = ∑ v ∈ V0, (if v ∈ cyF w then μ v else 0) :=
      Finset.sum_coe_sort V0 (fun v => if v ∈ cyF w then μ v else 0)
    rw [h1, ← Finset.sum_filter, hμ1]
  have hraw : ∀ a, Tendsto (fun t => cyraw w V0 yb μ (εt t) a) atTop (𝓝 (m a)) := by
    intro a
    by_cases ha : a.1 ∈ cyF w
    · have : (fun t => cyraw w V0 yb μ (εt t) a) = fun t => μ a.1 + εt t := by
        funext t; simp [cyraw, ha]
      rw [this]
      simpa [m, ha] using (tendsto_const_nhds (x := μ a.1)).add hεlim
    · have hm : m a = 0 := by simp [m, ha]
      rw [hm]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
        (fun t => (cy_raw_pos w V0 μ hμ0 (εt t) (hεpos t) a).le) (fun t => ?_)
      simp only [cyraw, ha, if_false]
      exact pow_le_of_le_one (hεpos t).le (hεle t) (by omega)
  have hS : Tendsto (fun t => ∑ a, cyraw w V0 yb μ (εt t) a) atTop (𝓝 1) := by
    rw [← hsumm]; exact tendsto_finsetSum _ (fun a _ => hraw a)
  have hq := cyq_tendsto yb εt hεpos hεlim
  have hlim : Tendsto (fun t => cyπ w V0 yb μ (εt t)) atTop (𝓝 πs) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · rw [tendsto_pi_nhds]
      intro a
      have := (hraw a).div hS one_ne_zero
      rw [div_one] at this
      exact this
    · rw [tendsto_pi_nhds]
      intro b
      show Tendsto (fun t => cyπ1 w V0 yb (εt t) b) atTop (𝓝 (m1 b))
      by_cases hb : cyev b.1 = 1
      · simp only [cyπ1, m1, hb, if_true]; exact hq
      · simp only [cyπ1, m1, hb, if_false]; exact tendsto_const_nhds.sub hq
  refine ⟨πs, ⟨fun t => cyπ w V0 yb μ (εt t), εt, hεpos, hεlim, hlim,
    fun t => heq μ hμ0 hT t⟩, ?_⟩
  intro i
  fin_cases i
  · show xs = ∑ a : ↥((partGame w V0).V 0), m a • (a.1 : Fin (d + 1) → ℝ)
    have h1 : ∑ a : ↥((partGame w V0).V 0), m a • (a.1 : Fin (d + 1) → ℝ) =
        ∑ v ∈ V0, (if v ∈ cyF w then μ v else 0) • v :=
      Finset.sum_coe_sort V0 (fun v => (if v ∈ cyF w then μ v else 0) • v)
    rw [h1]
    simp_rw [ite_smul, zero_smul]
    rw [← Finset.sum_filter, hμx]
  · show (fun _ => if yb then (1 : ℝ) else 0) = ∑ b : ↥((partGame w V0).V 1), m1 b • b.1
    funext k
    rw [Finset.sum_apply, cy_sum1]
    simp [m1, cyy0, cyy1, cyev, qL]

theorem optimizer_face {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (xs : Fin (d + 1) → ℝ)
    (hxs : xs ∈ partX w) (hopt : ∀ v ∈ partX w, wz w v ≤ wz w xs) : xs ∈ cyF w := by
  have h1 := hopt _ (cy_xs_mem w)
  rw [cy_wz_xs, cy_W_one w hw0] at h1
  have h2 := hxs.2.2.2
  have h3 := hxs.1
  refine ⟨hxs, by linarith, ?_⟩
  rw [cy_W_one w hw0]; linarith

theorem optimizer_proper' {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (xs : Fin (d + 1) → ℝ) (hxs : xs ∈ partX w) (hopt : ∀ v ∈ partX w, wz w v ≤ wz w xs) :
    (HasPartition w → (partGame w V0).IsProperEqPoint
        (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs (fun _ _ => 1))) ∧
      (¬ HasPartition w → (partGame w V0).IsProperEqPoint
        (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs (fun _ _ => 0))) := by
  have hF := optimizer_face w hw0 xs hxs hopt
  refine ⟨fun hyes => ?_, fun hno => ?_⟩
  · obtain ⟨z, hz1, hz2⟩ := hyes
    have := cy_point w V0 hV xs hF true (fun t => 1 / ((t : ℝ) + 2))
      (fun t => by positivity)
      (fun t => by rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith)
      cy_eps_tendsto
      (fun μ hμ0 hT t => cy_eq w V0 hV z hz1 hz2 μ hμ0 hT _ (by positivity)
        (by rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith))
    simpa using this
  · set K : ℝ := (Fintype.card ↥((partGame w V0).V 0) : ℝ) * (1 + wnorm1 w) + 2 with hK
    have hn := cy_wnorm_nonneg w
    have hc0 : (0 : ℝ) ≤ (Fintype.card ↥((partGame w V0).V 0) : ℝ) := Nat.cast_nonneg _
    have hK2 : 2 ≤ K := by rw [hK]; nlinarith
    have hpos : ∀ t : ℕ, 0 < (t : ℝ) + K := fun t => by
      have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
    have hlim : Tendsto (fun t : ℕ => 1 / ((t : ℝ) + K)) atTop (𝓝 0) := by
      have h : Tendsto (fun t : ℕ => (t : ℝ) + K) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h
    have hle : ∀ t : ℕ, 1 / ((t : ℝ) + K) ≤ 1 := fun t => by
      rw [div_le_one (hpos t)]; have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
    have hsm : ∀ t : ℕ, 1 / ((t : ℝ) + K) * (Fintype.card ↥((partGame w V0).V 0) : ℝ) *
        (1 + wnorm1 w) < 1 := fun t => by
      rw [mul_assoc, one_div_mul_eq_div, div_lt_one (hpos t)]
      have : (0 : ℝ) ≤ t := t.cast_nonneg
      rw [hK]; linarith
    have := cy_point w V0 hV xs hF false (fun t => 1 / ((t : ℝ) + K))
      (fun t => one_div_pos.2 (hpos t)) hle hlim
      (fun μ hμ0 hT t => cy_eqn w hw0 hno V0 hV μ hμ0 hT _ (one_div_pos.2 (hpos t)) (hle t) (hsm t))
    simpa using this

end ProperEqExtensive.CorB

open ProperEqExtensive in
theorem solution {d : ℕ} (w : Fin d → ℤ) (hw0 : w ≠ 0) (V0 : Finset (Fin (d + 1) → ℝ))
    (hV : (V0 : Set (Fin (d + 1) → ℝ)) = Set.extremePoints ℝ (partX w))
    (xs : Fin (d + 1) → ℝ) (hxs : xs ∈ partX w) (hopt : ∀ v ∈ partX w, wz w v ≤ wz w xs) :
    (HasPartition w → (partGame w V0).IsProperEqPoint
        (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs (fun _ _ => 1))) ∧
      (¬ HasPartition w → (partGame w V0).IsProperEqPoint
        (Fin.cases (motive := fun i => Fin (partDims d i) → ℝ) xs (fun _ _ => 0))) :=
  ProperEqExtensive.CorB.optimizer_proper' w hw0 V0 hV xs hxs hopt
