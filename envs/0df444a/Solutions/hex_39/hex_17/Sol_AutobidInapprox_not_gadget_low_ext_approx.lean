-- Prove2me | solution 1 for AutobidInapprox.not_gadget_low_ext_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:13:53.951393+00:00
-- url     : https://prove2.me/submissions/c7751e49-d78e-4f2b-8918-7996b20e38eb

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

noncomputable section
open Classical

namespace AutobidInapprox

theorem ngx_ho_nonneg {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem ngx_bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem ngx_ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem ngx_sum3 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ t : S) (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t)
    (h2t : j₂ ≠ t) (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → f j = 0) :
    ∑ j, f j = f j₁ + f j₂ + f t := by
  rw [← Finset.sum_subset (Finset.subset_univ {j₁, j₂, t})]
  · rw [Finset.sum_insert (by simp [h12, h1t]), Finset.sum_insert (by simp [h2t]),
      Finset.sum_singleton]
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hrest j hj.1 hj.2.1 hj.2.2

theorem ngx_sum_ge3 {S : Type} [Fintype S] (f : S → ℝ) (hnn : ∀ j, 0 ≤ f j) (j₁ j₂ t : S)
    (h12 : j₁ ≠ j₂) (h1t : j₁ ≠ t) (h2t : j₂ ≠ t) : f j₁ + f j₂ + f t ≤ ∑ j, f j := by
  have : ∑ j ∈ ({j₁, j₂, t} : Finset S), f j = f j₁ + f j₂ + f t := by
    rw [Finset.sum_insert (by simp [h12, h1t]), Finset.sum_insert (by simp [h2t]),
      Finset.sum_singleton]
    ring
  rw [← this]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)

/-- If an item is fully allocated and `o`'s share is below `1`, some other autobidder wins part. -/
theorem ngx_exists_other {N S : Type} [Fintype N] (x : N → S → ℝ) (j : S) (o : N)
    (hsum : ∑ i, x i j = 1) (hlt : x o j < 1) : ∃ i, i ≠ o ∧ x i j ≠ 0 := by
  by_contra hc
  push Not at hc
  rw [Finset.sum_eq_single o (fun i _ hi => hc i hi) (by simp)] at hsum
  linarith

theorem ngx_sum_le3 {S : Type} [Fintype S] (f : S → ℝ) (j₁ j₂ t : S) (h12 : j₁ ≠ j₂)
    (h1t : j₁ ≠ t) (h2t : j₂ ≠ t) (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ → j ≠ t → f j ≤ 0) :
    ∑ j, f j ≤ f j₁ + f j₂ + f t := by
  have h3 : ∑ j ∈ ({j₁, j₂, t} : Finset S), f j = f j₁ + f j₂ + f t := by
    rw [Finset.sum_insert (by simp [h12, h1t]), Finset.sum_insert (by simp [h2t]),
      Finset.sum_singleton]
    ring
  rw [← Finset.sum_sdiff (Finset.subset_univ ({j₁, j₂, t} : Finset S)), h3]
  have : ∑ j ∈ Finset.univ \ {j₁, j₂, t}, f j ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hj
    exact hrest j hj.1 hj.2.1 hj.2.2
  linarith

end AutobidInapprox

open AutobidInapprox in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (ε β : ℝ) (o : N) (i₁ i₂ i₃ : S) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (v1 : I.val o i₁ = 1 + ε) (v2 : I.val o i₂ = 1) (v3 : I.val o i₃ = 1 / I.M)
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hMβ : 1 < (1 - β) * I.M)
    (hA : (1 + β) * ((1 + ε) / I.M) < 1 + ε)
    (hB : (1 + β) * ((1 + ε) / I.M + (1 + 2 * ε) / (1 - β) ^ 2) < 2 + ε)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x)
    (v0 : ∀ j, j ≠ i₁ → j ≠ i₂ → j ≠ i₃ → x o j = 0 ∨ I.val o j = 0)
    (hP1 : I.highestOther m o i₁ ≤ (1 + ε) / I.M)
    (hP2u : (1 - β) ^ 2 * I.highestOther m o i₂ ≤ 1 + 2 * ε)
    (hP3 : 1 ≤ I.highestOther m o i₃) :
    (1 - β) * I.M ≤ m o := by
  obtain ⟨hm, hx, htop, hsum, hros, hpace⟩ := h
  have bid : ∀ i j, I.bid m i j = m i * I.val i j := fun _ _ => rfl
  have hmo := (hm o).1
  have h1β : 0 < 1 - β := by linarith
  have hMpos : 0 < I.M := by
    by_contra hc; push Not at hc
    have : (1 - β) * I.M ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1β.le hc
    linarith
  by_contra hc
  push Not at hc
  have hmoM : m o ≠ I.M := by
    intro he; rw [he] at hc; nlinarith
  set P1 := I.highestOther m o i₁
  set P2 := I.highestOther m o i₂
  set P3 := I.highestOther m o i₃
  -- o wins item i₁ entirely
  have hx1 : x o i₁ = 1 := by
    by_contra hne
    have hlt : x o i₁ < 1 := lt_of_le_of_ne (hx o i₁).2 hne
    obtain ⟨i', hi', hxi'⟩ := ngx_exists_other x i₁ o (hsum i₁) hlt
    have hp := lt_of_le_of_ne (hx i' i₁).1 (Ne.symm hxi')
    have k := htop i' i₁ hp o
    have kb := ngx_bid_le_ho I m hi' i₁
    rw [bid, v1] at k
    have k1 : (1 - β) * (1 + ε) ≤ (1 - β) * (m o * (1 + ε)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1β.le
    have k2 : (1 - β) * (1 + ε) ≤ (1 + ε) / I.M := by linarith
    rw [le_div_iff₀ hMpos] at k2
    have k3 : (1 + ε) * 1 < (1 + ε) * ((1 - β) * I.M) := mul_lt_mul_of_pos_left hMβ (by linarith)
    nlinarith
  -- o wins nothing of item i₃
  have hx3 : x o i₃ = 0 := by
    by_contra hne
    have hp := lt_of_le_of_ne (hx o i₃).1 (Ne.symm hne)
    have hbo : 0 ≤ I.bid m o i₃ := by
      rw [bid, v3]; exact mul_nonneg (by linarith) (div_nonneg zero_le_one hMpos.le)
    have hle : (1 - β) * P3 ≤ I.bid m o i₃ := by
      have : P3 ≤ I.bid m o i₃ / (1 - β) :=
        ngx_ho_le I m o i₃ (div_nonneg hbo h1β.le) (fun i'' _ => by
          rw [le_div_iff₀ h1β, mul_comm]; exact htop o i₃ hp i'')
      rwa [le_div_iff₀ h1β, mul_comm] at this
    rw [bid, v3] at hle
    have k1 : (1 - β) * 1 ≤ (1 - β) * P3 := mul_le_mul_of_nonneg_left hP3 h1β.le
    have : (1 - β) * 1 ≤ m o * (1 / I.M) := le_trans k1 hle
    rw [mul_one_div, le_div_iff₀ hMpos] at this
    linarith
  -- maximal pacing of o
  have k := hpace o hmoM
  rw [ngx_sum3 (fun j => x o j * I.val o j) i₁ i₂ i₃ h12 h13 h23
    (fun j a b c => by rcases v0 j a b c with e | e <;> rw [e] <;> ring), v1, v2, v3, hx1, hx3] at k
  have hpay : ∑ j, x o j * I.highestOther m o j ≤ P1 + x o i₂ * P2 := by
    have := ngx_sum_le3 (fun j => x o j * I.highestOther m o j) i₁ i₂ i₃ h12 h13 h23
      (fun j a b c => by
        by_cases hxj : x o j = 0
        · rw [hxj, zero_mul]
        have hp := lt_of_le_of_ne (hx o j).1 (Ne.symm hxj)
        apply mul_nonpos_of_nonneg_of_nonpos (hx o j).1
        apply ngx_ho_le I m o j le_rfl
        intro i' _
        have k := htop o j hp i'
        rw [bid, bid, (v0 j a b c).resolve_left hxj, mul_zero] at k
        rw [bid]; nlinarith)
    rw [hx1, hx3, one_mul, zero_mul, add_zero] at this
    exact this
  have hP2' : P2 ≤ (1 + 2 * ε) / (1 - β) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hx2 := hx o i₂
  have kk : 1 + ε + x o i₂ ≤ (1 + β) * ((1 + ε) / I.M + x o i₂ * ((1 + 2 * ε) / (1 - β) ^ 2)) := by
    have e1 : x o i₂ * P2 ≤ x o i₂ * ((1 + 2 * ε) / (1 - β) ^ 2) :=
      mul_le_mul_of_nonneg_left hP2' hx2.1
    have e2 : P1 + x o i₂ * P2 ≤ (1 + ε) / I.M + x o i₂ * ((1 + 2 * ε) / (1 - β) ^ 2) := by
      linarith
    have e3 := mul_le_mul_of_nonneg_left (le_trans hpay e2) (by linarith : (0:ℝ) ≤ 1 + β)
    have e4 : 1 * (1 + ε) + x o i₂ * 1 + 0 * (1 / I.M) = 1 + ε + x o i₂ := by ring
    linarith
  set B := (1 + 2 * ε) / (1 - β) ^ 2
  set a := (1 + ε) / I.M
  -- 1 + ε - (1+β) a ≤ x ((1+β) B - 1)
  have hD : 1 + ε - (1 + β) * a ≤ x o i₂ * ((1 + β) * B - 1) := by nlinarith
  by_cases hs : (1 + β) * B - 1 ≤ 0
  · have := mul_nonpos_of_nonneg_of_nonpos hx2.1 hs
    linarith
  · push Not at hs
    have := mul_le_of_le_one_left hs.le hx2.2
    nlinarith
