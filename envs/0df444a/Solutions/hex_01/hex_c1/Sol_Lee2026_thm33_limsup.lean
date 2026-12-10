-- Prove2me | solution 1 for Lee2026.thm33_limsup
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:11:58.192282+00:00
-- url     : https://prove2.me/submissions/1d349768-0ffe-4cf3-aa89-fe0377efa1c3

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : ℕ → Set F} (hK : ∀ k, Convex ℝ (K k))
    {y w g : ℕ → F} {v : ℕ → ℝ} {ys : F} {vs δ Γ θh : ℝ} (hδ : 0 < δ) (hg : ∀ k, g k ≠ 0)
    (hΓ : ∀ k, ‖g k‖ ≤ Γ) (hv : ∀ k, v k ≤ vs) (hys : ∀ k, ys ∈ K k)
    (hw : ∀ k, w k = y k + ((vs + δ - v k) / ‖g k‖ ^ 2) • g k)
    (hp : ∀ k, IsNearest (K k) (w k) (y (k + 1)))
    (hsup : ∀ k, vs - v k ≤ ⟪ys - y k, g k⟫) (hθh : θh ∈ Set.Icc (0 : ℝ) 1)
    (hθ : ∃ N, ∀ k ≥ N, θh ≤ corrRatio (y k) (w k) (y (k + 1))) :
    vs - deltaEff δ θh ≤ Filter.limsup v Filter.atTop := by
  have T : ∀ ε > 0, ∀ N : ℕ, ∃ k ≥ N, vs - deltaEff δ θh - ε < v k := by
    have L32 : ∀ {K : Set F}, Convex ℝ K → ∀ {y ys w p g : F} {vk vs δ : ℝ}, g ≠ 0 → 0 < δ → vk ≤ vs →
        ys ∈ K → w = y + ((vs + δ - vk) / ‖g‖ ^ 2) • g → IsNearest K w p → vs - vk ≤ ⟪ys - y, g⟫ →
        ‖p - ys‖ ^ 2 ≤ ‖y - ys‖ ^ 2 - (vs + δ - vk) / ‖g‖ ^ 2 *
          ((1 + corrRatio y w p ^ 2) * (vs - vk) - (1 - corrRatio y w p ^ 2) * δ) := by
      intro K hK y ys w p g vk vs δ hg hδ hv hys hw hp hsup
      have h31 : ‖p - ys‖ ^ 2 ≤ ‖w - ys‖ ^ 2 - ‖w - p‖ ^ 2 := by
        have hne : Nonempty K := ⟨⟨p, hp.1⟩⟩
        have hinf : ‖w - p‖ = ⨅ q : K, ‖w - q‖ := by
          apply le_antisymm
          · exact le_ciInf (fun q => hp.2 q q.2)
          · have hb : BddBelow (Set.range fun q : K => ‖w - (q : F)‖) := ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
            exact ciInf_le hb (⟨p, hp.1⟩ : K)
        have hvi := (norm_eq_iInf_iff_real_inner_le_zero hK hp.1).1 hinf ys hys
        have e : w - ys = (w - p) - (ys - p) := by abel
        rw [norm_sub_rev p ys, e, norm_sub_sq_real (w - p) (ys - p)]
        nlinarith [hvi]
      set t := (vs + δ - vk) / ‖g‖ ^ 2 with ht_def
      have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
      have ht : 0 < t := div_pos (by linarith) (by positivity)
      have htg : t * ‖g‖ ^ 2 = vs + δ - vk := by rw [ht_def]; field_simp
      have hwy : w - y = t • g := by rw [hw]; abel
      have hnwy : ‖w - y‖ = t * ‖g‖ := by rw [hwy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      have hne : ‖w - y‖ ≠ 0 := by rw [hnwy]; positivity
      have hθ : corrRatio y w p ^ 2 * (t * (vs + δ - vk)) = ‖w - p‖ ^ 2 := by
        have : t * (vs + δ - vk) = ‖w - y‖ ^ 2 := by rw [hnwy, ← htg]; ring
        rw [this]; unfold corrRatio; rw [div_pow]; field_simp
      have hexp : ‖w - ys‖ ^ 2 = ‖y - ys‖ ^ 2 - 2 * t * ⟪ys - y, g⟫ + t * (vs + δ - vk) := by
        have e : w - ys = (y - ys) + t • g := by rw [← hwy]; abel
        have e2 : ⟪y - ys, g⟫ = -⟪ys - y, g⟫ := by rw [← inner_neg_left, neg_sub]
        rw [e, norm_add_sq_real, inner_smul_right, e2, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← htg]
        ring
      have hts : t * (vs - vk) ≤ t * ⟪ys - y, g⟫ := mul_le_mul_of_nonneg_left hsup ht.le
      nlinarith [hts, hθ, hexp, h31]
    intro ε hε N
    by_contra hcon
    push_neg at hcon
    obtain ⟨N1, hN1⟩ := hθ
    set K0 := max N N1 with hK0
    have hΓ0 : 0 < Γ := lt_of_lt_of_le (norm_pos_iff.2 (hg 0)) (hΓ 0)
    set c := δ * ε / Γ ^ 2 with hc
    have hcpos : 0 < c := by positivity
    have hstep : ∀ k ≥ K0, ‖y (k + 1) - ys‖ ^ 2 ≤ ‖y k - ys‖ ^ 2 - c := by
      intro k hk
      have hkN : k ≥ N := le_trans (le_max_left _ _) hk
      have hkN1 : k ≥ N1 := le_trans (le_max_right _ _) hk
      have h32 := L32 (hK k) (hg k) hδ (hv k) (hys k) (hw k) (hp k) (hsup k)
      have hθk : θh ≤ corrRatio (y k) (w k) (y (k + 1)) := hN1 k hkN1
      have ha := hcon k hkN
      have hvk := hv k
      have hθ2 : θh ^ 2 ≤ corrRatio (y k) (w k) (y (k + 1)) ^ 2 := pow_le_pow_left₀ hθh.1 hθk 2
      have hdeff : (1 + θh ^ 2) * deltaEff δ θh = (1 - θh ^ 2) * δ := by
        unfold deltaEff; field_simp
      have hbr : (1 + corrRatio (y k) (w k) (y (k + 1)) ^ 2) * (vs - v k) -
          (1 - corrRatio (y k) (w k) (y (k + 1)) ^ 2) * δ ≥ ε := by
        have h1 : vs - v k - deltaEff δ θh ≥ ε := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hθ2 (by linarith : (0:ℝ) ≤ vs - v k + δ), sq_nonneg θh]
      have hgn : 0 < ‖g k‖ := norm_pos_iff.2 (hg k)
      have hg2 : ‖g k‖ ^ 2 ≤ Γ ^ 2 := pow_le_pow_left₀ hgn.le (hΓ k) 2
      have hq : c ≤ (vs + δ - v k) / ‖g k‖ ^ 2 * ((1 + corrRatio (y k) (w k) (y (k + 1)) ^ 2) * (vs - v k) -
          (1 - corrRatio (y k) (w k) (y (k + 1)) ^ 2) * δ) := by
        rw [hc]
        have e1 : δ / Γ ^ 2 ≤ (vs + δ - v k) / ‖g k‖ ^ 2 :=
          div_le_div₀ (by linarith) (by linarith) (by positivity) hg2
        calc δ * ε / Γ ^ 2 = δ / Γ ^ 2 * ε := by ring
          _ ≤ _ := mul_le_mul e1 hbr hε.le (div_nonneg (by linarith) (by positivity))
      linarith
    have hiter : ∀ t : ℕ, ‖y (K0 + t) - ys‖ ^ 2 ≤ ‖y K0 - ys‖ ^ 2 - t * c := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have := hstep (K0 + t) (Nat.le_add_right _ _)
        rw [← Nat.add_assoc]
        push_cast
        linarith
    obtain ⟨t, ht⟩ := exists_nat_gt (‖y K0 - ys‖ ^ 2 / c)
    have h1 := hiter t
    have h0 : 0 ≤ ‖y (K0 + t) - ys‖ ^ 2 := sq_nonneg _
    have h2 : ‖y K0 - ys‖ ^ 2 < t * c := by rwa [div_lt_iff₀ hcpos] at ht
    linarith
  have hb : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v := Filter.isBoundedUnder_of ⟨vs, hv⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have : vs - deltaEff δ θh - ε ≤ Filter.limsup v Filter.atTop := by
    apply Filter.le_limsup_of_frequently_le _ hb
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨k, hk, hlt⟩ := T ε hε N
    exact ⟨k, hk, hlt.le⟩
  linarith


