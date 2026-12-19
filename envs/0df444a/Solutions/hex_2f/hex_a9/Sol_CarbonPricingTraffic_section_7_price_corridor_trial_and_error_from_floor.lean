-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_trial_and_error_from_floor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:54:02.766157+00:00
-- url     : https://prove2.me/submissions/488c80ee-be98-475c-bc2e-3391ec9a4248

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi)
    (lam : ℕ → ℝ) (h0 : lam 0 = lo)
    (hstep : ∀ k, lam (k + 1) = min hi (max lo (lam k + α * (N.G1 g (xs (lam k)) - B)))) :
    Monotone lam ∧ (∀ k, lo ≤ lam k ∧ lam k ≤ min hi (max lo m)) ∧
      Filter.Tendsto lam Filter.atTop (nhds (min hi (max lo m))) := by
  set K := ∑ ip, g ip ^ 2 with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun ip _ => sq_nonneg _
  set Gf : ℝ → ℝ := fun t => N.G1 g (xs t) with hGf
  have lip : ∀ s t, 0 ≤ s → 0 ≤ t → μ * |Gf t - Gf s| ≤ |t - s| * K := fun s t hs ht =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t ht)).1
  have anti : ∀ s t, 0 ≤ s → s ≤ t → Gf t ≤ Gf s := fun s t hs hst =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t (hs.trans hst))).2.1 hst
  have uniq : ∀ t, 0 ≤ t → ∀ y ∈ N.WE1 τ g t, N.G1 g y = Gf t := by
    intro t ht y hy
    have h := (section_7_robust_price_implementation_error N τ μ hμ hsm g t t (xs t) y
      (hxs t ht) hy).1
    rw [sub_self, abs_zero, zero_mul] at h
    have : |N.G1 g y - Gf t| ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  obtain ⟨⟨hm0, hmB⟩, hmleast⟩ := hm
  have hGm : Gf m ≤ B := hmB _ (hxs m hm0)
  have below : ∀ t, 0 ≤ t → t < m → B < Gf t := by
    intro t ht htm
    by_contra hc; push Not at hc
    have : m ≤ t := hmleast ⟨ht, fun y hy => (uniq t ht y hy).trans_le hc⟩
    linarith
  have atm : 0 < m → Gf m = B := by
    intro hmpos
    by_contra hne
    have hlt : Gf m < B := lt_of_le_of_ne hGm hne
    set r := μ * (B - Gf m) / (K + 1)
    have hr : 0 < r := by
      apply div_pos (mul_pos hμ (by linarith)) (by linarith)
    set t := max 0 (m - r)
    have ht0 : 0 ≤ t := le_max_left _ _
    have htm : t < m := max_lt hmpos (by linarith)
    have hmt : m - t ≤ r := by
      have : m - r ≤ t := le_max_right _ _
      linarith
    have h1 := below t ht0 htm
    have h2 := lip t m ht0 hm0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - t)] at h2
    have h3 : μ * (Gf t - Gf m) ≤ (m - t) * K := by
      have := neg_abs_le (Gf m - Gf t)
      nlinarith [abs_nonneg (Gf m - Gf t)]
    have h4 : (m - t) * K ≤ r * K := mul_le_mul_of_nonneg_right hmt hK
    have h5 : r * K < μ * (B - Gf m) := by
      have hpos : 0 < μ * (B - Gf m) := mul_pos hμ (by linarith)
      have : r * (K + 1) = μ * (B - Gf m) := by
        simp only [r]; field_simp
      nlinarith
    have : μ * (Gf t - Gf m) < μ * (B - Gf m) := by linarith
    have : Gf t < B := by
      have := lt_of_mul_lt_mul_left this hμ.le
      linarith
    linarith
  set lc := min hi (max lo m) with hlc
  have hlclo : lo ≤ lc := le_min hlohi (le_max_left _ _)
  have hlchi : lc ≤ hi := min_le_left _ _
  have hclampmono : ∀ a b, a ≤ b → min hi (max lo a) ≤ min hi (max lo b) := fun a b hab =>
    min_le_min le_rfl (max_le_max le_rfl hab)
  have hclampid : ∀ a, lo ≤ a → a ≤ hi → min hi (max lo a) = a := fun a h1 h2 => by
    rw [max_eq_right h1, min_eq_right h2]
  rcases le_or_gt m lo with hmlo | hmlo
  · -- the floor is above the minimal price: the price stays at the floor
    have hlceq : lc = lo := by
      rw [hlc, max_eq_left hmlo, min_eq_right hlohi]
    have hconst : ∀ k, lam k = lo := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [hstep k, ih]
        have hG : Gf lo ≤ B := (anti m lo hm0 hmlo).trans hGm
        have : lo + α * (N.G1 g (xs lo) - B) ≤ lo := by
          have := mul_nonpos_of_nonneg_of_nonpos hα.le (by linarith : Gf lo - B ≤ 0)
          change lo + α * (Gf lo - B) ≤ lo; linarith
        rw [max_eq_left this, min_eq_right hlohi]
    have : lam = fun _ => lo := funext hconst
    rw [hlceq, this]
    exact ⟨fun _ _ _ => le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, tendsto_const_nhds⟩
  have hmpos : 0 < m := lt_of_le_of_lt hlo hmlo
  have hlcm : lc ≤ m := (min_le_right _ _).trans (max_le hmlo.le le_rfl)
  -- one step never overshoots m and never decreases while below m
  have hv_le : ∀ t, 0 ≤ t → t ≤ m → t + α * (Gf t - B) ≤ m := by
    intro t ht0 htm
    have h2 := lip t m ht0 hm0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - t)] at h2
    have h3 : μ * (Gf t - Gf m) ≤ (m - t) * K := by
      have := le_abs_self (Gf t - Gf m)
      rw [abs_sub_comm] at this
      nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
    have h4 : μ * (α * (Gf t - B)) ≤ μ * (m - t) := by
      calc μ * (α * (Gf t - B)) ≤ α * (μ * (Gf t - Gf m)) := by
            have : 0 ≤ α * μ * (B - Gf m) := by
              apply mul_nonneg (mul_nonneg hα.le hμ.le); linarith
            nlinarith
        _ ≤ α * ((m - t) * K) := mul_le_mul_of_nonneg_left h3 hα.le
        _ = (m - t) * (α * K) := by ring
        _ ≤ (m - t) * μ := mul_le_mul_of_nonneg_left hαK (by linarith)
        _ = μ * (m - t) := by ring
    have := le_of_mul_le_mul_left h4 hμ
    linarith
  have hv_ge : ∀ t, 0 ≤ t → t ≤ m → t ≤ t + α * (Gf t - B) := by
    intro t ht0 htm
    rcases lt_or_eq_of_le htm with hlt | heq
    · have := below t ht0 hlt
      nlinarith
    · rw [heq, atm hmpos, sub_self, mul_zero, add_zero]
  have inv : ∀ k, lo ≤ lam k ∧ lam k ≤ lc := by
    intro k
    induction k with
    | zero => rw [h0]; exact ⟨le_rfl, hlclo⟩
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [hstep k]
      refine ⟨le_min hlohi (le_max_left _ _), ?_⟩
      have := hv_le (lam k) (hlo.trans h1) (h2.trans hlcm)
      exact hclampmono _ _ this
  have hmono : Monotone lam := by
    apply monotone_nat_of_le_succ
    intro k
    obtain ⟨h1, h2⟩ := inv k
    rw [hstep k]
    have := hv_ge (lam k) (hlo.trans h1) (h2.trans hlcm)
    calc lam k = min hi (max lo (lam k)) := (hclampid _ h1 (h2.trans hlchi)).symm
      _ ≤ _ := hclampmono _ _ this
  refine ⟨hmono, inv, ?_⟩
  have hbdd : BddAbove (Set.range lam) := ⟨lc, by rintro _ ⟨k, rfl⟩; exact (inv k).2⟩
  have hT := tendsto_atTop_ciSup hmono hbdd
  set L := ⨆ k, lam k with hL
  have hLlc : L ≤ lc := ciSup_le fun k => (inv k).2
  have hloL : lo ≤ L := (inv 0).1.trans (le_ciSup hbdd 0)
  have hlcL : lc ≤ L := by
    by_contra hc; push Not at hc
    have hLm : L < m := lt_of_lt_of_le hc hlcm
    have hLhi : L < hi := lt_of_lt_of_le hc hlchi
    have hL0 : 0 ≤ L := hlo.trans hloL
    set η := Gf L - B
    have hη : 0 < η := by simp only [η]; linarith [below L hL0 hLm]
    have hgrow : ∀ k : ℕ, lam k ≥ lo + k * (α * η) := by
      intro k
      induction k with
      | zero => rw [h0]; simp
      | succ k ih =>
        have hkL : lam k ≤ L := le_ciSup hbdd k
        have hk1L : lam (k + 1) ≤ L := le_ciSup hbdd (k + 1)
        have hG := anti (lam k) L (hlo.trans (inv k).1) hkL
        have hv : lam k + α * η ≤ lam k + α * (Gf (lam k) - B) := by
          have : α * η ≤ α * (Gf (lam k) - B) :=
            mul_le_mul_of_nonneg_left (by simp only [η]; linarith) hα.le
          linarith
        have hstepk := hstep k
        have h3 : min hi (lam k + α * η) ≤ lam (k + 1) := by
          rw [hstepk]
          exact min_le_min le_rfl (le_trans hv (le_max_right _ _))
        have h4 : lam k + α * η ≤ lam (k + 1) := by
          rcases le_total hi (lam k + α * η) with h | h
          · rw [min_eq_left h] at h3; linarith
          · rwa [min_eq_right h] at h3
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((L - lo) / (α * η))
    have hpos : 0 < α * η := mul_pos hα hη
    have h1 := hgrow n
    have h2 : L - lo < n * (α * η) := by rw [div_lt_iff₀ hpos] at hn; linarith
    linarith [le_ciSup hbdd n]
  rwa [le_antisymm hLlc hlcL] at hT
