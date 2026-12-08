-- Prove2me | solution 1 for MindUpload.StratifiedAudit.exactStratifiedAuditMode
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:56:44.298+00:00
-- url     : https://prove2.me/submissions/19c8bc04-7c9b-467c-8c25-425c7991ae8b

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

theorem solution (N₁ N₂ s₁ s₂ K : ℕ)
    (hs₁ : s₁ ≤ N₁) (hs₂ : s₂ ≤ N₂) (hK : K ≤ N₁ + N₂) :
    let L := K - (N₂ - s₂)
    let U := min K (N₁ - s₁)
    let M : ℕ → ℕ := fun k => (N₁-k).choose s₁ * (N₂-(K-k)).choose s₂
    let A : ℕ → ℕ := fun k => s₂ * (N₁ - k)
    let C : ℕ → ℕ := fun k => s₁ * (N₂ - (K-k) + 1)
    (∀ k, K - N₂ ≤ k → k ≤ min K N₁ → (0 < M k ↔ L ≤ k ∧ k ≤ U)) ∧
    (∀ k, L ≤ k → k < U → (M k ≤ M (k+1) ↔ C k ≤ A k) ∧ (M (k+1) ≤ M k ↔ A k ≤ C k)) ∧
    (∀ k, L ≤ k → k ≤ U → ((∀ j, K-N₂ ≤ j → j ≤ min K N₁ → M j ≤ M k) ↔
        (k = L ∨ C (k-1) ≤ A (k-1)) ∧ (k = U ∨ A k ≤ C k))) := by
  -- Cross-multiplied comparison of the two consecutive binomial ratios,
  -- reduced to a linear inequality after expanding in `ℤ`.
  have hnum : ∀ n m t₁ t₂ : ℕ, t₁ ≤ n → t₂ ≤ m →
      (((n - t₁) * m ≤ n * (m - t₂)) ↔ t₂ * n ≤ t₁ * m) ∧
      ((n * (m - t₂) ≤ (n - t₁) * m) ↔ t₁ * m ≤ t₂ * n) := by
    intro n m t₁ t₂ h1 h2
    have hz1 : (((n : ℤ) - t₁) * m ≤ (n : ℤ) * (m - t₂)) ↔ (t₂ : ℤ) * n ≤ t₁ * m := by
      constructor <;> intro h <;> nlinarith [h]
    have hz2 : ((n : ℤ) * (m - t₂) ≤ ((n : ℤ) - t₁) * m) ↔ (t₁ : ℤ) * m ≤ t₂ * n := by
      constructor <;> intro h <;> nlinarith [h]
    have e1 : ((n - t₁ : ℕ) : ℤ) = (n : ℤ) - t₁ := by exact_mod_cast Int.ofNat_sub h1
    have e2 : ((m - t₂ : ℕ) : ℤ) = (m : ℤ) - t₂ := by exact_mod_cast Int.ofNat_sub h2
    constructor
    · constructor
      · intro h
        have h' : (((n - t₁ : ℕ) : ℤ) * m ≤ (n : ℤ) * (m - t₂ : ℕ)) := by exact_mod_cast h
        rw [e1, e2] at h'
        have h'' := hz1.mp h'
        exact_mod_cast h''
      · intro h
        have h' : (t₂ : ℤ) * n ≤ t₁ * m := by exact_mod_cast h
        have h'' := hz1.mpr h'
        rw [← e1, ← e2] at h''
        exact_mod_cast h''
    · constructor
      · intro h
        have h' : ((n : ℤ) * (m - t₂ : ℕ) ≤ ((n - t₁ : ℕ) : ℤ) * m) := by exact_mod_cast h
        rw [e1, e2] at h'
        have h'' := hz2.mp h'
        exact_mod_cast h''
      · intro h
        have h' : (t₁ : ℤ) * m ≤ t₂ * n := by exact_mod_cast h
        have h'' := hz2.mpr h'
        rw [← e1, ← e2] at h''
        exact_mod_cast h''
  -- Part 1: positivity of `M k` exactly on `L ≤ k ≤ U`.
  have hpos : ∀ k, K - N₂ ≤ k → k ≤ min K N₁ →
      (0 < (N₁ - k).choose s₁ * (N₂ - (K - k)).choose s₂ ↔
        K - (N₂ - s₂) ≤ k ∧ k ≤ min K (N₁ - s₁)) := by
    intro k hklo hkhi
    have hkK : k ≤ K := le_trans hkhi (min_le_left _ _)
    have hkN1 : k ≤ N₁ := le_trans hkhi (min_le_right _ _)
    have hs1_iff : s₁ ≤ N₁ - k ↔ k ≤ N₁ - s₁ := by omega
    have hs2_iff : s₂ ≤ N₂ - (K - k) ↔ K - (N₂ - s₂) ≤ k := by omega
    constructor
    · intro h
      have ha : 0 < (N₁ - k).choose s₁ := by
        rcases Nat.eq_zero_or_pos ((N₁ - k).choose s₁) with h0 | hpos'
        · rw [h0] at h; simp at h
        · exact hpos'
      have hb : 0 < (N₂ - (K - k)).choose s₂ := by
        rcases Nat.eq_zero_or_pos ((N₂ - (K - k)).choose s₂) with h0 | hpos'
        · rw [h0] at h; simp at h
        · exact hpos'
      have ha_le : s₁ ≤ N₁ - k := by
        by_contra hc
        push_neg at hc
        rw [Nat.choose_eq_zero_of_lt hc] at ha; simp at ha
      have hb_le : s₂ ≤ N₂ - (K - k) := by
        by_contra hc
        push_neg at hc
        rw [Nat.choose_eq_zero_of_lt hc] at hb; simp at hb
      exact ⟨hs2_iff.mp hb_le, le_min hkK (hs1_iff.mp ha_le)⟩
    · rintro ⟨hLk, hkU⟩
      exact Nat.mul_pos
        (Nat.choose_pos (hs1_iff.mpr (le_trans hkU (min_le_right _ _))))
        (Nat.choose_pos (hs2_iff.mpr hLk))
  -- Part 2: comparison of consecutive values via the successor choose identities.
  have hstep : ∀ k, K - (N₂ - s₂) ≤ k → k < min K (N₁ - s₁) →
      (((N₁ - k).choose s₁ * (N₂ - (K - k)).choose s₂ ≤
          (N₁ - (k + 1)).choose s₁ * (N₂ - (K - (k + 1))).choose s₂) ↔
        s₁ * (N₂ - (K - k) + 1) ≤ s₂ * (N₁ - k)) ∧
      (((N₁ - (k + 1)).choose s₁ * (N₂ - (K - (k + 1))).choose s₂ ≤
          (N₁ - k).choose s₁ * (N₂ - (K - k)).choose s₂) ↔
        s₂ * (N₁ - k) ≤ s₁ * (N₂ - (K - k) + 1)) := by
    intro k hkL hkU
    have hkK : k ≤ K := le_of_lt (lt_of_lt_of_le hkU (min_le_left _ _))
    have hklt : k < N₁ - s₁ := lt_of_lt_of_le hkU (min_le_right _ _)
    have hn1 : 1 ≤ N₁ - k := by omega
    have hs1le : s₁ ≤ N₁ - k := by omega
    have hs2le : s₂ ≤ N₂ - (K - k) := by omega
    have hs2le1 : s₂ ≤ (N₂ - (K - k)) + 1 := by omega
    set a0 := (N₁ - k).choose s₁ with ha0def
    set a1 := (N₁ - (k + 1)).choose s₁ with ha1def
    set b0 := (N₂ - (K - k)).choose s₂ with hb0def
    set b1 := (N₂ - (K - (k + 1))).choose s₂ with hb1def
    have e1 : N₁ - (k + 1) = (N₁ - k) - 1 := by omega
    have e2 : N₂ - (K - (k + 1)) = (N₂ - (K - k)) + 1 := by omega
    have hidA : a1 * (N₁ - k) = a0 * ((N₁ - k) - s₁) := by
      have h := Nat.choose_mul_succ_eq ((N₁ - k) - 1) s₁
      rw [Nat.sub_add_cancel hn1] at h
      rw [ha1def, ha0def, e1]
      exact h
    have hidB : b0 * ((N₂ - (K - k)) + 1) =
        b1 * (((N₂ - (K - k)) + 1) - s₂) := by
      have h := Nat.choose_mul_succ_eq (N₂ - (K - k)) s₂
      rw [hb0def, hb1def, e2]
      exact h
    have hPpos : 0 < a0 * b0 := by
      rw [ha0def, hb0def]
      exact Nat.mul_pos (Nat.choose_pos hs1le) (Nat.choose_pos hs2le)
    have hTpos : 0 < (N₁ - k) * (((N₂ - (K - k)) + 1) - s₂) :=
      Nat.mul_pos hn1 (by omega)
    have hQT : (a1 * b1) * ((N₁ - k) * (((N₂ - (K - k)) + 1) - s₂)) =
        (((N₁ - k) - s₁) * ((N₂ - (K - k)) + 1)) * (a0 * b0) := by
      calc (a1 * b1) * ((N₁ - k) * (((N₂ - (K - k)) + 1) - s₂))
          = (a1 * (N₁ - k)) * (b1 * (((N₂ - (K - k)) + 1) - s₂)) := by ac_rfl
        _ = (a0 * ((N₁ - k) - s₁)) * (b0 * ((N₂ - (K - k)) + 1)) := by
            rw [hidA, ← hidB]
        _ = (((N₁ - k) - s₁) * ((N₂ - (K - k)) + 1)) * (a0 * b0) := by ac_rfl
    have hPT : (a0 * b0) * ((N₁ - k) * (((N₂ - (K - k)) + 1) - s₂)) =
        ((N₁ - k) * (((N₂ - (K - k)) + 1) - s₂)) * (a0 * b0) := by ac_rfl
    have hnumk := hnum (N₁ - k) ((N₂ - (K - k)) + 1) s₁ s₂ hs1le hs2le1
    constructor
    · constructor
      · intro hPQ
        have hmul := Nat.mul_le_mul_right
          ((N₁ - k) * (((N₂ - (K - k)) + 1) - s₂)) hPQ
        rw [hPT, hQT] at hmul
        have hle := Nat.le_of_mul_le_mul_right hmul hPpos
        exact hnumk.2.mp hle
      · intro hCA
        have hSR := hnumk.2.mpr hCA
        have hmul := Nat.mul_le_mul_right (a0 * b0) hSR
        rw [← hPT, ← hQT] at hmul
        exact Nat.le_of_mul_le_mul_right hmul hTpos
    · constructor
      · intro hQP
        have hmul := Nat.mul_le_mul_right
          ((N₁ - k) * (((N₂ - (K - k)) + 1) - s₂)) hQP
        rw [hQT, hPT] at hmul
        have hle := Nat.le_of_mul_le_mul_right hmul hPpos
        exact hnumk.1.mp hle
      · intro hAC
        have hSR := hnumk.1.mpr hAC
        have hmul := Nat.mul_le_mul_right (a0 * b0) hSR
        rw [← hQT, ← hPT] at hmul
        exact Nat.le_of_mul_le_mul_right hmul hTpos
  -- The interval `[L, U]` lies inside the physically possible range.
  have hLfeas : K - N₂ ≤ K - (N₂ - s₂) := by omega
  have hUfeas : min K (N₁ - s₁) ≤ min K N₁ :=
    le_min (min_le_left _ _) (le_trans (min_le_right _ _) (Nat.sub_le _ _))
  -- `C` is nondecreasing and `A` is nonincreasing (as functions of `k`).
  have hCmono : ∀ u v : ℕ, u ≤ v → v ≤ K →
      s₁ * (N₂ - (K - u) + 1) ≤ s₁ * (N₂ - (K - v) + 1) := by
    intro u v huv hvK
    exact Nat.mul_le_mul_left s₁ (by omega)
  have hAanti : ∀ u v : ℕ, u ≤ v →
      s₂ * (N₁ - v) ≤ s₂ * (N₁ - u) := by
    intro u v huv
    exact Nat.mul_le_mul_left s₂ (by omega)
  -- Chaining Part 2 steps upward.
  have hchain_up : ∀ d j : ℕ, K - (N₂ - s₂) ≤ j → j + d ≤ min K (N₁ - s₁) →
      (∀ t, j ≤ t → t < j + d → s₁ * (N₂ - (K - t) + 1) ≤ s₂ * (N₁ - t)) →
      (N₁ - j).choose s₁ * (N₂ - (K - j)).choose s₂ ≤
        (N₁ - (j + d)).choose s₁ * (N₂ - (K - (j + d))).choose s₂ := by
    intro d
    induction d with
    | zero =>
      intro j _ _ _
      rw [Nat.add_zero]
    | succ d ih =>
      intro j hjL hjd hsteps
      have h1 := ih j hjL (by omega) (fun t ht ht2 => hsteps t ht (by omega))
      have h2 := (hstep (j + d) (by omega) (by omega)).1.mpr
        (hsteps (j + d) (Nat.le_add_right j d) (by omega))
      have e : j + (d + 1) = (j + d) + 1 := by omega
      rw [e]
      exact le_trans h1 h2
  -- Chaining Part 2 steps downward.
  have hchain_down : ∀ d j : ℕ, K - (N₂ - s₂) ≤ j → j + d ≤ min K (N₁ - s₁) →
      (∀ t, j ≤ t → t < j + d → s₂ * (N₁ - t) ≤ s₁ * (N₂ - (K - t) + 1)) →
      (N₁ - (j + d)).choose s₁ * (N₂ - (K - (j + d))).choose s₂ ≤
        (N₁ - j).choose s₁ * (N₂ - (K - j)).choose s₂ := by
    intro d
    induction d with
    | zero =>
      intro j _ _ _
      rw [Nat.add_zero]
    | succ d ih =>
      intro j hjL hjd hsteps
      have h1 := ih j hjL (by omega) (fun t ht ht2 => hsteps t ht (by omega))
      have h2 := (hstep (j + d) (by omega) (by omega)).2.mpr
        (hsteps (j + d) (Nat.le_add_right j d) (by omega))
      have e : j + (d + 1) = (j + d) + 1 := by omega
      rw [e]
      exact le_trans h2 h1
  -- Part 3: global maximizers are exactly the points favored by both neighbors.
  have hthird : ∀ k, K - (N₂ - s₂) ≤ k → k ≤ min K (N₁ - s₁) →
      ((∀ j, K - N₂ ≤ j → j ≤ min K N₁ →
          (N₁ - j).choose s₁ * (N₂ - (K - j)).choose s₂ ≤
            (N₁ - k).choose s₁ * (N₂ - (K - k)).choose s₂) ↔
        (k = K - (N₂ - s₂) ∨
          s₁ * (N₂ - (K - (k - 1)) + 1) ≤ s₂ * (N₁ - (k - 1))) ∧
        (k = min K (N₁ - s₁) ∨ s₂ * (N₁ - k) ≤ s₁ * (N₂ - (K - k) + 1))) := by
    intro k hkL hkU
    have hkK : k ≤ K := le_trans hkU (min_le_left _ _)
    constructor
    · intro hglob
      constructor
      · by_cases hke : k = K - (N₂ - s₂)
        · exact Or.inl hke
        · right
          have h1 : K - (N₂ - s₂) ≤ k - 1 := by omega
          have h2 : k - 1 < min K (N₁ - s₁) := by omega
          have hstep' := (hstep (k - 1) h1 h2).1
          apply hstep'.mp
          have e : k - 1 + 1 = k := by omega
          rw [e]
          exact hglob (k - 1) (le_trans hLfeas h1)
            (le_trans (Nat.sub_le _ _) (le_trans hkU hUfeas))
      · by_cases hke : k = min K (N₁ - s₁)
        · exact Or.inl hke
        · right
          have h2 : k < min K (N₁ - s₁) := by omega
          have hk1U : k + 1 ≤ min K (N₁ - s₁) := by omega
          apply (hstep k hkL h2).2.mp
          exact hglob (k + 1)
            (le_trans hLfeas (le_trans hkL (Nat.le_succ k)))
            (le_trans hk1U hUfeas)
    · intro hcond
      intro j hjlo hjhi
      by_cases hjint : K - (N₂ - s₂) ≤ j ∧ j ≤ min K (N₁ - s₁)
      · obtain ⟨hjL, hjU⟩ := hjint
        rcases le_total j k with hjk | hjk
        · have hsteps : ∀ t, j ≤ t → t < j + (k - j) →
              s₁ * (N₂ - (K - t) + 1) ≤ s₂ * (N₁ - t) := by
            intro t ht ht2
            rcases hcond.1 with hke | hprev
            · exfalso; omega
            · have ht1 : t ≤ k - 1 := by omega
              have hk1K : k - 1 ≤ K := le_trans (Nat.sub_le _ _) hkK
              exact le_trans (le_trans (hCmono t (k - 1) ht1 hk1K) hprev)
                (hAanti t (k - 1) ht1)
          have hchain := hchain_up (k - j) j hjL (by omega) hsteps
          have e : j + (k - j) = k := by omega
          rw [e] at hchain
          exact hchain
        · have hsteps : ∀ t, k ≤ t → t < k + (j - k) →
              s₂ * (N₁ - t) ≤ s₁ * (N₂ - (K - t) + 1) := by
            intro t ht ht2
            rcases hcond.2 with hke | hnext
            · exfalso; omega
            · exact le_trans (le_trans (hAanti k t ht) hnext)
                (hCmono k t ht (by omega))
          have hchain := hchain_down (j - k) k hkL (by omega) hsteps
          have e : k + (j - k) = j := by omega
          rw [e] at hchain
          exact hchain
      · have hMj : (N₁ - j).choose s₁ * (N₂ - (K - j)).choose s₂ = 0 := by
          by_contra hc
          apply hjint
          exact (hpos j hjlo hjhi).mp (Nat.pos_of_ne_zero hc)
        rw [hMj]
        exact Nat.zero_le _
  exact ⟨fun k a b => hpos k a b, fun k a b => hstep k a b,
    fun k a b => hthird k a b⟩
