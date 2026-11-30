-- Prove2me | Definitions.hex_e4.hex_50.Def_IMCEPTAS_Cells
-- name    : IMCEPTAS_Cells
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:16.860527+00:00
-- url     : https://prove2.me/theorems/e45017ed-ca26-471f-9d76-cc59eaf4abaf
-- title:
--   EPTAS for interval Max-Cut: cell, group and W procedures
-- statement:
--   The cell and group procedures of the program of Theorem 1.1 (Section 4 of the source), with correctness and cost proofs in the `Light` language.
--
--   1. **Cells**: for every cell $C$ of the complete binary hierarchy ($1 \le C < 8M$), its left end, length, depth and parent, in $O(n^2)$ steps.
--   2. **Groups**: for every retained vertex its group representative and the group size; for every group $g$ the step $\delta_g = \max(1, \lfloor p|g|/(16q) \rfloor)$ and the size of its allowed set $D_g$.
--   3. **W**: the number $W(C)$ of retained vertices anchored in the subtree of $C$, computed bottom-up.
--
--   The file also contains the cell arithmetic used here and in the reconstruction (anchors are valid cells, the recursion for $W$). This is a building block of the formal proof of Theorem 1.1.
-- source:
--   Ahmadzadeh, Alimi: An EPTAS for Max-Cut on Interval Graphs (STOC 2027 submission #636), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/636.pdf, Sections 4-5 and Theorem 1.1

import Definitions.hex_72.hex_ac.Def_IMCEPTAS_Core

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F3

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Classical

theorem bigM_eq (n : ℕ) : bigM n = 2 ^ Nat.clog 2 (2 * n + 1) := rfl

theorem bigM_pos (n : ℕ) : 1 ≤ bigM n := Nat.one_le_two_pow

theorem bigM_ge (n : ℕ) : 2 * n + 1 ≤ bigM n := Nat.le_pow_clog (by norm_num) _

theorem four_bigM (n : ℕ) : 4 * bigM n = 2 ^ (Nat.clog 2 (2 * n + 1) + 2) := by
  rw [bigM_eq, pow_add]; ring

theorem log_two_mul (C : ℕ) (hC : 1 ≤ C) : Nat.log 2 (2 * C) = Nat.log 2 C + 1 := by
  rw [mul_comm]; exact Nat.log_mul_base (by norm_num) (by omega)

theorem log_two_mul_add_one (C : ℕ) (hC : 1 ≤ C) :
    Nat.log 2 (2 * C + 1) = Nat.log 2 C + 1 := by
  have h1 := Nat.log_div_base 2 (2 * C + 1)
  have h2 : (2 * C + 1) / 2 = C := by omega
  rw [h2] at h1
  have h3 : 1 ≤ Nat.log 2 (2 * C + 1) := by
    apply Nat.le_log_of_pow_le (by norm_num); omega
  omega

theorem log_lt_of_cell (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) :
    Nat.log 2 C ≤ Nat.clog 2 (2 * n + 1) + 2 := by
  have : C < 2 ^ (Nat.clog 2 (2 * n + 1) + 3) := by
    rw [bigM_eq] at hC'; rw [pow_add]; linarith
  have := Nat.log_lt_of_lt_pow (by omega) this
  omega

theorem cellLen_eq (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) :
    cellLen n C = 2 ^ (Nat.clog 2 (2 * n + 1) + 2 - Nat.log 2 C) := by
  unfold cellLen cellDepth
  rw [four_bigM, Nat.pow_div (log_lt_of_cell n C hC hC') (by norm_num)]

theorem cellLen_leaf (n C : ℕ) (hC : 4 * bigM n ≤ C) (hC' : C < 8 * bigM n) :
    cellLen n C = 1 := by
  have h1 : 1 ≤ C := le_trans (by have := bigM_pos n; omega) hC
  rw [cellLen_eq n C h1 hC']
  have := log_lt_of_cell n C h1 hC'
  have : Nat.clog 2 (2 * n + 1) + 2 ≤ Nat.log 2 C := by
    apply Nat.le_log_of_pow_le (by norm_num); rw [← four_bigM]; exact hC
  have : Nat.clog 2 (2 * n + 1) + 2 - Nat.log 2 C = 0 := by omega
  rw [this]; rfl

theorem log_lt_inner (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 4 * bigM n) :
    Nat.log 2 C < Nat.clog 2 (2 * n + 1) + 2 := by
  apply Nat.log_lt_of_lt_pow (by omega); rw [← four_bigM]; exact hC'

theorem cellLen_two_mul (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 4 * bigM n) :
    cellLen n C = 2 * cellLen n (2 * C) := by
  rw [cellLen_eq n C hC (by omega), cellLen_eq n (2 * C) (by omega) (by omega), log_two_mul C hC]
  have := log_lt_inner n C hC hC'
  rw [← pow_succ']; congr 1; omega

theorem cellLen_two_mul_add_one (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 4 * bigM n) :
    cellLen n (2 * C + 1) = cellLen n (2 * C) := by
  rw [cellLen_eq n _ (by omega) (by omega), cellLen_eq n (2 * C) (by omega) (by omega),
    log_two_mul C hC, log_two_mul_add_one C hC]

theorem cellLen_pos (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) : 1 ≤ cellLen n C := by
  rw [cellLen_eq n C hC hC']; exact Nat.one_le_two_pow

theorem cellLo_one (n : ℕ) : cellLo n 1 = -2 * (bigM n : ℤ) := by
  simp [cellLo, cellDepth]

theorem cellDepth_two_mul (C : ℕ) (hC : 1 ≤ C) : cellDepth (2 * C) = cellDepth C + 1 :=
  log_two_mul C hC

theorem cellDepth_two_mul_add_one (C : ℕ) (hC : 1 ≤ C) :
    cellDepth (2 * C + 1) = cellDepth C + 1 := log_two_mul_add_one C hC

theorem cellLo_two_mul (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 4 * bigM n) :
    cellLo n (2 * C) = cellLo n C := by
  unfold cellLo
  rw [show cellDepth (2 * C) = cellDepth C + 1 from cellDepth_two_mul C hC,
    cellLen_two_mul n C hC hC']
  have hp : 2 ^ cellDepth C ≤ C := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ]
  have : 2 * C - 2 ^ cellDepth C * 2 = 2 * (C - 2 ^ cellDepth C) := by omega
  rw [this]; push_cast; ring

theorem cellLo_two_mul_add_one (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 4 * bigM n) :
    cellLo n (2 * C + 1) = cellLo n C + cellLen n (2 * C) := by
  unfold cellLo
  rw [show cellDepth (2 * C + 1) = cellDepth C + 1 from cellDepth_two_mul_add_one C hC,
    cellLen_two_mul_add_one n C hC hC', cellLen_two_mul n C hC hC']
  have hp : 2 ^ cellDepth C ≤ C := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ]
  have : 2 * C + 1 - 2 ^ cellDepth C * 2 = 2 * (C - 2 ^ cellDepth C) + 1 := by omega
  rw [this]; push_cast; ring

theorem inSubtree_iff (C a : ℕ) :
    InSubtree C a ↔ a = C ∨ InSubtree (2 * C) a ∨ InSubtree (2 * C + 1) a := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · left; simpa using hk
    · right
      have : a / 2 ^ k / 2 = C := by rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact hk
      rcases Nat.even_or_odd (a / 2 ^ k) with ⟨r, hr⟩ | ⟨r, hr⟩
      · left; exact ⟨k, by omega⟩
      · right; exact ⟨k, by omega⟩
  · rintro (h | ⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨0, by simp [h]⟩
    · exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, hk]; omega⟩
    · exact ⟨k + 1, by rw [pow_succ, ← Nat.div_div_eq_div_mul, hk]; omega⟩

theorem div_pow_le (a k : ℕ) : a / 2 ^ k ≤ a := Nat.div_le_self _ _

theorem inSubtree_le (C a : ℕ) (h : InSubtree C a) : C ≤ a := by
  obtain ⟨k, hk⟩ := h; rw [← hk]; exact Nat.div_le_self _ _

theorem not_inSubtree_both (C a : ℕ) (hC1 : 1 ≤ C) :
    ¬ (InSubtree (2 * C) a ∧ InSubtree (2 * C + 1) a) := by
  rintro ⟨⟨k, hk⟩, ⟨j, hj⟩⟩
  rcases lt_trichotomy k j with h | h | h
  · have : a / 2 ^ j = a / 2 ^ k / 2 ^ (j - k) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    rw [this, hk] at hj
    have : 2 * C / 2 ^ (j - k) ≤ C := by
      have : 2 ≤ 2 ^ (j - k) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2 * C / 2 ^ (j - k) ≤ 2 * C / 2 := Nat.div_le_div_left this (by norm_num)
        _ = C := by omega
    omega
  · subst h; omega
  · have : a / 2 ^ k = a / 2 ^ j / 2 ^ (k - j) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 2; omega
    rw [this, hj] at hk
    have : (2 * C + 1) / 2 ^ (k - j) ≤ C := by
      have : 2 ≤ 2 ^ (k - j) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc (2 * C + 1) / 2 ^ (k - j) ≤ (2 * C + 1) / 2 := Nat.div_le_div_left this (by norm_num)
        _ = C := by omega
    omega

theorem inSubtree_leaf (C a : ℕ) (n : ℕ) (hC : 4 * bigM n ≤ C) (ha : a < 8 * bigM n) :
    InSubtree C a ↔ a = C := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simpa using hk
    · exfalso
      have : a / 2 ^ (k + 1) ≤ a / 2 := Nat.div_le_div_left
        (by calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by norm_num)
      omega
  · rintro rfl; exact ⟨0, by simp⟩

end IntervalMaxCutEPTAS.Impl.F3
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F3

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Classical

variable {n : ℕ}

noncomputable def cnt (p : Fin n → Prop) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun u : Fin n => u.val < j ∧ p u)).card

theorem cnt_zero (p : Fin n → Prop) : cnt p 0 = 0 := by simp [cnt]

theorem cnt_succ (p : Fin n → Prop) (j : ℕ) (hj : j < n) :
    cnt p (j + 1) = cnt p j + if p ⟨j, hj⟩ then 1 else 0 := by
  unfold cnt
  have : Finset.univ.filter (fun u : Fin n => u.val < j + 1 ∧ p u) =
      Finset.univ.filter (fun u : Fin n => u.val < j ∧ p u) ∪
        (if p ⟨j, hj⟩ then {⟨j, hj⟩} else ∅) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    split_ifs with hp
    · simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inl ⟨h, h2⟩
        · exact Or.inr (Fin.ext h)
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨by omega, h2⟩
        · exact ⟨by simp, hp⟩
    · simp only [Finset.notMem_empty, or_false]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact ⟨h, h2⟩
        · exact absurd (show u = ⟨j, hj⟩ from Fin.ext h) (fun e => hp (e ▸ h2))
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  rw [this, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · split_ifs
    · simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp

theorem cnt_full (p : Fin n → Prop) : cnt p n = (Finset.univ.filter p).card := by
  unfold cnt; congr 1; ext u; simp

theorem cnt_le (p : Fin n → Prop) (j : ℕ) : cnt p j ≤ n := by
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

variable (S : Setup n)

theorem mem_groupOf (v u : Fin n) :
    u ∈ groupOf S v ↔ ¬ Rejected S u ∧ anchor S u = anchor S v ∧ scale S u = scale S v ∧
      A S u = A S v ∧ B S u = B S v := by
  simp [groupOf, key]

theorem self_mem_groupOf (v : Fin n) (hv : ¬ Rejected S v) : v ∈ groupOf S v := by
  simp [groupOf, hv]

theorem rep_eq (v r : Fin n) (hr : r ∈ groupOf S v) (hmin : ∀ u ∈ groupOf S v, r ≤ u) :
    rep S v = r := by
  have hne : (groupOf S v).Nonempty := ⟨r, hr⟩
  unfold rep
  rw [dif_pos hne]
  exact le_antisymm (Finset.min'_le _ _ hr) (Finset.le_min' _ _ _ hmin)

theorem mem_groups (g : Fin n) : g ∈ groups S ↔ ¬ Rejected S g ∧ rep S g = g := by
  constructor
  · intro h
    simp only [groups, Finset.mem_filter, Finset.mem_univ, true_and, IsGroupRep] at h
    exact ⟨h.1, rep_eq S g g (self_mem_groupOf S g h.1) h.2⟩
  · rintro ⟨h1, h2⟩
    simp only [groups, Finset.mem_filter, Finset.mem_univ, true_and, IsGroupRep]
    refine ⟨h1, fun u hu => ?_⟩
    have hne : (groupOf S g).Nonempty := ⟨g, self_mem_groupOf S g h1⟩
    have : rep S g ≤ u := by
      unfold rep; rw [dif_pos hne]; exact Finset.min'_le _ _ hu
    rwa [h2] at this

theorem delta_eq (p q : ℕ) (hq : 0 < q) (g : Fin n) :
    delta S (gam p q) g = max 1 (p * gsize S g / (16 * q)) := by
  unfold delta gam
  congr 1
  have : (p : ℝ) / q / 16 * (gsize S g : ℝ) = ((p * gsize S g : ℕ) : ℝ) / ((16 * q : ℕ) : ℝ) := by
    push_cast
    have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
  rw [this, Nat.floor_div_eq_div]

theorem card_filter_dvd (N δ : ℕ) (hδ : 1 ≤ δ) :
    ((Finset.range (N + 1)).filter (fun x => δ ∣ x)).card = N / δ + 1 := by
  have h := Nat.card_multiples' N δ
  have : (Finset.range (N + 1)).filter (fun x => δ ∣ x) =
      insert 0 ((Finset.range N.succ).filter (fun k => k ≠ 0 ∧ δ ∣ k)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Nat.succ_eq_add_one]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨h1, hx, h2⟩
    · rintro (rfl | ⟨h1, -, h2⟩)
      · exact ⟨by omega, dvd_zero _⟩
      · exact ⟨h1, h2⟩
  rw [this, Finset.card_insert_of_notMem (by simp), h]

theorem Dset_card (γ : ℝ) (g : Fin n) :
    (Dset S γ g).card = gsize S g / delta S γ g + 1 +
      (if delta S γ g ∣ gsize S g then 0 else 1) := by
  have hδ : 1 ≤ delta S γ g := le_max_left _ _
  unfold Dset
  split_ifs with h
  · rw [Finset.insert_eq_of_mem (by simp [h]), card_filter_dvd _ _ hδ]
  · rw [Finset.card_insert_of_notMem (by simp [h]), card_filter_dvd _ _ hδ]

theorem descend_valid (a b : ℤ) (fuel : ℕ) : ∀ C, 1 ≤ C → C < 8 * bigM n →
    1 ≤ descend n a b fuel C ∧ descend n a b fuel C < 8 * bigM n := by
  induction fuel with
  | zero => intro C h1 h2; exact ⟨h1, h2⟩
  | succ f ih =>
    intro C h1 h2
    have hin : 2 ≤ cellLen n C → C < 4 * bigM n := by
      intro h
      by_contra hc
      rw [cellLen_leaf n C (by omega) h2] at h; omega
    simp only [descend]
    split_ifs with h h'
    · exact ih _ (by omega) (by have := hin h.1; omega)
    · exact ih _ (by omega) (by have := hin h'.1; omega)
    · exact ⟨h1, h2⟩

theorem homeLen_pow (v : Fin n) :
    ∃ e, e ≤ Nat.clog 2 (2 * n + 1) + 2 ∧ homeLen S v = 2 ^ e := by
  unfold homeLen scale
  rw [four_bigM, ← pow_add]
  rcases le_total (Nat.clog 2 (2 * n + 1) + 2) (Nat.log 2 (rankLen S v) + S.b) with h | h
  · refine ⟨_, le_rfl, ?_⟩
    exact min_eq_left (Nat.pow_le_pow_right (by norm_num) h)
  · refine ⟨_, h, ?_⟩
    exact min_eq_right (Nat.pow_le_pow_right (by norm_num) h)

theorem home_valid (v : Fin n) (hθ : S.θ < 2 * bigM n) :
    1 ≤ home S v ∧ home S v < 8 * bigM n := by
  obtain ⟨e, he, hD⟩ := homeLen_pow S v
  set c := Nat.clog 2 (2 * n + 1) with hc
  have hl1 : 1 ≤ S.ρ.l v := (S.ρ.range (Sum.inl v)).1
  have hl2 : S.ρ.l v ≤ 2 * n := (S.ρ.range (Sum.inl v)).2
  have hM := bigM_ge n
  have h4M : 4 * bigM n = 2 ^ (c + 2) := four_bigM n
  set x : ℕ := S.ρ.l v + 2 * bigM n - S.θ with hx
  have hX : sl S v + 2 * (bigM n : ℤ) = (x : ℤ) := by
    simp only [sl, hx]; push_cast [show S.θ ≤ S.ρ.l v + 2 * bigM n by omega]; ring
  have hx4 : x < 2 ^ (c + 2) := by omega
  have hlog : Nat.log 2 (4 * bigM n) = c + 2 := by rw [h4M, Nat.log_pow (by norm_num)]
  have hlogD : Nat.log 2 (homeLen S v) = e := by rw [hD, Nat.log_pow (by norm_num)]
  have hq : x / 2 ^ e < 2 ^ (c + 2 - e) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show c + 2 - e + e = c + 2 by omega]
  unfold home
  rw [hlog, hlogD, hX, hD]
  have : ((x : ℤ) / ((2 ^ e : ℕ) : ℤ)).toNat = x / 2 ^ e := by
    rw [← Int.natCast_div, Int.toNat_natCast]
  rw [this]
  constructor
  · have : 1 ≤ 2 ^ (c + 2 - e) := Nat.one_le_two_pow
    omega
  · have : 2 ^ (c + 2 - e) * 2 ≤ 8 * bigM n := by
      rw [show 8 * bigM n = 4 * bigM n * 2 by ring, h4M]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

theorem anchor_valid (v : Fin n) (hθ : S.θ < 2 * bigM n) :
    1 ≤ anchor S v ∧ anchor S v < 8 * bigM n := by
  obtain ⟨h1, h2⟩ := home_valid S v hθ
  exact descend_valid _ _ _ _ h1 h2

noncomputable def cntA (C : ℕ) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => ¬ Rejected S v ∧ anchor S v = C)).card

theorem W_leaf (hθ : S.θ < 2 * bigM n) (C : ℕ) (hC : 4 * bigM n ≤ C) : W S C = cntA S C := by
  unfold W VC cntA
  congr 1; ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [inSubtree_leaf C _ n hC (anchor_valid S v hθ).2]

theorem W_rec (C : ℕ) (hC : 1 ≤ C) :
    W S C = cntA S C + W S (2 * C) + W S (2 * C + 1) := by
  unfold W cntA
  have hsplit : VC S C = (Finset.univ.filter (fun v : Fin n => ¬ Rejected S v ∧ anchor S v = C)) ∪
      VC S (2 * C) ∪ VC S (2 * C + 1) := by
    ext v
    simp only [VC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [inSubtree_iff C (anchor S v)]
    tauto
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [VC, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have := inSubtree_le _ _ h2.2
    omega
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [VC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1 | h1
    · have := inSubtree_le _ _ h2.2; omega
    · exact not_inSubtree_both C _ hC ⟨h1.2, h2.2⟩

theorem W_le (C : ℕ) : W S C ≤ n := by
  unfold W; exact (Finset.card_filter_le _ _).trans (by simp)

theorem cntA_le (C : ℕ) : cntA S C ≤ n := by
  unfold cntA; exact (Finset.card_filter_le _ _).trans (by simp)

end IntervalMaxCutEPTAS.Impl.F3
end

section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IntervalMaxCutEPTAS.Impl.F3

open IntervalMaxCutEPTAS.Scheme IntervalMaxCutEPTAS.Impl Light Classical

section Helpers
variable {lim : Limits} {P : Program} {d : ℕ}

theorem setVB {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr} {s : Stmt}
    (V : ℤ) (hV : e.val σ = V) (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setv x V) (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  Ends.setB hs hT (by rw [hV]; exact h)

theorem setVL {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {e : Expr}
    (V : ℤ) (hV : e.val σ = V) (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Q (σ.setv x V)) : Ends lim P d (.set x e) σ T Q :=
  Ends.setL hs hT (by rw [hV]; exact h)

theorem loadB {σ : State} {T : ℕ} {Q : State → Prop} {x : ℕ} {a : Expr} {s : Stmt}
    (N : ℕ) (hN : a.val σ = N) (ha : a.Safe lim σ) (hNs : N < lim.space) (hT : a.cost + 2 ≤ T)
    (h : Ends lim P d s (σ.setv x (σ.mem N)) (T - (a.cost + 2)) Q) :
    Ends lim P d (.seq (.set x (M a)) s) σ T Q := by
  refine Ends.setB ⟨ha, ?_⟩ hT ?_
  · rw [hN]; exact ⟨by omega, by exact_mod_cast hNs⟩
  · have : (M a).val σ = σ.mem N := by
      show σ.mem (a.val σ).toNat = _; rw [hN, Int.toNat_natCast]
    rw [this]; exact h

theorem storeNB {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr} {s : Stmt}
    (N : ℕ) (V : ℤ) (hN : a.val σ = N) (hV : e.val σ = V) (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hNs : N < lim.space) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s (σ.setm N V) (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) σ T Q := by
  refine Ends.storeB ha he ?_ hT ?_
  · rw [hN]; exact ⟨by omega, by exact_mod_cast hNs⟩
  · rw [hN, hV, Int.toNat_natCast]; exact h

theorem storeNL {σ : State} {T : ℕ} {Q : State → Prop} {a e : Expr}
    (N : ℕ) (V : ℤ) (hN : a.val σ = N) (hV : e.val σ = V) (ha : a.Safe lim σ) (he : e.Safe lim σ)
    (hNs : N < lim.space) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q (σ.setm N V)) : Ends lim P d (.store a e) σ T Q := by
  refine Ends.storeL ha he ?_ hT ?_
  · rw [hN]; exact ⟨by omega, by exact_mod_cast hNs⟩
  · rw [hN, hV, Int.toNat_natCast]; exact h

end Helpers

theorem frame_upd (m m' : ℕ → ℤ) (lo len N : ℕ) (V : ℤ) (hF : Frame m m' [(lo, len)])
    (h1 : lo ≤ N) (h2 : N < lo + len) : Frame m (Function.update m' N V) [(lo, len)] := by
  intro a ha
  have ha' := ha (lo, len) (by simp)
  rw [Function.update_apply, if_neg (by simp at ha'; omega)]
  exact hF a ha

theorem upd_ne (m : ℕ → ℤ) (N : ℕ) (V : ℤ) (a : ℕ) (h : a ≠ N) :
    Function.update m N V a = m a := Function.update_of_ne h V m

theorem upd_eq (m : ℕ → ℤ) (N : ℕ) (V : ℤ) (a : ℕ) (h : a = N) :
    Function.update m N V a = V := by subst h; exact Function.update_self a V m

theorem frame_refl (m : ℕ → ℤ) (W : List (ℕ × ℕ)) : Frame m m W := fun _ _ => rfl

theorem bigM_le (n : ℕ) : bigM n ≤ 4 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bigM]
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 * n + 1) (by norm_num) (by omega)
    have hc : 1 ≤ Nat.clog 2 (2 * n + 1) := by
      rw [Nat.one_le_iff_ne_zero]; intro h0
      have := Nat.le_pow_clog (b := 2) (by norm_num) (2 * n + 1); rw [h0] at this; omega
    have : bigM n = 2 * 2 ^ (Nat.clog 2 (2 * n + 1)).pred := by
      rw [bigM_eq, ← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    omega

theorem cellLo_bounds (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) :
    -2 * (bigM n : ℤ) ≤ cellLo n C ∧ cellLo n C + cellLen n C ≤ 2 * (bigM n : ℤ) := by
  have hd := log_lt_of_cell n C hC hC'
  have hp : 2 ^ Nat.log 2 C ≤ C := Nat.pow_log_le_self 2 (by omega)
  have hp2 : C < 2 ^ (Nat.log 2 C + 1) := Nat.lt_pow_succ_log_self (by norm_num) C
  have hlen := cellLen_eq n C hC hC'
  have hprod : 2 ^ Nat.log 2 C * cellLen n C = 4 * bigM n := by
    rw [hlen, ← pow_add, four_bigM]; congr 1; omega
  have hlt : C - 2 ^ Nat.log 2 C + 1 ≤ 2 ^ Nat.log 2 C := by rw [pow_succ] at hp2; omega
  have h3 : (C - 2 ^ Nat.log 2 C + 1) * cellLen n C ≤ 4 * bigM n := by
    rw [← hprod]; exact Nat.mul_le_mul_right _ hlt
  unfold cellLo cellDepth
  constructor
  · have : (0 : ℤ) ≤ ((C - 2 ^ Nat.log 2 C : ℕ) : ℤ) * (cellLen n C : ℤ) := by positivity
    linarith
  · have h4 : (((C - 2 ^ Nat.log 2 C + 1) * cellLen n C : ℕ) : ℤ) ≤ ((4 * bigM n : ℕ) : ℤ) := by
      exact_mod_cast h3
    push_cast at h4
    unfold cellLen cellDepth at h4 ⊢
    linarith

theorem cellDepth_le (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) : cellDepth C ≤ n + 3 := by
  have := log_lt_of_cell n C hC hC'
  have : Nat.clog 2 (2 * n + 1) ≤ n + 1 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  unfold cellDepth; omega

theorem cellLen_le (n C : ℕ) (hC : 1 ≤ C) (hC' : C < 8 * bigM n) : cellLen n C ≤ 4 * bigM n := by
  unfold cellLen; exact Nat.div_le_self _ _

def cP1 : Stmt :=
  .set 5 (k 1) ;;
  .while (v 5 <' k 2 *' v 0 +' k 1) (.set 5 (v 5 *' k 2)) ;;
  .set 12 (k 4 *' v 5) ;;
  .set 8 (k 3 +' k 29 *' v 0) ;;
  .set 9 (v 8 +' v 1) ;;
  .set 10 (v 9 +' v 1) ;;
  .set 11 (v 10 +' v 1)

def cP2 : Stmt := forL 6 (v 12) (v 1) (.store (v 9 +' v 6) (k 1))

def cB3 : Stmt :=
  .set 7 (v 12 -' v 6) ;;
  .set 13 (v 7 +' v 7) ;;
  .set 14 (M (v 9 +' v 13)) ;;
  .store (v 9 +' v 7) (k 2 *' v 14)

def cP3 : Stmt := forL 6 (k 1) (v 12) cB3

def cP4 : Stmt :=
  .store (v 8 +' k 1) (k 0 -' k 2 *' v 5) ;;
  .store (v 10 +' k 1) (k 0) ;;
  .store (v 11 +' k 1) (k 0)

def cB5 : Stmt :=
  .set 13 (v 6 +' v 6) ;;
  .set 14 (M (v 8 +' v 6)) ;;
  .set 15 (M (v 10 +' v 6)) ;;
  .set 16 (M (v 9 +' v 13)) ;;
  .set 7 (v 8 +' v 13) ;;
  .store (v 7) (v 14) ;;
  .store (v 7 +' k 1) (v 14 +' v 16) ;;
  .set 7 (v 10 +' v 13) ;;
  .store (v 7) (v 15 +' k 1) ;;
  .store (v 7 +' k 1) (v 15 +' k 1) ;;
  .set 7 (v 11 +' v 13) ;;
  .store (v 7) (v 6) ;;
  .store (v 7 +' k 1) (v 6)

def cP5 : Stmt := forL 6 (k 1) (v 12) cB5

def bodyCells : Stmt := cP1 ;; cP2 ;; cP3 ;; cP4 ;; cP5

def CBase (n K : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 5 = (bigM n : ℤ) ∧ σ.loc 12 = ((4 * bigM n : ℕ) : ℤ) ∧
    σ.loc 8 = (cb n K 0 : ℤ) ∧ σ.loc 9 = (cb n K 1 : ℤ) ∧ σ.loc 10 = (cb n K 2 : ℤ) ∧
    σ.loc 11 = (cb n K 3 : ℤ)

theorem CBase.setv {n K : ℕ} {σ : State} (h : CBase n K σ) (x : ℕ) (a : ℤ)
    (hx : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 5 ∧ x ≠ 12 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 ∧ x ≠ 11) :
    CBase n K (σ.setv x a) := by
  obtain ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ := h
  obtain ⟨x0, x1, x5, x12, x8, x9, x10, x11⟩ := hx
  simp only [CBase, State.setv_loc, Function.update_apply]
  simp [Ne.symm x0, Ne.symm x1, Ne.symm x5, Ne.symm x12, Ne.symm x8, Ne.symm x9, Ne.symm x10,
    Ne.symm x11, h0, h1, h5, h12, h8, h9, h10, h11]

theorem CBase.setm {n K : ℕ} {σ : State} (h : CBase n K σ) (a : ℕ) (e : ℤ) :
    CBase n K (σ.setm a e) := h

section CellsProof

variable {lim : Limits} {P : Program} {d : ℕ}

theorem cP1_spec (n K b p q : ℕ) (mem : ℕ → ℤ) (hK : K = 8 * bigM n)
    (hS : 3 + 29 * n + 8 * K ≤ lim.space) (hW : 4 * (lim.space : ℤ) + 1 ≤ lim.word) :
    Ends lim P d cP1 ⟨frame (stdArgs n K b p q), mem⟩ (12 * n + 52)
      (fun σ => CBase n K σ ∧ σ.mem = mem) := by
  set c := Nat.clog 2 (2 * n + 1) with hc
  have hcle : c ≤ n + 1 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]; omega
  have hlt : ∀ i < c, 2 ^ i < 2 * n + 1 := fun i hi => (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
  have hge : 2 * n + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have hMle := bigM_le n
  have hMeq : bigM n = 2 ^ c := rfl
  have hw' : (8 * n + 8 : ℤ) ≤ lim.word := by
    have : (8 * n + 8 : ℕ) ≤ lim.space := by omega
    have : ((8 * n + 8 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    push_cast at this; linarith
  unfold cP1
  refine Ends.setB (by simp [k]; omega) (by simp) ?_
  refine Ends.whileB (I := fun i σ => σ.loc 0 = n ∧ σ.loc 1 = K ∧ σ.loc 5 = 2 ^ i ∧ σ.mem = mem)
    c 4 ?_ (by simp; nlinarith) ?_ ?_
  · simp [State.setv, frame, stdArgs]
  · rintro i σ hi ⟨h0, h1, h5, h2⟩
    have e1 : ((2 ^ i : ℕ) : ℤ) < 2 * n + 1 := by exact_mod_cast hlt i hi
    push_cast at e1
    have e2 : (0:ℤ) ≤ 2 ^ i := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [h0, h5, abs_le]; constructorm* _ ∧ _ <;> nlinarith
    · simp [h0, h5]; linarith
    · refine Ends.setL (by simp [h5, abs_le]; constructorm* _ ∧ _ <;> nlinarith) (by simp) ?_
      simp [State.setv, h0, h1, h2, h5, pow_succ]
  · rintro σ ⟨h0, h1, h5, h2⟩
    have hM5 : σ.loc 5 = (bigM n : ℤ) := by rw [h5, hMeq]; push_cast; ring
    have hMz : ((bigM n : ℕ) : ℤ) ≤ 4 * n + 1 := by exact_mod_cast hMle
    have hK' : (K : ℤ) = 8 * (bigM n : ℤ) := by rw [hK]; push_cast; ring
    have hS' : ((3 + 29 * n + 8 * K : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hS
    push_cast at hS'
    have hM1 : (1 : ℤ) ≤ (bigM n : ℤ) := by exact_mod_cast bigM_pos n
    refine ⟨?_, ?_, ?_⟩
    · simp [h0, h5, abs_le]; constructorm* _ ∧ _ <;> nlinarith [Nat.zero_le n]
    · simp [h0, h5]; exact_mod_cast hge
    · have hWS : (0:ℤ) ≤ lim.space := by positivity
      refine setVB ((4 * bigM n : ℕ) : ℤ) (by simp [hM5]) (by simp [hM5, abs_le]; omega) (by simp <;> omega) ?_
      refine setVB (cb n K 0 : ℤ) (by simp [State.setv, h0, cb]) (by simp [State.setv, h0, abs_le]; omega) (by simp <;> omega) ?_
      refine setVB (cb n K 1 : ℤ) (by simp [State.setv, h1, cb] <;> ring_nf) (by simp [State.setv, h1, abs_le, cb]; omega) (by simp <;> omega) ?_
      refine setVB (cb n K 2 : ℤ) (by simp [State.setv, h1, cb] <;> ring_nf) (by simp [State.setv, h1, abs_le, cb]; omega) (by simp <;> omega) ?_
      refine setVL (cb n K 3 : ℤ) (by simp [State.setv, h1, cb] <;> ring_nf) (by simp [State.setv, h1, abs_le, cb]; omega) (by simp <;> omega) ?_
      refine ⟨?_, by simp [State.setv, h2]⟩
      simp [CBase, State.setv, Function.update_apply, h0, h1, hM5]

structure CF (lim : Limits) (n K : ℕ) : Prop where
  hK : K = 8 * bigM n
  hS : 3 + 29 * n + 8 * K ≤ lim.space
  hW : 4 * (lim.space : ℤ) + 1 ≤ lim.word

abbrev WC (n K : ℕ) : List (ℕ × ℕ) := [(cb n K 0, 4 * K)]

theorem cP2_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (σ : State) (hB : CBase n K σ)
    (hFr : Frame mem σ.mem (WC n K)) :
    Ends lim P d cP2 σ (52 * bigM n + 6)
      (fun σ' => CBase n K σ' ∧ Frame mem σ'.mem (WC n K) ∧
        ∀ C, 4 * bigM n ≤ C → C < K → σ'.mem (cb n K 1 + C) = 1) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hM1 := bigM_pos n
  unfold cP2
  refine Ends.forL' (4 * bigM n) K 5 (fun j σ => CBase n K σ ∧ σ.loc 6 = j ∧
      Frame mem σ.mem (WC n K) ∧ ∀ C, 4 * bigM n ≤ C → C < j → σ.mem (cb n K 1 + C) = 1)
    trivial (by simp [hB.2.2.2.1]) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · refine ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, fun C h1 h2 => by omega⟩
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.2.1]⟩
  · rintro j σ' hj1 hj2 ⟨hB', h6, hFr', hC⟩
    obtain ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ := hB'
    refine storeNL (cb n K 1 + j) 1 (by simp [h9, h6]) (by simp) (by simp [h9, h6, abs_le, cb]; omega)
      (by simp <;> omega) (by simp only [cb]; omega) (by simp) ?_
    refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv], ?_, ?_⟩
    · exact (CBase.setm ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ _ _).setv 6 _ (by decide)
    · exact frame_upd _ _ _ _ _ _ hFr' (by simp only [cb]; omega) (by simp only [cb]; omega)
    · intro C hC1 hC2
      show Function.update σ'.mem _ _ _ = _
      rw [Function.update_apply]
      split_ifs with h
      · rfl
      · exact hC C hC1 (by omega)
  · rintro σ' ⟨hB', -, hFr', hC⟩; exact ⟨hB', hFr', hC⟩

theorem cB3_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (j : ℕ) (σ : State)
    (hj1 : 1 ≤ j) (hj2 : j < 4 * bigM n) (hB : CBase n K σ) (h6 : σ.loc 6 = j)
    (hFr : Frame mem σ.mem (WC n K))
    (hC : ∀ C, 4 * bigM n - j < C → C < K → σ.mem (cb n K 1 + C) = cellLen n C) :
    Ends lim P d cB3 σ 20 (fun σ' => σ'.loc 6 = j ∧ (CBase n K σ' ∧ σ'.loc 6 = j ∧
      Frame mem σ'.mem (WC n K) ∧
      ∀ C, 4 * bigM n - (j + 1) < C → C < K → σ'.mem (cb n K 1 + C) = cellLen n C)) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ := hB
  set C := 4 * bigM n - j with hCdef
  have hC1 : 1 ≤ C := by omega
  have hC4 : C < 4 * bigM n := by omega
  have hval : σ.mem (cb n K 1 + 2 * C) = cellLen n (2 * C) := hC _ (by omega) (by omega)
  have hlen := cellLen_le n (2 * C) (by omega) (by omega)
  have hlenC := cellLen_two_mul n C hC1 hC4
  unfold cB3
  refine setVB (C : ℤ) (by simp [h12, h6, hCdef]; omega) (by simp [h12, h6, abs_le]; omega)
    (by simp) ?_
  refine setVB ((2 * C : ℕ) : ℤ) (by simp [State.setv]; ring) (by simp [State.setv, abs_le]; omega)
    (by simp) ?_
  refine loadB (cb n K 1 + 2 * C) (by simp [State.setv, h9]) (by simp [State.setv, h9, abs_le, cb]; omega)
    (by simp only [cb]; omega) (by simp) ?_
  simp only [State.setv_mem, hval]
  refine storeNL (cb n K 1 + C) (2 * (cellLen n (2 * C) : ℤ)) (by simp [State.setv, h9])
    (by simp [State.setv]) (by simp [State.setv, h9, abs_le, cb]; omega)
    (by simp [State.setv, abs_le]; omega) (by simp only [cb]; omega) (by simp) ?_
  refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv, State.setm, h6], ?_, ?_⟩
  · exact (((((CBase.setv ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ 7 _ (by decide)).setv 13 _
      (by decide)).setv 14 _ (by decide))).setm _ _)
  · exact frame_upd _ _ _ _ _ _ hFr (by simp only [cb]; omega) (by simp only [cb]; omega)
  · intro C' hC'1 hC'2
    show Function.update σ.mem _ _ _ = _
    rw [Function.update_apply]
    split_ifs with h
    · have : C' = C := by omega
      subst this; rw [hlenC]; push_cast; ring
    · exact hC C' (by omega) hC'2

theorem cP3_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (σ : State) (hB : CBase n K σ)
    (hFr : Frame mem σ.mem (WC n K))
    (hL : ∀ C, 4 * bigM n ≤ C → C < K → σ.mem (cb n K 1 + C) = 1) :
    Ends lim P d cP3 σ (112 * bigM n + 6)
      (fun σ' => CBase n K σ' ∧ Frame mem σ'.mem (WC n K) ∧
        ∀ C, 1 ≤ C → C < K → σ'.mem (cb n K 1 + C) = cellLen n C) := by
  have hF' := hF
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hM1 := bigM_pos n
  unfold cP3
  refine Ends.forL' 1 (4 * bigM n) 20 (fun j σ => CBase n K σ ∧ σ.loc 6 = j ∧
      Frame mem σ.mem (WC n K) ∧
      ∀ C, 4 * bigM n - j < C → C < K → σ.mem (cb n K 1 + C) = cellLen n C)
    (by simp <;> omega) (by simp) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · refine ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, fun C h1 h2 => ?_⟩
    rw [State.setv_mem, hL C (by omega) h2, cellLen_leaf n C (by omega) (by omega)]; rfl
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.2.2.2.1]⟩
  · rintro j σ' hj1 hj2 ⟨hB', h6, hFr', hC⟩
    exact Ends.mono (cB3_spec n K mem hF' j σ' hj1 hj2 hB' h6 hFr' hC) le_rfl
      (fun σ'' ⟨h6', hB'', _, hFr'', hC''⟩ => ⟨h6', hB''.setv 6 _ (by decide), by simp [State.setv],
        hFr'', hC''⟩)
  · rintro σ' ⟨hB', -, hFr', hC⟩
    exact ⟨hB', hFr', fun C h1 h2 => hC C (by omega) h2⟩

def TopOK (n K : ℕ) (m : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ C, 1 ≤ C → C < 2 * j → m (cb n K 0 + C) = cellLo n C ∧ m (cb n K 2 + C) = (cellDepth C : ℤ) ∧
    m (cb n K 3 + C) = ((C / 2 : ℕ) : ℤ)

theorem cP4_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (σ : State) (hB : CBase n K σ)
    (hFr : Frame mem σ.mem (WC n K))
    (hL : ∀ C, 1 ≤ C → C < K → σ.mem (cb n K 1 + C) = cellLen n C) :
    Ends lim P d cP4 σ 19
      (fun σ' => CBase n K σ' ∧ Frame mem σ'.mem (WC n K) ∧
        (∀ C, 1 ≤ C → C < K → σ'.mem (cb n K 1 + C) = cellLen n C) ∧ TopOK n K σ'.mem 1) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hM1 := bigM_pos n
  obtain ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ := hB
  have hMz : ((bigM n : ℕ) : ℤ) ≤ lim.space := by
    have : bigM n ≤ lim.space := by omega
    exact_mod_cast this
  unfold cP4
  refine storeNB (cb n K 0 + 1) (-2 * (bigM n : ℤ)) (by simp [h8]) (by simp [h5])
    (by simp [h8, abs_le, cb]; omega) (by simp [h5, abs_le]; omega) (by simp only [cb]; omega) (by simp) ?_
  refine storeNB (cb n K 2 + 1) 0 (by simp [State.setm, h10]) (by simp)
    (by simp [State.setm, h10, abs_le, cb]; omega) (by simp <;> omega) (by simp only [cb]; omega) (by simp) ?_
  refine storeNL (cb n K 3 + 1) 0 (by simp [State.setm, h11]) (by simp)
    (by simp [State.setm, h11, abs_le, cb]; omega) (by simp <;> omega) (by simp only [cb]; omega) (by simp) ?_
  refine ⟨⟨h0, h1, h5, h12, h8, h9, h10, h11⟩, ?_, ?_, ?_⟩
  · simp only [State.setm_mem]
    refine frame_upd _ _ _ _ _ _ ?_ (by simp only [cb]; omega) (by simp only [cb]; omega)
    refine frame_upd _ _ _ _ _ _ ?_ (by simp only [cb]; omega) (by simp only [cb]; omega)
    refine frame_upd _ _ _ _ _ _ hFr (by simp only [cb]; omega) (by simp only [cb]; omega)
  · intro C hC1 hC2
    simp only [State.setm_mem]
    rw [Function.update_apply, if_neg (by simp only [cb]; omega), Function.update_apply,
      if_neg (by simp only [cb]; omega), Function.update_apply, if_neg (by simp only [cb]; omega)]
    exact hL C hC1 hC2
  · intro C hC1 hC2
    obtain rfl : C = 1 := by omega
    simp only [State.setm_mem]
    refine ⟨?_, ?_, ?_⟩
    · rw [Function.update_apply, if_neg (by simp only [cb]; omega), Function.update_apply,
        if_neg (by simp only [cb]; omega), Function.update_apply, if_pos rfl, cellLo_one]
    · rw [Function.update_apply, if_neg (by simp only [cb]; omega), Function.update_apply,
        if_pos rfl]; simp [cellDepth]
    · rw [Function.update_apply, if_pos rfl]; simp

def I5 (n K : ℕ) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  CBase n K σ ∧ σ.loc 6 = j ∧ Frame mem σ.mem (WC n K) ∧
    (∀ C, 1 ≤ C → C < K → σ.mem (cb n K 1 + C) = cellLen n C) ∧ TopOK n K σ.mem j

theorem cB5_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (j : ℕ) (σ : State)
    (hj1 : 1 ≤ j) (hj2 : j < 4 * bigM n) (hI : I5 n K mem j σ) :
    Ends lim P d cB5 σ 61 (fun σ' => σ'.loc 6 = j ∧ I5 n K mem (j + 1) (σ'.setv 6 (j + 1))) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨hB, h6, hFr, hL, hT⟩ := hI
  obtain ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ := hB
  have hc1 : cb n K 1 = cb n K 0 + K := by simp only [cb]; ring
  have hc2 : cb n K 2 = cb n K 0 + 2 * K := by simp only [cb]; ring
  have hc3 : cb n K 3 = cb n K 0 + 3 * K := by simp only [cb]; ring
  have hcS : cb n K 0 + 4 * K ≤ lim.space := by simp only [cb]; omega
  have hcS' : ((cb n K 0 + 4 * K : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hcS
  push_cast at hcS'
  have hlo : σ.mem (cb n K 0 + j) = cellLo n j := (hT j hj1 (by omega)).1
  have hdp : σ.mem (cb n K 2 + j) = (cellDepth j : ℤ) := (hT j hj1 (by omega)).2.1
  have hln : σ.mem (cb n K 1 + 2 * j) = cellLen n (2 * j) := hL (2 * j) (by omega) (by omega)
  obtain ⟨hb1, hb2⟩ := cellLo_bounds n j hj1 (by omega)
  have hlj : cellLen n j = 2 * cellLen n (2 * j) := cellLen_two_mul n j hj1 hj2
  have hlj' : (cellLen n j : ℤ) = 2 * (cellLen n (2 * j) : ℤ) := by exact_mod_cast hlj
  have hdj := cellDepth_le n j hj1 (by omega)
  have hMz : ((bigM n : ℕ) : ℤ) * 8 = K := by rw [hK]; push_cast; ring
  unfold cB5
  refine setVB ((2 * j : ℕ) : ℤ) (by simp [h6] <;> ring) (by simp [h6, abs_le]; omega) (by simp) ?_
  refine loadB (cb n K 0 + j) (by simp [State.setv, h8, h6]) (by simp [State.setv, h8, h6, abs_le]; omega)
    (by omega) (by simp) ?_
  refine loadB (cb n K 2 + j) (by simp [State.setv, h10, h6])
    (by simp [State.setv, h10, h6, abs_le]; omega) (by omega) (by simp) ?_
  refine loadB (cb n K 1 + 2 * j) (by simp [State.setv, h9])
    (by simp [State.setv, h9, abs_le]; omega) (by omega) (by simp) ?_
  simp only [State.setv_mem, hlo, hdp, hln]
  refine setVB ((cb n K 0 + 2 * j : ℕ) : ℤ) (by simp [State.setv, h8]) (by simp [State.setv, h8, abs_le]; omega)
    (by simp) ?_
  refine storeNB (cb n K 0 + 2 * j) (cellLo n j) (by simp [State.setv]) (by simp [State.setv])
    (by simp) (by simp) (by omega) (by simp) ?_
  refine storeNB (cb n K 0 + 2 * j + 1) (cellLo n j + cellLen n (2 * j))
    (by simp [State.setv, State.setm]) (by simp [State.setv, State.setm])
    (by simp [State.setv, State.setm, abs_le]; omega) (by simp [State.setv, State.setm, abs_le]; omega)
    (by omega) (by simp) ?_
  refine setVB ((cb n K 2 + 2 * j : ℕ) : ℤ) (by simp [State.setv, State.setm, h10])
    (by simp [State.setv, State.setm, h10, abs_le]; omega) (by simp) ?_
  refine storeNB (cb n K 2 + 2 * j) ((cellDepth j : ℤ) + 1) (by simp [State.setv, State.setm])
    (by simp [State.setv, State.setm]) (by simp) (by simp [State.setv, State.setm, abs_le]; omega)
    (by omega) (by simp) ?_
  refine storeNB (cb n K 2 + 2 * j + 1) ((cellDepth j : ℤ) + 1) (by simp [State.setv, State.setm])
    (by simp [State.setv, State.setm]) (by simp [State.setv, State.setm, abs_le]; omega)
    (by simp [State.setv, State.setm, abs_le]; omega) (by omega) (by simp) ?_
  refine setVB ((cb n K 3 + 2 * j : ℕ) : ℤ) (by simp [State.setv, State.setm, h11])
    (by simp [State.setv, State.setm, h11, abs_le]; omega) (by simp) ?_
  refine storeNB (cb n K 3 + 2 * j) (j : ℤ) (by simp [State.setv, State.setm])
    (by simp [State.setv, State.setm, h6]) (by simp) (by simp) (by omega) (by simp) ?_
  refine storeNL (cb n K 3 + 2 * j + 1) (j : ℤ) (by simp [State.setv, State.setm])
    (by simp [State.setv, State.setm, h6]) (by simp [State.setv, State.setm, abs_le]; omega) (by simp)
    (by omega) (by simp) ?_
  refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv], ?_, ?_, ?_⟩
  · refine CBase.setv ?_ 6 _ (by decide)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.setv, State.setm, h0, h1, h5, h12, h8, h9, h10, h11]
  · simp only [State.setm_mem, State.setv_mem]
    refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
    refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
    refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
    refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
    refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
    refine frame_upd _ _ _ _ _ _ hFr (by omega) (by omega)
  · intro C hC1 hC2
    simp (disch := omega) only [State.setm_mem, State.setv_mem, upd_ne]
    exact hL C hC1 hC2
  · intro C hC1 hC2
    simp (disch := omega) only [State.setm_mem, State.setv_mem, upd_ne, upd_eq]
    rcases lt_or_ge C (2 * j) with hC | hC
    · simp (disch := omega) only [upd_ne]
      exact hT C hC1 hC
    · rcases (show C = 2 * j ∨ C = 2 * j + 1 by omega) with rfl | rfl
      · simp (disch := omega) only [upd_ne, upd_eq]
        refine ⟨(cellLo_two_mul n j hj1 hj2).symm, ?_, ?_⟩
        · rw [cellDepth_two_mul j hj1]; push_cast; ring
        · congr 1; omega
      · simp (disch := omega) only [upd_ne, upd_eq]
        refine ⟨?_, ?_, ?_⟩
        · rw [cellLo_two_mul_add_one n j hj1 hj2]
        · rw [cellDepth_two_mul_add_one j hj1]; push_cast; ring
        · congr 1; omega

theorem cP5_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (σ : State) (hB : CBase n K σ)
    (hFr : Frame mem σ.mem (WC n K))
    (hL : ∀ C, 1 ≤ C → C < K → σ.mem (cb n K 1 + C) = cellLen n C) (hT : TopOK n K σ.mem 1) :
    Ends lim P d cP5 σ (276 * bigM n + 6)
      (fun σ' => Frame mem σ'.mem (WC n K) ∧
        (∀ C, 1 ≤ C → C < K → σ'.mem (cb n K 1 + C) = cellLen n C) ∧
        TopOK n K σ'.mem (4 * bigM n)) := by
  have hF' := hF
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hM1 := bigM_pos n
  unfold cP5
  refine Ends.forL' 1 (4 * bigM n) 61 (I5 n K mem)
    (by simp <;> omega) (by simp) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · exact ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, hL, hT⟩
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.2.2.2.1]⟩
  · rintro j σ' hj1 hj2 hI
    exact cB5_spec n K mem hF' j σ' hj1 hj2 hI
  · rintro σ' ⟨-, -, hFr', hL', hT'⟩
    exact ⟨hFr', hL', hT'⟩

end CellsProof

theorem specCells (P : Program) (hP : P[iCells]? = some bodyCells) : SpecCells P := by
  refine ⟨bodyCells, hP, ?_⟩
  intro lim d n K b p q mem hOk
  have hK := hOk.hK
  have hS : 3 + 29 * n + 8 * K ≤ lim.space := by
    have := hOk.hspace; simp only [tbl0, upB] at this; omega
  have hW : 4 * (lim.space : ℤ) + 1 ≤ lim.word := by
    have := hOk.hword; push_cast at this
    have : (0 : ℤ) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by positivity
    have : (1 : ℤ) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by
      have h2 : (1 : ℤ) ≤ ((n : ℤ) + q + 2) ^ 4 := one_le_pow₀ (by omega)
      nlinarith
    linarith
  have hF : CF lim n K := ⟨hK, hS, hW⟩
  have hMle := bigM_le n
  have hTT : 12 * n + 52 + (52 * bigM n + 6) + (112 * bigM n + 6) + 19 + (276 * bigM n + 6) ≤
      1000 * (n + 1) ^ 2 := by nlinarith
  unfold bodyCells
  refine Ends.seqB (T₁ := 12 * n + 52) (by omega) (Ends.mono (cP1_spec n K b p q mem hK hS hW) le_rfl
    (fun σ ⟨hB, hm⟩ => ?_))
  refine Ends.seqB (T₁ := 52 * bigM n + 6) (by omega) (Ends.mono
    (cP2_spec n K mem hF σ hB (by rw [hm]; exact frame_refl _ _)) le_rfl (fun σ ⟨hB, hFr, hL⟩ => ?_))
  refine Ends.seqB (T₁ := 112 * bigM n + 6) (by omega) (Ends.mono
    (cP3_spec n K mem hF σ hB hFr hL) le_rfl (fun σ ⟨hB, hFr, hL⟩ => ?_))
  refine Ends.seqB (T₁ := 19) (by omega) (Ends.mono
    (cP4_spec n K mem hF σ hB hFr hL) le_rfl (fun σ ⟨hB, hFr, hL, hT⟩ => ?_))
  refine Ends.mono (cP5_spec n K mem hF σ hB hFr hL hT) (by omega) ?_
  rintro σ ⟨hFr, hL, hT⟩
  refine ⟨fun C h1 h2 => (hT C h1 (by omega)).1, hL, fun C h1 h2 => (hT C h1 (by omega)).2.1,
    fun C h1 h2 => (hT C h1 (by omega)).2.2, hFr⟩

section WProof

variable {lim : Limits} {P : Program} {d : ℕ}

theorem holds_load_eq (σ : State) (a e : Expr) (N : ℕ) (hN : a.val σ = N) :
    (Cond.eq (M a) e).Holds σ ↔ σ.mem N = e.val σ := by
  show σ.mem (a.val σ).toNat = e.val σ ↔ _
  rw [hN, Int.toNat_natCast]

theorem safe_load (σ : State) (a : Expr) (N : ℕ) (hN : a.val σ = N) (ha : a.Safe lim σ)
    (hNs : N < lim.space) : (M a).Safe lim σ :=
  ⟨ha, by rw [hN]; exact ⟨by omega, by exact_mod_cast hNs⟩⟩

theorem bit_eq_zero (p : Prop) : bit p = 0 ↔ ¬ p := by
  unfold bit; split_ifs with h <;> simp [h]

def wP0 : Stmt :=
  .set 13 (v 11 +' v 1) ;; .set 14 (v 13 +' v 1) ;; .set 15 (k 3 +' k 10 *' v 0) ;;
  .set 16 (k 3 +' k 13 *' v 0)

def wP1 : Stmt := forL 6 (k 0) (v 1) (.store (v 13 +' v 6) (k 0))

def wB2 : Stmt :=
  .ite (M (v 15 +' v 6) =' k 0)
    (.set 7 (M (v 16 +' v 6)) ;; .set 7 (v 13 +' v 7) ;; .set 17 (M (v 7)) ;;
      .store (v 7) (v 17 +' k 1))
    .skip

def wP2 : Stmt := forL 6 (k 0) (v 0) wB2

def wP3 : Stmt := forL 6 (v 12) (v 1) (.set 17 (M (v 13 +' v 6)) ;; .store (v 14 +' v 6) (v 17))

def wB4 : Stmt :=
  .set 7 (v 12 -' v 6) ;; .set 20 (v 7 +' v 7) ;; .set 17 (M (v 13 +' v 7)) ;;
  .set 18 (M (v 14 +' v 20)) ;; .set 19 (M (v 14 +' v 20 +' k 1)) ;;
  .store (v 14 +' v 7) (v 17 +' v 18 +' v 19)

def wP4 : Stmt := forL 6 (k 1) (v 12) wB4

def bodyW : Stmt := cP1 ;; wP0 ;; wP1 ;; wP2 ;; wP3 ;; wP4

def WBase (n K : ℕ) (σ : State) : Prop :=
  CBase n K σ ∧ σ.loc 13 = (cb n K 4 : ℤ) ∧ σ.loc 14 = (cb n K 5 : ℤ) ∧
    σ.loc 15 = (vb n 8 : ℤ) ∧ σ.loc 16 = (vb n 11 : ℤ)

theorem WBase.setv {n K : ℕ} {σ : State} (h : WBase n K σ) (x : ℕ) (a : ℤ)
    (hx : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 5 ∧ x ≠ 12 ∧ x ≠ 8 ∧ x ≠ 9 ∧ x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 13 ∧ x ≠ 14 ∧
      x ≠ 15 ∧ x ≠ 16) :
    WBase n K (σ.setv x a) := by
  obtain ⟨hB, h13, h14, h15, h16⟩ := h
  obtain ⟨x0, x1, x5, x12, x8, x9, x10, x11, x13, x14, x15, x16⟩ := hx
  refine ⟨hB.setv x a ⟨x0, x1, x5, x12, x8, x9, x10, x11⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp [State.setv, Function.update_apply, Ne.symm x13, Ne.symm x14, Ne.symm x15, Ne.symm x16,
      h13, h14, h15, h16]

theorem WBase.setm {n K : ℕ} {σ : State} (h : WBase n K σ) (a : ℕ) (e : ℤ) :
    WBase n K (σ.setm a e) := h

abbrev WW (n K : ℕ) : List (ℕ × ℕ) := [(cb n K 4, 2 * K)]

theorem wP0_spec (n K : ℕ) (hF : CF lim n K) (σ : State) (hB : CBase n K σ) :
    Ends lim P d wP0 σ 20 (fun σ' => WBase n K σ' ∧ σ'.mem = σ.mem) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨h0, h1, h5, h12, h8, h9, h10, h11⟩ := hB
  unfold wP0
  refine setVB (cb n K 4 : ℤ) (by simp [h11, h1, cb]; ring) (by simp [h11, h1, abs_le, cb]; omega)
    (by simp) ?_
  refine setVB (cb n K 5 : ℤ) (by simp [State.setv, h1, cb]; ring)
    (by simp [State.setv, h1, abs_le, cb]; omega) (by simp) ?_
  refine setVB (vb n 8 : ℤ) (by simp [State.setv, h0, vb]; ring)
    (by simp [State.setv, h0, abs_le]; omega) (by simp) ?_
  refine setVL (vb n 11 : ℤ) (by simp [State.setv, h0, vb]; ring)
    (by simp [State.setv, h0, abs_le]; omega) (by simp) ?_
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, by simp [State.setv]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.setv, h0, h1, h5, h12, h8, h9, h10, h11]
  all_goals simp [State.setv]

end WProof

theorem frame_lt {mem m : ℕ → ℤ} {lo len : ℕ} (hF : Frame mem m [(lo, len)]) (a : ℕ) (h : a < lo) :
    m a = mem a := hF a (by simp; omega)

section WProof2

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wP1_spec (n K : ℕ) (mem : ℕ → ℤ) (hF : CF lim n K) (σ : State) (hB : WBase n K σ)
    (hFr : Frame mem σ.mem (WW n K)) :
    Ends lim P d wP1 σ (13 * K + 6)
      (fun σ' => WBase n K σ' ∧ Frame mem σ'.mem (WW n K) ∧
        ∀ C, C < K → σ'.mem (cb n K 4 + C) = 0) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  unfold wP1
  refine Ends.forL' 0 K 5 (fun j σ => WBase n K σ ∧ σ.loc 6 = j ∧
      Frame mem σ.mem (WW n K) ∧ ∀ C, C < j → σ.mem (cb n K 4 + C) = 0)
    (by simp <;> omega) (by simp) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · exact ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, fun C h => by omega⟩
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.1.2.1]⟩
  · rintro j σ' - hj2 ⟨hB', h6, hFr', hC⟩
    have h13 := hB'.2.1
    refine storeNL (cb n K 4 + j) 0 (by simp [h13, h6]) (by simp)
      (by simp [h13, h6, abs_le, cb]; omega) (by simp <;> omega) (by simp only [cb]; omega)
      (by simp) ?_
    refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv], ?_, ?_⟩
    · exact (hB'.setm _ _).setv 6 _ (by decide)
    · exact frame_upd _ _ _ _ _ _ hFr' le_self_add (by omega)
    · intro C hC2
      show Function.update σ'.mem _ _ _ = _
      rw [Function.update_apply]
      split_ifs with h
      · rfl
      · exact hC C (by omega)
  · rintro σ' ⟨hB', -, hFr', hC⟩; exact ⟨hB', hFr', hC⟩

abbrev anc_at {n : ℕ} (S : Setup n) (C : ℕ) (v : Fin n) : Prop := ¬ Rejected S v ∧ anchor S v = C

theorem wB2_spec (n K : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : CF lim n K) (hθ : S.θ < 2 * bigM n)
    (hRej : ArrF mem (vb n 8) (fun v => bit (Rejected S v)))
    (hAnc : ArrF mem (vb n 11) (fun v => if Rejected S v then 0 else (anchor S v : ℤ)))
    (j : ℕ) (σ : State) (hj : j < n) (hB : WBase n K σ) (h6 : σ.loc 6 = j)
    (hFr : Frame mem σ.mem (WW n K))
    (hC : ∀ C, C < K → σ.mem (cb n K 4 + C) = cnt (anc_at S C) j) :
    Ends lim P d wB2 σ 24 (fun σ' => σ'.loc 6 = j ∧ (WBase n K σ' ∧ σ'.loc 6 = j ∧
      Frame mem σ'.mem (WW n K) ∧
      ∀ C, C < K → σ'.mem (cb n K 4 + C) = cnt (anc_at S C) (j + 1))) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨⟨h0, h1, h5, h12, h8, h9, h10, h11⟩, h13, h14, h15, h16⟩ := hB
  have hcS : cb n K 0 + 8 * K ≤ lim.space := by simp only [cb]; omega
  have hvb : ∀ i, i < 27 → vb n i + n ≤ cb n K 0 := by intro i hi; simp only [vb, cb]; nlinarith
  have hv8 := hvb 8 (by norm_num)
  have hv11 := hvb 11 (by norm_num)
  have hr : σ.mem (vb n 8 + j) = bit (Rejected S ⟨j, hj⟩) := by
    rw [frame_lt hFr _ (by have := hvb 8 (by norm_num); simp only [cb] at this ⊢; omega)]
    exact hRej ⟨j, hj⟩
  have ha : σ.mem (vb n 11 + j) =
      if Rejected S ⟨j, hj⟩ then 0 else (anchor S ⟨j, hj⟩ : ℤ) := by
    rw [frame_lt hFr _ (by have := hvb 11 (by norm_num); simp only [cb] at this ⊢; omega)]
    exact hAnc ⟨j, hj⟩
  obtain ⟨hA1, hA2⟩ := anchor_valid S ⟨j, hj⟩ hθ
  have hc4 : cb n K 4 = cb n K 0 + 4 * K := by simp only [cb]; ring
  have hcl : ∀ C, cnt (anc_at S C) j ≤ n := fun C => cnt_le _ _
  unfold wB2
  have hN15 : (v 15 +' v 6).val σ = ((vb n 8 + j : ℕ) : ℤ) := by simp [h15, h6]
  refine Ends.iteL ⟨safe_load σ _ _ hN15 (by simp [h15, h6, abs_le]; omega) (by omega), by simp <;> omega⟩
    (by simp) ?_ ?_
  · intro hc
    rw [holds_load_eq σ _ _ _ hN15, hr] at hc
    have hnr : ¬ Rejected S ⟨j, hj⟩ := (bit_eq_zero _).1 (by simpa using hc)
    rw [if_neg hnr] at ha
    refine loadB (vb n 11 + j) (by simp [h16, h6]) (by simp [h16, h6, abs_le]; omega) (by omega)
      (by simp) ?_
    rw [ha]
    refine setVB ((cb n K 4 + anchor S ⟨j, hj⟩ : ℕ) : ℤ) (by simp [State.setv, h13])
      (by simp [State.setv, h13, abs_le]; omega) (by simp) ?_
    refine loadB (cb n K 4 + anchor S ⟨j, hj⟩) (by simp [State.setv]) (by simp) (by omega)
      (by simp) ?_
    simp only [State.setv_mem]
    rw [hC _ (by omega)]
    refine storeNL (cb n K 4 + anchor S ⟨j, hj⟩) ((cnt (anc_at S (anchor S ⟨j, hj⟩)) j : ℤ) + 1)
      (by simp [State.setv]) (by simp [State.setv]) (by simp) (by simp [State.setv, abs_le]; have := hcl (anchor S ⟨j, hj⟩); omega)
      (by omega) (by simp) ?_
    refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv, State.setm, h6], ?_, ?_⟩
    · exact ((((WBase.setv ⟨⟨h0, h1, h5, h12, h8, h9, h10, h11⟩, h13, h14, h15, h16⟩ 7 _
        (by decide)).setv 7 _ (by decide)).setv 17 _ (by decide)).setm _ _)
    · exact frame_upd _ _ _ _ _ _ hFr (by omega) (by omega)
    · intro C hC2
      show Function.update σ.mem _ _ _ = _
      rw [cnt_succ _ _ hj]
      by_cases hCa : C = anchor S ⟨j, hj⟩
      · subst hCa
        rw [upd_eq _ _ _ _ rfl, if_pos ⟨hnr, rfl⟩]; push_cast; ring
      · rw [upd_ne _ _ _ _ (by omega), if_neg (fun h => hCa h.2.symm), hC C hC2]; simp
  · intro hc
    rw [holds_load_eq σ _ _ _ hN15, hr] at hc
    have hrj : Rejected S ⟨j, hj⟩ := by
      by_contra h; exact hc (by simp [bit, h])
    refine Ends.skip' ⟨h6, ?_, h6, hFr, ?_⟩
    · exact ⟨⟨h0, h1, h5, h12, h8, h9, h10, h11⟩, h13, h14, h15, h16⟩
    · intro C hC2
      rw [cnt_succ _ _ hj, if_neg (fun h => h.1 hrj), hC C hC2]; simp

theorem wP2_spec (n K : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : CF lim n K) (hθ : S.θ < 2 * bigM n)
    (hRej : ArrF mem (vb n 8) (fun v => bit (Rejected S v)))
    (hAnc : ArrF mem (vb n 11) (fun v => if Rejected S v then 0 else (anchor S v : ℤ)))
    (σ : State) (hB : WBase n K σ) (hFr : Frame mem σ.mem (WW n K))
    (h0 : ∀ C, C < K → σ.mem (cb n K 4 + C) = 0) :
    Ends lim P d wP2 σ (32 * n + 6)
      (fun σ' => WBase n K σ' ∧ Frame mem σ'.mem (WW n K) ∧
        ∀ C, C < K → σ'.mem (cb n K 4 + C) = cntA S C) := by
  have hF' := hF
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  unfold wP2
  refine Ends.forL' 0 n 24 (fun j σ => WBase n K σ ∧ σ.loc 6 = j ∧
      Frame mem σ.mem (WW n K) ∧ ∀ C, C < K → σ.mem (cb n K 4 + C) = cnt (anc_at S C) j)
    (by simp <;> omega) (by simp) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · refine ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, fun C h => ?_⟩
    rw [State.setv_mem, h0 C h, cnt_zero]; rfl
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.1.1]⟩
  · rintro j σ' - hj2 ⟨hB', h6, hFr', hC⟩
    exact Ends.mono (wB2_spec n K S mem hF' hθ hRej hAnc j σ' hj2 hB' h6 hFr' hC) le_rfl
      (fun σ'' ⟨h6', hB'', _, hFr'', hC''⟩ => ⟨h6', hB''.setv 6 _ (by decide),
        by simp [State.setv], hFr'', hC''⟩)
  · rintro σ' ⟨hB', -, hFr', hC⟩
    refine ⟨hB', hFr', fun C h => ?_⟩
    rw [hC C h, cnt_full]; unfold cntA; congr 2; ext v; simp

theorem wP3_spec (n K : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : CF lim n K) (hθ : S.θ < 2 * bigM n)
    (σ : State) (hB : WBase n K σ) (hFr : Frame mem σ.mem (WW n K))
    (hA : ∀ C, C < K → σ.mem (cb n K 4 + C) = cntA S C) :
    Ends lim P d wP3 σ (72 * bigM n + 6)
      (fun σ' => WBase n K σ' ∧ Frame mem σ'.mem (WW n K) ∧
        (∀ C, C < K → σ'.mem (cb n K 4 + C) = cntA S C) ∧
        ∀ C, 4 * bigM n ≤ C → C < K → σ'.mem (cb n K 5 + C) = W S C) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hcS : cb n K 0 + 8 * K ≤ lim.space := by simp only [cb]; omega
  have hc4 : cb n K 4 = cb n K 0 + 4 * K := by simp only [cb]; ring
  have hc5 : cb n K 5 = cb n K 0 + 5 * K := by simp only [cb]; ring
  unfold wP3
  refine Ends.forL' (4 * bigM n) K 10 (fun j σ => WBase n K σ ∧ σ.loc 6 = j ∧
      Frame mem σ.mem (WW n K) ∧ (∀ C, C < K → σ.mem (cb n K 4 + C) = cntA S C) ∧
      ∀ C, 4 * bigM n ≤ C → C < j → σ.mem (cb n K 5 + C) = W S C)
    trivial (by simp [hB.1.2.2.2.1]) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · exact ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, hA, fun C h1 h2 => by omega⟩
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.1.2.1]⟩
  · rintro j σ' hj1 hj2 ⟨hB', h6, hFr', hA', hC⟩
    have h13 := hB'.2.1
    have h14 := hB'.2.2.1
    have hcl := cntA_le S j
    refine loadB (cb n K 4 + j) (by simp [h13, h6]) (by simp [h13, h6, abs_le]; omega) (by omega)
      (by simp) ?_
    rw [hA' j hj2]
    refine storeNL (cb n K 5 + j) (cntA S j : ℤ) (by simp [State.setv, h14, h6])
      (by simp [State.setv]) (by simp [State.setv, h14, h6, abs_le]; omega) (by simp)
      (by omega) (by simp) ?_
    refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv], ?_, ?_, ?_⟩
    · exact ((hB'.setv 17 _ (by decide)).setm _ _).setv 6 _ (by decide)
    · exact frame_upd _ _ _ _ _ _ hFr' (by omega) (by omega)
    · intro C hC2
      show Function.update σ'.mem _ _ _ = _
      rw [upd_ne _ _ _ _ (by omega)]; exact hA' C hC2
    · intro C hC1 hC2
      show Function.update σ'.mem _ _ _ = _
      rw [Function.update_apply]
      split_ifs with h
      · have : C = j := by omega
        subst this; rw [W_leaf S hθ C hC1]
      · exact hC C hC1 (by omega)
  · rintro σ' ⟨hB', -, hFr', hA', hC⟩; exact ⟨hB', hFr', hA', hC⟩

theorem wP4_spec (n K : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : CF lim n K)
    (σ : State) (hB : WBase n K σ) (hFr : Frame mem σ.mem (WW n K))
    (hA : ∀ C, C < K → σ.mem (cb n K 4 + C) = cntA S C)
    (hL : ∀ C, 4 * bigM n ≤ C → C < K → σ.mem (cb n K 5 + C) = W S C) :
    Ends lim P d wP4 σ (168 * bigM n + 6)
      (fun σ' => Frame mem σ'.mem (WW n K) ∧
        ∀ C, 1 ≤ C → C < K → σ'.mem (cb n K 5 + C) = W S C) := by
  obtain ⟨hK, hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hM1 := bigM_pos n
  have hcS : cb n K 0 + 8 * K ≤ lim.space := by simp only [cb]; omega
  have hc4 : cb n K 4 = cb n K 0 + 4 * K := by simp only [cb]; ring
  have hc5 : cb n K 5 = cb n K 0 + 5 * K := by simp only [cb]; ring
  unfold wP4
  refine Ends.forL' 1 (4 * bigM n) 34 (fun j σ => WBase n K σ ∧ σ.loc 6 = j ∧
      Frame mem σ.mem (WW n K) ∧ (∀ C, C < K → σ.mem (cb n K 4 + C) = cntA S C) ∧
      ∀ C, 4 * bigM n - j < C → C < K → σ.mem (cb n K 5 + C) = W S C)
    (by simp <;> omega) (by simp) (by omega) (by omega) ?_ ?_ ?_ (by simp [forOv]; omega) ?_
  · exact ⟨hB.setv 6 _ (by decide), by simp [State.setv], hFr, hA,
      fun C h1 h2 => hL C (by omega) h2⟩
  · rintro j σ' - - ⟨hB', h6, -, -⟩
    exact ⟨h6, trivial, by simp [hB'.1.2.2.2.1]⟩
  · rintro j σ' hj1 hj2 ⟨hB', h6, hFr', hA', hC⟩
    obtain ⟨⟨h0, h1, h5, h12, h8, h9, h10, h11⟩, h13, h14, h15, h16⟩ := hB'
    set C := 4 * bigM n - j with hCdef
    have hC1 : 1 ≤ C := by omega
    have hC4 : C < 4 * bigM n := by omega
    have e1 := hA' C (by omega)
    have e2 := hC (2 * C) (by omega) (by omega)
    have e3 : σ'.mem (cb n K 5 + 2 * C + 1) = W S (2 * C + 1) := hC (2 * C + 1) (by omega) (by omega)
    have b1 := cntA_le S C
    have b2 := W_le S (2 * C)
    have b3 := W_le S (2 * C + 1)
    unfold wB4
    refine setVB (C : ℤ) (by simp [h12, h6, hCdef]; omega) (by simp [h12, h6, abs_le]; omega)
      (by simp) ?_
    refine setVB ((2 * C : ℕ) : ℤ) (by simp [State.setv]; ring)
      (by simp [State.setv, abs_le]; omega) (by simp) ?_
    refine loadB (cb n K 4 + C) (by simp [State.setv, h13])
      (by simp [State.setv, h13, abs_le]; omega) (by omega) (by simp) ?_
    refine loadB (cb n K 5 + 2 * C) (by simp [State.setv, h14])
      (by simp [State.setv, h14, abs_le]; omega) (by omega) (by simp) ?_
    refine loadB (cb n K 5 + 2 * C + 1) (by simp [State.setv, h14])
      (by simp [State.setv, h14, abs_le]; omega) (by omega) (by simp) ?_
    simp only [State.setv_mem, e1, e2, e3]
    refine storeNL (cb n K 5 + C) ((cntA S C : ℤ) + W S (2 * C) + W S (2 * C + 1))
      (by simp [State.setv, h14]) (by simp [State.setv])
      (by simp [State.setv, h14, abs_le]; omega) (by simp [State.setv, abs_le]; omega)
      (by omega) (by simp) ?_
    refine ⟨by simp [State.setv, State.setm, h6], ?_, by simp [State.setv], ?_, ?_, ?_⟩
    · exact ((((((WBase.setv ⟨⟨h0, h1, h5, h12, h8, h9, h10, h11⟩, h13, h14, h15, h16⟩ 7 _
        (by decide)).setv 20 _ (by decide)).setv 17 _ (by decide)).setv 18 _ (by decide)).setv 19 _
        (by decide)).setm _ _).setv 6 _ (by decide)
    · exact frame_upd _ _ _ _ _ _ hFr' (by omega) (by omega)
    · intro C' hC2
      show Function.update σ'.mem _ _ _ = _
      rw [upd_ne _ _ _ _ (by omega)]; exact hA' C' hC2
    · intro C' hC'1 hC'2
      show Function.update σ'.mem _ _ _ = _
      rw [Function.update_apply]
      split_ifs with h
      · have : C' = C := by omega
        rw [this, W_rec S C hC1]; push_cast; ring
      · exact hC C' (by omega) hC'2
  · rintro σ' ⟨-, -, hFr', -, hC⟩
    exact ⟨hFr', fun C h1 h2 => hC C (by omega) h2⟩

end WProof2

theorem specW (P : Program) (hP : P[iW]? = some bodyW) : SpecW P := by
  refine ⟨bodyW, hP, ?_⟩
  intro lim d n K b p q S mem hOk hb hθ hRej hAnc
  have hK := hOk.hK
  have hS : 3 + 29 * n + 8 * K ≤ lim.space := by
    have := hOk.hspace; simp only [tbl0, upB] at this; omega
  have hW : 4 * (lim.space : ℤ) + 1 ≤ lim.word := by
    have := hOk.hword; push_cast at this
    have : (1 : ℤ) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by
      have h2 : (1 : ℤ) ≤ ((n : ℤ) + q + 2) ^ 4 := one_le_pow₀ (by omega)
      nlinarith
    linarith
  have hF : CF lim n K := ⟨hK, hS, hW⟩
  have hMle := bigM_le n
  have hTT : 12 * n + 52 + 20 + (13 * K + 6) + (32 * n + 6) + (72 * bigM n + 6) +
      (168 * bigM n + 6) ≤ 1000 * (n + 1) ^ 2 := by rw [hK]; nlinarith
  unfold bodyW
  refine Ends.seqB (T₁ := 12 * n + 52) (by omega) (Ends.mono (cP1_spec n K b p q mem hK hS hW) le_rfl
    (fun σ ⟨hB, hm⟩ => ?_))
  refine Ends.seqB (T₁ := 20) (by omega) (Ends.mono (wP0_spec n K hF σ hB) le_rfl
    (fun σ' ⟨hB', hm'⟩ => ?_))
  refine Ends.seqB (T₁ := 13 * K + 6) (by omega) (Ends.mono
    (wP1_spec n K mem hF σ' hB' (by rw [hm', hm]; exact frame_refl _ _)) le_rfl
    (fun σ ⟨hB, hFr, h0⟩ => ?_))
  refine Ends.seqB (T₁ := 32 * n + 6) (by omega) (Ends.mono
    (wP2_spec n K S mem hF hθ hRej hAnc σ hB hFr h0) le_rfl (fun σ ⟨hB, hFr, hA⟩ => ?_))
  refine Ends.seqB (T₁ := 72 * bigM n + 6) (by omega) (Ends.mono
    (wP3_spec n K S mem hF hθ σ hB hFr hA) le_rfl (fun σ ⟨hB, hFr, hA, hL⟩ => ?_))
  refine Ends.mono (wP4_spec n K S mem hF σ hB hFr hA hL) (by omega) ?_
  rintro σ ⟨hFr, hC⟩
  exact ⟨hC, hFr⟩

def gP0 : Stmt :=
  .set 15 (k 3 +' k 6 *' v 0) ;; .set 16 (k 3 +' k 10 *' v 0) ;; .set 17 (k 3 +' k 11 *' v 0) ;;
  .set 18 (k 3 +' k 12 *' v 0) ;; .set 19 (k 3 +' k 13 *' v 0) ;; .set 20 (k 3 +' k 14 *' v 0) ;;
  .set 21 (k 3 +' k 15 *' v 0) ;; .set 22 (k 3 +' k 16 *' v 0) ;; .set 23 (k 3 +' k 17 *' v 0)

def gI : Stmt :=
  .ite (M (v 16 +' v 6) =' k 0)
    (.ite (M (v 19 +' v 6) =' v 9)
      (.ite (M (v 15 +' v 6) =' v 10)
        (.ite (M (v 17 +' v 6) =' v 11)
          (.ite (M (v 18 +' v 6) =' v 12)
            (.ite (v 7 =' v 0) (.set 7 (v 6)) .skip ;; .set 8 (v 8 +' k 1))
            .skip) .skip) .skip) .skip) .skip

def gT1 : Stmt :=
  .set 9 (M (v 19 +' v 5)) ;; .set 10 (M (v 15 +' v 5)) ;; .set 11 (M (v 17 +' v 5)) ;;
  .set 12 (M (v 18 +' v 5)) ;; .set 7 (v 0) ;; .set 8 (k 0) ;;
  forL 6 (k 0) (v 0) gI ;;
  .store (v 20 +' v 5) (v 7) ;; .store (v 21 +' v 5) (v 8)

def gB1 : Stmt := .ite (M (v 16 +' v 5) =' k 0) gT1 .skip

def gP1 : Stmt := forL 5 (k 0) (v 0) gB1

def gT2b : Stmt :=
  .store (v 22 +' v 5) (v 9) ;;
  .set 10 (k 0) ;; .set 11 (k 0) ;;
  .while (v 11 <' v 7 +' k 1) (.set 10 (v 10 +' k 1) ;; .set 11 (v 11 +' v 9)) ;;
  .ite (v 11 -' v 9 =' v 7) .skip (.set 10 (v 10 +' k 1)) ;;
  .store (v 23 +' v 5) (v 10)

def gT2 : Stmt :=
  .set 7 (M (v 21 +' v 5)) ;; .set 8 (v 3 *' v 7) ;; .set 12 (k 16 *' v 4) ;; .set 9 (k 0) ;;
  .while (v 12 <' v 8 +' k 1) (.set 8 (v 8 -' v 12) ;; .set 9 (v 9 +' k 1)) ;;
  .ite (v 9 =' k 0) (.set 9 (k 1)) .skip ;;
  gT2b

def gB2 : Stmt := .ite (M (v 16 +' v 5) =' k 0) (.ite (M (v 20 +' v 5) =' v 5) gT2 .skip) .skip

def gP2 : Stmt := forL 5 (k 0) (v 0) gB2

def bodyGroups : Stmt := gP0 ;; gP1 ;; gP2

def GBase (n p q : ℕ) (σ : State) : Prop :=
  σ.loc 0 = n ∧ σ.loc 3 = p ∧ σ.loc 4 = q ∧ σ.loc 15 = (vb n 4 : ℤ) ∧ σ.loc 16 = (vb n 8 : ℤ) ∧
    σ.loc 17 = (vb n 9 : ℤ) ∧ σ.loc 18 = (vb n 10 : ℤ) ∧ σ.loc 19 = (vb n 11 : ℤ) ∧
    σ.loc 20 = (vb n 12 : ℤ) ∧ σ.loc 21 = (vb n 13 : ℤ) ∧ σ.loc 22 = (vb n 14 : ℤ) ∧
    σ.loc 23 = (vb n 15 : ℤ)

theorem GBase.setv {n p q : ℕ} {σ : State} (h : GBase n p q σ) (x : ℕ) (a : ℤ)
    (hx : 5 ≤ x ∧ x ≤ 12) : GBase n p q (σ.setv x a) := by
  obtain ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
  simp only [GBase, State.setv_loc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

theorem GBase.setm {n p q : ℕ} {σ : State} (h : GBase n p q σ) (a : ℕ) (e : ℤ) :
    GBase n p q (σ.setm a e) := h

abbrev gm {n : ℕ} (S : Setup n) (v u : Fin n) : Prop := u ∈ groupOf S v

def RInv {n : ℕ} (S : Setup n) (v : Fin n) (i : ℕ) (r : ℤ) : Prop :=
  (r = n ∧ ∀ u : Fin n, u.val < i → ¬ gm S v u) ∨
    ∃ w : Fin n, r = w ∧ w.val < i ∧ gm S v w ∧ ∀ u : Fin n, u < w → ¬ gm S v u

theorem RInv_skip {n : ℕ} (S : Setup n) (v : Fin n) (i : ℕ) (r : ℤ) (hi : i < n)
    (h : RInv S v i r) (hg : ¬ gm S v ⟨i, hi⟩) : RInv S v (i + 1) r := by
  rcases h with ⟨h1, h2⟩ | ⟨w, h1, h2, h3, h4⟩
  · refine Or.inl ⟨h1, fun u hu => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | hu
    · exact h2 u hu
    · have : u = ⟨i, hi⟩ := Fin.ext hu
      rw [this]; exact hg
  · exact Or.inr ⟨w, h1, by omega, h3, h4⟩

theorem RInv_hit {n : ℕ} (S : Setup n) (v : Fin n) (i : ℕ) (r : ℤ) (hi : i < n)
    (h : RInv S v i r) (hg : gm S v ⟨i, hi⟩) :
    RInv S v (i + 1) (if r = n then (i : ℤ) else r) := by
  rcases h with ⟨h1, h2⟩ | ⟨w, h1, h2, h3, h4⟩
  · rw [if_pos h1]
    exact Or.inr ⟨⟨i, hi⟩, rfl, by simp, hg, fun u hu => h2 u hu⟩
  · have : r ≠ n := by rw [h1]; have := w.isLt; omega
    rw [if_neg this]
    exact Or.inr ⟨w, h1, by omega, h3, h4⟩

theorem RInv_rep {n : ℕ} (S : Setup n) (v : Fin n) (r : ℤ) (hv : ¬ Rejected S v)
    (h : RInv S v n r) : r = ((rep S v : ℕ) : ℤ) := by
  rcases h with ⟨h1, h2⟩ | ⟨w, h1, h2, h3, h4⟩
  · exact absurd (self_mem_groupOf S v hv) (h2 v v.isLt)
  · rw [h1, rep_eq S v w h3 (fun u hu => not_lt.1 (fun hlt => h4 u hlt hu))]

theorem cnt_gm {n : ℕ} (S : Setup n) (v : Fin n) : cnt (gm S v) n = gsize S v := by
  rw [cnt_full]; unfold gsize; congr 1; ext u; simp

def GIn {n : ℕ} (S : Setup n) (m : ℕ → ℤ) : Prop :=
  ∀ u : Fin n, m (vb n 8 + u) = bit (Rejected S u) ∧
    m (vb n 11 + u) = (if Rejected S u then 0 else (anchor S u : ℤ)) ∧
    m (vb n 4 + u) = scale S u ∧ m (vb n 9 + u) = A S u ∧ m (vb n 10 + u) = B S u

structure GF (lim : Limits) (n : ℕ) : Prop where
  hS : 3 + 29 * n ≤ lim.space
  hW : 4 * (lim.space : ℤ) + 1 ≤ lim.word

section GroupsProof

variable {lim : Limits} {P : Program} {d : ℕ}

def IJ (n p q : ℕ) (S : Setup n) (v : Fin n) (m0 : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  GBase n p q σ ∧ σ.loc 5 = (v : ℕ) ∧ σ.loc 6 = i ∧ σ.mem = m0 ∧ σ.loc 9 = anchor S v ∧
    σ.loc 10 = scale S v ∧ σ.loc 11 = A S v ∧ σ.loc 12 = B S v ∧
    σ.loc 8 = cnt (gm S v) i ∧ RInv S v i (σ.loc 7)

theorem gI_spec (n p q : ℕ) (S : Setup n) (vv : Fin n) (m0 : ℕ → ℤ) (hF : GF lim n)
    (hv : ¬ Rejected S vv) (hin : GIn S m0) (i : ℕ) (σ : State) (hi : i < n)
    (hI : IJ n p q S vv m0 i σ) :
    Ends lim P d gI σ 45 (fun σ' => σ'.loc 6 = i ∧ IJ n p q S vv m0 (i + 1) (σ'.setv 6 (i + 1))) := by
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨hB, h5, h6, hm, h9, h10, h11, h12, h8, hr⟩ := hI
  obtain ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hB
  set u : Fin n := ⟨i, hi⟩ with hu
  obtain ⟨r8, r11, r4, r9, r10⟩ := hin u
  have hvb : ∀ j, j < 27 → vb n j + n ≤ 3 + 29 * n := by intro j hj; simp only [vb]; nlinarith
  have hv4 := hvb 4 (by norm_num)
  have hv8 := hvb 8 (by norm_num)
  have hv9 := hvb 9 (by norm_num)
  have hv10 := hvb 10 (by norm_num)
  have hv11 := hvb 11 (by norm_num)
  have hcl := cnt_le (gm S vv) i

  have hskip : ¬ gm S vv u →
      σ.loc 6 = i ∧ IJ n p q S vv m0 (i + 1) (σ.setv 6 (i + 1)) := by
    intro hg
    refine ⟨h6, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact GBase.setv ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ 6 _ (by omega)
    all_goals simp only [State.setv_loc, State.setv_mem, Function.update_self,
      Function.update_of_ne (show (5:ℕ) ≠ 6 by decide), Function.update_of_ne (show (9:ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (10:ℕ) ≠ 6 by decide), Function.update_of_ne (show (11:ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (12:ℕ) ≠ 6 by decide), Function.update_of_ne (show (8:ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (7:ℕ) ≠ 6 by decide)]
    · exact h5
    · push_cast; ring
    · exact hm
    · exact h9
    · exact h10
    · exact h11
    · exact h12
    · rw [h8, cnt_succ _ _ hi, if_neg hg]; simp
    · exact RInv_skip S vv i _ hi hr hg
  have hmem : ∀ j : ℕ, (j = 4 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) →
      vb n j + i < lim.space := by
    intro j hj; rcases hj with rfl | rfl | rfl | rfl | rfl <;> omega
  unfold gI
  have hN16 : (v 16 +' v 6).val σ = ((vb n 8 + i : ℕ) : ℤ) := by simp [h16, h6]
  have hN19 : (v 19 +' v 6).val σ = ((vb n 11 + i : ℕ) : ℤ) := by simp [h19, h6]
  have hN15 : (v 15 +' v 6).val σ = ((vb n 4 + i : ℕ) : ℤ) := by simp [h15, h6]
  have hN17 : (v 17 +' v 6).val σ = ((vb n 9 + i : ℕ) : ℤ) := by simp [h17, h6]
  have hN18 : (v 18 +' v 6).val σ = ((vb n 10 + i : ℕ) : ℤ) := by simp [h18, h6]
  have sf : ∀ (a : Expr) (j : ℕ), (j = 4 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) →
      a.val σ = ((vb n j + i : ℕ) : ℤ) → a.Safe lim σ → (M a).Safe lim σ :=
    fun a j hj hN ha => safe_load σ a _ hN ha (hmem j hj)
  have s16 : (v 16 +' v 6).Safe lim σ := by simp [h16, h6, abs_le]; omega
  have s19 : (v 19 +' v 6).Safe lim σ := by simp [h19, h6, abs_le]; omega
  have s15 : (v 15 +' v 6).Safe lim σ := by simp [h15, h6, abs_le]; omega
  have s17 : (v 17 +' v 6).Safe lim σ := by simp [h17, h6, abs_le]; omega
  have s18 : (v 18 +' v 6).Safe lim σ := by simp [h18, h6, abs_le]; omega
  have hgm := mem_groupOf S vv u
  refine Ends.iteL ⟨sf _ 8 (by omega) hN16 s16, by simp <;> omega⟩ (by simp) ?_
    (fun hc => Ends.skip' (hskip (fun hg => hc ?_)))
  rotate_left
  · rw [holds_load_eq σ _ _ _ hN16, hm, r8]
    simp [bit, (hgm.1 hg).1]
  intro hc
  rw [holds_load_eq σ _ _ _ hN16, hm, r8] at hc
  have hnr : ¬ Rejected S u := (bit_eq_zero _).1 (by simpa using hc)
  rw [if_neg hnr] at r11
  refine Ends.iteL ⟨sf _ 11 (by omega) hN19 s19, trivial⟩ (by simp) ?_
    (fun hc => Ends.skip' (hskip (fun hg => hc ?_)))
  rotate_left
  · rw [holds_load_eq σ _ _ _ hN19, hm, r11]; simp [h9, (hgm.1 hg).2.1]
  intro hc2
  rw [holds_load_eq σ _ _ _ hN19, hm, r11] at hc2
  simp only [Expr.val, h9, Nat.cast_inj] at hc2
  refine Ends.iteL ⟨sf _ 4 (by omega) hN15 s15, trivial⟩ (by simp) ?_
    (fun hc => Ends.skip' (hskip (fun hg => hc ?_)))
  rotate_left
  · rw [holds_load_eq σ _ _ _ hN15, hm, r4]; simp [h10, (hgm.1 hg).2.2.1]
  intro hc3
  rw [holds_load_eq σ _ _ _ hN15, hm, r4] at hc3
  simp only [Expr.val, h10, Nat.cast_inj] at hc3
  refine Ends.iteL ⟨sf _ 9 (by omega) hN17 s17, trivial⟩ (by simp) ?_
    (fun hc => Ends.skip' (hskip (fun hg => hc ?_)))
  rotate_left
  · rw [holds_load_eq σ _ _ _ hN17, hm, r9]; simp [h11, (hgm.1 hg).2.2.2.1]
  intro hc4
  rw [holds_load_eq σ _ _ _ hN17, hm, r9] at hc4
  simp only [Expr.val, h11] at hc4
  refine Ends.iteL ⟨sf _ 10 (by omega) hN18 s18, trivial⟩ (by simp) ?_
    (fun hc => Ends.skip' (hskip (fun hg => hc ?_)))
  rotate_left
  · rw [holds_load_eq σ _ _ _ hN18, hm, r10]; simp [h12, (hgm.1 hg).2.2.2.2]
  intro hc5
  rw [holds_load_eq σ _ _ _ hN18, hm, r10] at hc5
  simp only [Expr.val, h12] at hc5
  have hg : gm S vv u := hgm.2 ⟨hnr, hc2, hc3, hc4, hc5⟩

  have hpost : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc 7 = (if σ.loc 7 = n then (i : ℤ) else σ.loc 7) →
      σ'.loc 8 = σ.loc 8 + 1 → (∀ x, x ≠ 7 → x ≠ 8 → σ'.loc x = σ.loc x) →
      σ'.loc 6 = i ∧ IJ n p q S vv m0 (i + 1) (σ'.setv 6 (i + 1)) := by
    intro σ' hm' h7' h8' hx
    refine ⟨by rw [hx 6 (by decide) (by decide), h6], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · refine GBase.setv ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ 6 _ (by omega) <;>
        rw [hx _ (by decide) (by decide)] <;> assumption
    all_goals simp only [State.setv_loc, State.setv_mem, Function.update_self,
      Function.update_of_ne (show (5:ℕ) ≠ 6 by decide), Function.update_of_ne (show (9:ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (10:ℕ) ≠ 6 by decide), Function.update_of_ne (show (11:ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (12:ℕ) ≠ 6 by decide), Function.update_of_ne (show (8:ℕ) ≠ 6 by decide),
      Function.update_of_ne (show (7:ℕ) ≠ 6 by decide)]
    · rw [hx 5 (by decide) (by decide), h5]
    · push_cast; ring
    · rw [hm', hm]
    · rw [hx 9 (by decide) (by decide), h9]
    · rw [hx 10 (by decide) (by decide), h10]
    · rw [hx 11 (by decide) (by decide), h11]
    · rw [hx 12 (by decide) (by decide), h12]
    · rw [h8', h8, cnt_succ _ _ hi, if_pos hg]; push_cast; ring
    · rw [h7']; exact RInv_hit S vv i _ hi hr hg
  refine Ends.iteB (by simp) (by simp) (fun hc6 => ?_) (fun hc6 => ?_)
  · have hc6' : σ.loc 7 = n := by simpa [h0] using hc6
    refine Ends.setB (by simp) (by simp) ?_
    refine Ends.setL (by simp [State.setv, h8, abs_le]; omega) (by simp) ?_
    refine hpost _ (by simp [State.setv]) ?_ ?_ ?_
    · simp [State.setv, hc6', h6]
    · simp [State.setv]
    · intro x h7 h8x; simp [State.setv, h7, h8x]
  · have hc6' : ¬ σ.loc 7 = n := by simpa [h0] using hc6
    refine Ends.skipB ?_
    refine Ends.setL (by simp [h8, abs_le]; omega) (by simp) ?_
    refine hpost _ (by simp [State.setv]) ?_ ?_ ?_
    · simp [State.setv, hc6']
    · simp [State.setv]
    · intro x h7 h8x; simp [State.setv, h8x]

end GroupsProof

theorem vb_vals (n : ℕ) : vb n 4 = 3 + 6 * n ∧ vb n 8 = 3 + 10 * n ∧ vb n 9 = 3 + 11 * n ∧
    vb n 10 = 3 + 12 * n ∧ vb n 11 = 3 + 13 * n ∧ vb n 12 = 3 + 14 * n ∧ vb n 13 = 3 + 15 * n ∧
    vb n 14 = 3 + 16 * n ∧ vb n 15 = 3 + 17 * n := by
  simp only [vb]; omega

abbrev RG (n : ℕ) : List (ℕ × ℕ) := [(vb n 12, 4 * n)]

theorem gin_frame {n : ℕ} (S : Setup n) (mem m : ℕ → ℤ) (hin : GIn S mem)
    (hFr : Frame mem m (RG n)) : GIn S m := by
  intro u
  obtain ⟨e1, e2, e3, e4, e5⟩ := hin u
  have hu := u.isLt
  obtain ⟨b4, b8, b9, b10, b11, b12, -⟩ := vb_vals n
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [frame_lt hFr _ (by omega)]; exact e1
  · rw [frame_lt hFr _ (by omega)]; exact e2
  · rw [frame_lt hFr _ (by omega)]; exact e3
  · rw [frame_lt hFr _ (by omega)]; exact e4
  · rw [frame_lt hFr _ (by omega)]; exact e5

def RepOK {n : ℕ} (S : Setup n) (m : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ w : Fin n, w.val < j → ¬ Rejected S w →
    m (vb n 12 + w) = ((rep S w : ℕ) : ℤ) ∧ m (vb n 13 + w) = (gsize S w : ℤ)

def DelOK {n : ℕ} (S : Setup n) (p q : ℕ) (m : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ g : Fin n, g.val < j → g ∈ groups S →
    m (vb n 14 + g) = (delta S (gam p q) g : ℤ) ∧ m (vb n 15 + g) = ((Dset S (gam p q) g).card : ℤ)

section GroupsProof2

variable {lim : Limits} {P : Program} {d : ℕ}

def I1 (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  GBase n p q σ ∧ σ.loc 5 = j ∧ Frame mem σ.mem (RG n) ∧ RepOK S σ.mem j

theorem IJ_init (n p q : ℕ) (S : Setup n) (vv : Fin n) (σ : State) (hB : GBase n p q σ)
    (h5 : σ.loc 5 = ((vv : ℕ) : ℤ)) :
    IJ n p q S vv σ.mem 0 (((((((σ.setv 9 (anchor S vv : ℤ)).setv 10 (scale S vv : ℤ)).setv 11
      (A S vv)).setv 12 (B S vv)).setv 7 (n : ℤ)).setv 8 0).setv 6 ((0 : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((((((hB.setv 9 _ (by omega)).setv 10 _ (by omega)).setv 11 _ (by omega)).setv 12 _
      (by omega)).setv 7 _ (by omega)).setv 8 _ (by omega)).setv 6 _ (by omega))
  · simp [State.setv, Function.update_apply, h5]
  · simp [State.setv]
  · simp [State.setv]
  · simp [State.setv]
  · simp [State.setv]
  · simp [State.setv]
  · simp [State.setv, cnt_zero]
  · exact Or.inl ⟨by simp [State.setv], fun u hu => absurd hu (Nat.not_lt_zero _)⟩

theorem gB1_spec (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : GF lim n) (hin : GIn S mem)
    (j : ℕ) (σ : State) (hj : j < n) (hI : I1 n p q S mem j σ) :
    Ends lim P d gB1 σ (53 * n + 47)
      (fun σ' => σ'.loc 5 = j ∧ I1 n p q S mem (j + 1) (σ'.setv 5 (j + 1))) := by
  have hF' := hF
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨hB, h5, hFr, hR⟩ := hI
  obtain ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hB
  obtain ⟨b4, b8, b9, b10, b11, b12, b13, b14, b15⟩ := vb_vals n
  set vv : Fin n := ⟨j, hj⟩ with hvv
  have hin' := gin_frame S mem σ.mem hin hFr
  obtain ⟨r8, r11, r4, r9, r10⟩ := hin' vv
  have hN16 : (v 16 +' v 5).val σ = ((vb n 8 + j : ℕ) : ℤ) := by simp [h16, h5]
  unfold gB1
  refine Ends.iteL ⟨safe_load σ _ _ hN16 (by simp [h16, h5, abs_le]; omega) (by omega),
    by simp <;> omega⟩ (by simp) (fun hc => ?_) (fun hc => ?_)
  · rw [holds_load_eq σ _ _ _ hN16, r8] at hc
    have hnr : ¬ Rejected S vv := (bit_eq_zero _).1 (by simpa using hc)
    rw [if_neg hnr] at r11
    change σ.mem (vb n 11 + j) = _ at r11
    change σ.mem (vb n 4 + j) = _ at r4
    change σ.mem (vb n 9 + j) = _ at r9
    change σ.mem (vb n 10 + j) = _ at r10
    unfold gT1
    refine loadB (vb n 11 + j) (by simp [h19, h5]) (by simp [h19, h5, abs_le]; omega) (by omega)
      (by simp) ?_
    refine loadB (vb n 4 + j) (by simp [State.setv, h15, h5])
      (by simp [State.setv, h15, h5, abs_le]; omega) (by omega) (by simp) ?_
    refine loadB (vb n 9 + j) (by simp [State.setv, h17, h5])
      (by simp [State.setv, h17, h5, abs_le]; omega) (by omega) (by simp) ?_
    refine loadB (vb n 10 + j) (by simp [State.setv, h18, h5])
      (by simp [State.setv, h18, h5, abs_le]; omega) (by omega) (by simp) ?_
    simp only [State.setv_mem, r11, r4, r9, r10]
    refine setVB (n : ℤ) (by simp [State.setv, h0]) (by simp) (by simp) ?_
    refine setVB 0 (by simp) (by simp <;> omega) (by simp) ?_
    refine Ends.forB (I := IJ n p q S vv σ.mem) 0 n 45 (by simp <;> omega) (by simp) (by omega)
      (by omega) ?_ ?_ (fun i σ' _ hi hI => gI_spec n p q S vv σ.mem hF' hnr hin' i σ' hi hI)
      (by simp [forOv]; omega) ?_
    · exact IJ_init n p q S vv σ ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ h5
    · rintro i σ' - - ⟨hB', -, h6', -⟩
      exact ⟨h6', trivial, by simp [hB'.1]⟩
    · rintro σ2 ⟨hB2, h52, -, hm2, -, -, -, -, h82, hr2⟩
      obtain ⟨h0', h3', h4', h15', h16', h17', h18', h19', h20', h21', h22', h23'⟩ := hB2
      have h72 := RInv_rep S vv _ hnr hr2
      have h52' : σ2.loc 5 = (j : ℤ) := h52
      rw [cnt_gm] at h82
      refine storeNB (vb n 12 + j) ((rep S vv : ℕ) : ℤ) (by simp [h20', h52']) (by simp [h72])
        (by simp [h20', h52', abs_le]; omega) (by simp) (by omega) (by simp [forOv] <;> omega) ?_
      refine storeNL (vb n 13 + j) (gsize S vv : ℤ) (by simp [State.setm, h21', h52'])
        (by simp [State.setm, h82]) (by simp [State.setm, h21', h52', abs_le]; omega) (by simp)
        (by omega) (by simp [forOv] <;> omega) ?_
      refine ⟨by simp [State.setm, h52'], ?_, by simp [State.setv], ?_, ?_⟩
      · exact (((GBase.setm ⟨h0', h3', h4', h15', h16', h17', h18', h19', h20', h21', h22', h23'⟩
          _ _).setm _ _).setv 5 _ (by omega))
      · simp only [State.setv_mem, State.setm_mem, hm2]
        refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
        exact frame_upd _ _ _ _ _ _ hFr (by omega) (by omega)
      · intro w hw hwr
        simp only [State.setv_mem, State.setm_mem, hm2]
        have := w.isLt
        by_cases hwj : w.val = j
        · have hw' : w = vv := Fin.ext hwj
          subst hw'
          rw [upd_ne _ _ _ _ (by omega), upd_eq _ _ _ _ rfl, upd_eq _ _ _ _ rfl]
          exact ⟨rfl, rfl⟩
        · rw [upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega),
            upd_ne _ _ _ _ (by omega)]
          exact hR w (by omega) hwr
  · rw [holds_load_eq σ _ _ _ hN16, r8] at hc
    have hrj : Rejected S vv := by by_contra h; exact hc (by simp [bit, h])
    refine Ends.skip' ⟨h5, GBase.setv ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ 5 _
      (by omega), by simp [State.setv], hFr, ?_⟩
    intro w hw hwr
    have hwj : w.val ≠ j := fun h => hwr (by rw [show w = vv from Fin.ext h]; exact hrj)
    exact hR w (by omega) hwr

theorem gP1_spec (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : GF lim n) (hin : GIn S mem)
    (σ : State) (hB : GBase n p q σ) (hm : σ.mem = mem) :
    Ends lim P d gP1 σ (n * (53 * n + 55) + 6)
      (fun σ' => GBase n p q σ' ∧ Frame mem σ'.mem (RG n) ∧ RepOK S σ'.mem n) := by
  have hF' := hF
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  unfold gP1
  refine Ends.forL' 0 n (53 * n + 47) (I1 n p q S mem) (by simp <;> omega) (by simp) (by omega)
    (by omega) ?_ ?_ (fun j σ' _ hj hI => gB1_spec n p q S mem hF' hin j σ' hj hI)
    (by simp [forOv]; ring_nf; omega) ?_
  · exact ⟨hB.setv 5 _ (by omega), by simp [State.setv], by rw [State.setv_mem, hm]; exact frame_refl _ _,
      fun w hw => absurd hw (Nat.not_lt_zero _)⟩
  · rintro j σ' - - ⟨hB', h5, -, -⟩
    exact ⟨h5, trivial, by simp [hB'.1]⟩
  · rintro σ' ⟨hB', -, hFr, hR⟩; exact ⟨hB', hFr, hR⟩

def I2 (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  GBase n p q σ ∧ σ.loc 5 = j ∧ Frame mem σ.mem (RG n) ∧ RepOK S σ.mem n ∧ DelOK S p q σ.mem j

theorem gsize_le {n : ℕ} (S : Setup n) (g : Fin n) : gsize S g ≤ n := by
  unfold gsize; exact (Finset.card_le_univ _).trans (by simp)

theorem gT2b_spec (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : GF lim n)
    (hX : ((q * n + 16 * q + 4 * n + 10 : ℕ) : ℤ) ≤ lim.word) (j : ℕ) (g : Fin n)
    (hgj : (g : ℕ) = j) (hg : g ∈ groups S) (δ : ℕ) (hδ : delta S (gam p q) g = δ) (hδ1 : 1 ≤ δ)
    (hδn : δ ≤ n + 1) (σ : State) (hI : I2 n p q S mem j σ) (h7 : σ.loc 7 = gsize S g)
    (h9 : σ.loc 9 = δ) :
    Ends lim P d gT2b σ (14 * (gsize S g / δ + 1) + 30)
      (fun σ' => σ'.loc 5 = j ∧ I2 n p q S mem (j + 1) (σ'.setv 5 (j + 1))) := by
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨hB, h5, hFr, hR, hD⟩ := hI
  obtain ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hB
  obtain ⟨b4, b8, b9, b10, b11, b12, b13, b14, b15⟩ := vb_vals n
  have hjn : j < n := hgj ▸ g.isLt
  have hgs := gsize_le S g
  have hX' : (q : ℤ) * n + 16 * q + 4 * n + 10 ≤ lim.word := by push_cast at hX; linarith
  have hqn : (0 : ℤ) ≤ (q : ℤ) * n := by positivity
  have hdm := Nat.div_mul_le_self (gsize S g) δ
  have hlt := Nat.lt_div_mul_add (a := gsize S g) (by omega : 0 < δ)
  have hcard := Dset_card S (gam p q) g
  rw [hδ] at hcard
  unfold gT2b
  refine storeNB (vb n 14 + j) δ (by simp [h22, h5]) (by simp [h9]) (by simp [h22, h5, abs_le]; omega)
    (by simp) (by omega) (by simp) ?_
  refine setVB 0 (by simp) (by simp <;> omega) (by simp) ?_
  refine setVB 0 (by simp) (by simp <;> omega) (by simp) ?_
  set m1 := Function.update σ.mem (vb n 14 + j) (δ : ℤ) with hm1

  have hfin : ∀ (σ'' : State) (c : ℕ), GBase n p q σ'' → σ''.loc 5 = j → σ''.mem = m1 →
      σ''.loc 10 = c → c = (Dset S (gam p q) g).card →
      Ends lim P d (.store (v 23 +' v 5) (v 10)) σ'' 5
        (fun σ' => σ'.loc 5 = j ∧ I2 n p q S mem (j + 1) (σ'.setv 5 (j + 1))) := by
    intro σ'' c hB'' h5'' hm'' h10'' hc
    obtain ⟨g0, g3, g4, g15, g16, g17, g18, g19, g20, g21, g22, g23⟩ := hB''
    have hcn : c ≤ n + 2 := by
      have : (Dset S (gam p q) g).card ≤ gsize S g + 2 := by
        rw [hcard]; have := Nat.div_le_self (gsize S g) δ; split_ifs <;> omega
      omega
    refine storeNL (vb n 15 + j) c (by simp [g23, h5'']) (by simp [h10''])
      (by simp [g23, h5'', abs_le]; omega) (by simp) (by omega) (by simp) ?_
    refine ⟨by simp [State.setm, h5''], ?_, by simp [State.setv], ?_, ?_, ?_⟩
    · exact (GBase.setm ⟨g0, g3, g4, g15, g16, g17, g18, g19, g20, g21, g22, g23⟩ _ _).setv 5 _
        (by omega)
    · simp only [State.setv_mem, State.setm_mem, hm'', hm1]
      refine frame_upd _ _ _ _ _ _ ?_ (by omega) (by omega)
      exact frame_upd _ _ _ _ _ _ hFr (by omega) (by omega)
    · intro w hw hwr
      have := w.isLt
      simp only [State.setv_mem, State.setm_mem, hm'', hm1]
      rw [upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega),
        upd_ne _ _ _ _ (by omega)]
      exact hR w hw hwr
    · intro g' hg' hgr
      have := g'.isLt
      simp only [State.setv_mem, State.setm_mem, hm'', hm1]
      by_cases hgg : (g' : ℕ) = j
      · have : g' = g := Fin.ext (by omega)
        subst this
        rw [upd_ne _ _ _ _ (by omega), upd_eq _ _ _ _ (by omega), upd_eq _ _ _ _ (by omega), hδ, hc]
        exact ⟨rfl, rfl⟩
      · rw [upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega), upd_ne _ _ _ _ (by omega),
          upd_ne _ _ _ _ (by omega)]
        exact hD g' (by omega) hgr
  refine Ends.whileB (I := fun i σ' => GBase n p q σ' ∧ σ'.loc 5 = j ∧ σ'.mem = m1 ∧
      σ'.loc 7 = gsize S g ∧ σ'.loc 9 = δ ∧ σ'.loc 10 = i ∧ σ'.loc 11 = ((i * δ : ℕ) : ℤ))
    (gsize S g / δ + 1) 8 ?_ (by simp; ring_nf; omega) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((GBase.setm ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ _ _).setv 10 _
        (by omega)).setv 11 _ (by omega)
    all_goals simp [State.setv, State.setm, h5, h7, h9, hm1]
  · rintro i σ' hi ⟨hB', h5', hm', h7', h9', h10', h11'⟩
    have hiδ : i * δ ≤ gsize S g := le_trans (Nat.mul_le_mul_right δ (by omega)) hdm
    have hi' : i ≤ gsize S g := le_trans (by omega) (Nat.div_le_self (gsize S g) δ)
    have hiδ' : (i + 1) * δ = i * δ + δ := by ring
    have hz : ((i * δ : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hiδ
    refine ⟨by simp [h7', abs_le]; omega, ?_, ?_⟩
    · show σ'.loc 11 < σ'.loc 7 + 1
      rw [h11', h7']; omega
    refine setVB ((i + 1 : ℕ) : ℤ) (by simp [h10']) (by simp [h10', abs_le]; omega) (by simp) ?_
    refine setVL (((i + 1) * δ : ℕ) : ℤ) (by simp [State.setv, h11', h9']; push_cast; ring)
      ?_ (by simp) ?_
    · refine ⟨trivial, trivial, ?_⟩
      show |(σ'.setv 10 ((i + 1 : ℕ) : ℤ)).loc 11 + (σ'.setv 10 ((i + 1 : ℕ) : ℤ)).loc 9| ≤ _
      simp only [State.setv_loc, Function.update_of_ne (show (11:ℕ) ≠ 10 by decide),
        Function.update_of_ne (show (9:ℕ) ≠ 10 by decide), h11', h9', abs_le]
      omega
    refine ⟨((hB'.setv 10 _ (by omega)).setv 11 _ (by omega)), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [State.setv, h5', hm', h7', h9']
  · rintro σ' ⟨hB', h5', hm', h7', h9', h10', h11'⟩
    have hR2 : (gsize S g / δ + 1) * δ = gsize S g / δ * δ + δ := by ring
    have hz : (((gsize S g / δ + 1) * δ : ℕ) : ℤ) = ((gsize S g / δ * δ : ℕ) : ℤ) + δ := by
      rw [hR2]; push_cast; ring
    have hz2 : ((gsize S g / δ * δ : ℕ) : ℤ) ≤ gsize S g := by exact_mod_cast hdm
    have hz3 : (gsize S g : ℤ) < ((gsize S g / δ * δ : ℕ) : ℤ) + δ := by exact_mod_cast hlt
    refine ⟨by simp [h7', abs_le]; omega, ?_, ?_⟩
    · show ¬ σ'.loc 11 < σ'.loc 7 + 1
      rw [h11', h7']; omega
    have hR2n := Nat.div_le_self (gsize S g) δ
    refine Ends.iteB ⟨⟨trivial, trivial, ?_⟩, trivial⟩ (by simp <;> omega) (fun hc => ?_) (fun hc => ?_)
    · show |σ'.loc 11 - σ'.loc 9| ≤ _
      rw [h11', h9', abs_le]; omega
    · have hc0 : σ'.loc 11 - σ'.loc 9 = σ'.loc 7 := hc
      rw [h11', h9', h7'] at hc0
      have hc' : gsize S g / δ * δ = gsize S g := by
        have : ((gsize S g / δ * δ : ℕ) : ℤ) = gsize S g := by omega
        exact_mod_cast this
      have hdv : δ ∣ gsize S g := Dvd.intro_left _ hc'
      refine Ends.skipB (Ends.mono (hfin σ' (gsize S g / δ + 1) hB' h5' hm' h10' ?_)
        (by simp <;> omega) (fun _ h => h))
      rw [hcard, if_pos hdv]
    · have hc0 : ¬ σ'.loc 11 - σ'.loc 9 = σ'.loc 7 := hc
      rw [h11', h9', h7'] at hc0
      have hc' : gsize S g / δ * δ ≠ gsize S g := by
        intro h; apply hc0; rw [hz]; rw [h]; ring
      have hdv : ¬ δ ∣ gsize S g := fun h => hc' (Nat.div_mul_cancel h)
      refine Ends.setB ⟨trivial, by simp <;> omega, ?_⟩ (by simp <;> omega) ?_
      · show |σ'.loc 10 + 1| ≤ lim.word
        have e1 : (0:ℤ) ≤ σ'.loc 10 := by rw [h10']; positivity
        have e2 : σ'.loc 10 ≤ (gsize S g : ℤ) + 1 := by
          rw [h10']; exact_mod_cast (by omega : gsize S g / δ + 1 ≤ gsize S g + 1)
        rw [abs_le]; omega
      refine Ends.mono (hfin _ (gsize S g / δ + 1 + 1) (hB'.setv 10 _ (by omega))
        (by simp [State.setv, h5']) (by simp [State.setv, hm']) (by simp [State.setv, h10']) ?_)
        (by simp <;> omega) (fun _ h => h)
      rw [hcard, if_neg hdv]

theorem I2_same {n p q : ℕ} {S : Setup n} {mem : ℕ → ℤ} {j : ℕ} {σ σ' : State}
    (hI : I2 n p q S mem j σ) (hB : GBase n p q σ') (h5 : σ'.loc 5 = j) (hm : σ'.mem = σ.mem) :
    I2 n p q S mem j σ' := by
  obtain ⟨-, -, hFr, hR, hD⟩ := hI
  exact ⟨hB, h5, hm ▸ hFr, hm ▸ hR, hm ▸ hD⟩

theorem gT2_spec (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : GF lim n)
    (hX : ((q * n + 16 * q + 4 * n + 10 : ℕ) : ℤ) ≤ lim.word) (hp : 0 < p) (hpq : p < q)
    (j : ℕ) (g : Fin n) (hgj : (g : ℕ) = j) (hg : g ∈ groups S) (σ : State)
    (hI : I2 n p q S mem j σ) :
    Ends lim P d gT2 σ (28 * n + 71)
      (fun σ' => σ'.loc 5 = j ∧ I2 n p q S mem (j + 1) (σ'.setv 5 (j + 1))) := by
  have hF' := hF
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hI' := hI
  obtain ⟨hB, h5, hFr, hR, hD⟩ := hI
  obtain ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hB
  obtain ⟨b4, b8, b9, b10, b11, b12, b13, b14, b15⟩ := vb_vals n
  have hjn : j < n := hgj ▸ g.isLt
  have hnr : ¬ Rejected S g := ((mem_groups S g).1 hg).1
  have hgsm : σ.mem (vb n 13 + j) = gsize S g := by
    have := (hR g g.isLt hnr).2; rw [hgj] at this; exact this
  have hgs := gsize_le S g
  have hX' : (q : ℤ) * n + 16 * q + 4 * n + 10 ≤ lim.word := by push_cast at hX; linarith
  have hx0 : p * gsize S g ≤ q * n := Nat.mul_le_mul (by omega) hgs
  have hx0' : ((p * gsize S g : ℕ) : ℤ) ≤ (q : ℤ) * n := by exact_mod_cast hx0
  have hQ : 0 < 16 * q := by omega
  have hR1Q := Nat.div_mul_le_self (p * gsize S g) (16 * q)
  have hlt1 := Nat.lt_div_mul_add (a := p * gsize S g) hQ
  have hR1n : p * gsize S g / (16 * q) ≤ n := Nat.div_le_of_le_mul (by nlinarith)
  have hδ := delta_eq S p q (by omega) g
  have hδn : max 1 (p * gsize S g / (16 * q)) ≤ n + 1 := by omega
  have hR2n := Nat.div_le_self (gsize S g) (max 1 (p * gsize S g / (16 * q)))
  unfold gT2
  refine loadB (vb n 13 + j) (by simp [h21, h5]) (by simp [h21, h5, abs_le]; omega) (by omega)
    (by simp) ?_
  rw [hgsm]
  have hpg : (p : ℤ) * (gsize S g : ℤ) ≤ (q : ℤ) * n := by push_cast at hx0'; exact hx0'
  have hpg0 : (0 : ℤ) ≤ (p : ℤ) * (gsize S g : ℤ) := by positivity
  refine setVB ((p * gsize S g : ℕ) : ℤ) (by simp [State.setv, h3]) (by simp [State.setv, h3, abs_le]; first | omega | (constructor <;> omega)) (by simp) ?_
  refine setVB ((16 * q : ℕ) : ℤ) (by simp [State.setv, h4]) (by simp [State.setv, h4, abs_le]; omega)
    (by simp) ?_
  refine setVB 0 (by simp) (by simp <;> omega) (by simp) ?_
  refine Ends.whileB (I := fun i σ' => GBase n p q σ' ∧ σ'.loc 5 = j ∧ σ'.mem = σ.mem ∧
      σ'.loc 7 = gsize S g ∧ σ'.loc 12 = ((16 * q : ℕ) : ℤ) ∧
      σ'.loc 8 = ((p * gsize S g - i * (16 * q) : ℕ) : ℤ) ∧ σ'.loc 9 = i ∧ i * (16 * q) ≤ p * gsize S g)
    (p * gsize S g / (16 * q)) 8 ?_ (by simp; omega) ?_ ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · exact ((((GBase.setv ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ 7 _ (by omega)).setv
        8 _ (by omega)).setv 12 _ (by omega)).setv 9 _ (by omega))
    all_goals simp [State.setv, h5]
  · rintro i σ' hi ⟨hB', h5', hm', h7', h12', h8', h9', hiQ⟩
    have hi1 : (i + 1) * (16 * q) ≤ p * gsize S g :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hR1Q
    have hiQ' : (i + 1) * (16 * q) = i * (16 * q) + 16 * q := by ring
    refine ⟨⟨trivial, trivial, by simp <;> omega, ?_⟩, ?_, ?_⟩
    · show |σ'.loc 8 + 1| ≤ lim.word
      rw [h8', abs_le]; omega
    · show σ'.loc 12 < σ'.loc 8 + 1
      rw [h8', h12']; omega
    refine setVB ((p * gsize S g - (i + 1) * (16 * q) : ℕ) : ℤ) ?_ ?_ (by simp) ?_
    · show σ'.loc 8 - σ'.loc 12 = _
      rw [h8', h12']; omega
    · refine ⟨trivial, trivial, ?_⟩
      show |σ'.loc 8 - σ'.loc 12| ≤ lim.word
      rw [h8', h12', abs_le]; omega
    refine setVL ((i + 1 : ℕ) : ℤ) (by simp [State.setv, h9'])
      (by simp [State.setv, h9', abs_le]; omega) (by simp) ?_
    refine ⟨(hB'.setv 8 _ (by omega)).setv 9 _ (by omega), ?_, ?_, ?_, ?_, ?_, ?_, hi1⟩ <;>
      simp [State.setv, h5', hm', h7', h12']
  · rintro σ' ⟨hB', h5', hm', h7', h12', h8', h9', hiQ⟩
    refine ⟨⟨trivial, trivial, by simp <;> omega, ?_⟩, ?_, ?_⟩
    · show |σ'.loc 8 + 1| ≤ lim.word
      rw [h8', abs_le]; omega
    · show ¬ σ'.loc 12 < σ'.loc 8 + 1
      rw [h8', h12']; omega
    have hIσ' : I2 n p q S mem j σ' := I2_same hI' hB' h5' hm'
    refine Ends.iteB (by simp <;> omega) (by simp <;> omega) (fun hc => ?_) (fun hc => ?_)
    · have hc' : p * gsize S g / (16 * q) = 0 := by
        have : σ'.loc 9 = 0 := hc
        rw [h9'] at this; exact_mod_cast this
      refine Ends.setB (by simp <;> omega) (by simp <;> omega) ?_
      refine Ends.mono (gT2b_spec n p q S mem hF' hX j g hgj hg _ hδ (le_max_left _ _) hδn _
        (I2_same hIσ' (hB'.setv 9 _ (by omega)) (by simp [State.setv, h5']) rfl)
        (by simp [State.setv, h7']) (by simp [State.setv, hc'])) ?_ (fun _ h => h)
      simp; omega
    · have hc' : p * gsize S g / (16 * q) ≠ 0 := by
        intro h0'; apply hc; show σ'.loc 9 = 0; rw [h9', h0']; rfl
      refine Ends.skipB ?_
      refine Ends.mono (gT2b_spec n p q S mem hF' hX j g hgj hg _ hδ (le_max_left _ _) hδn σ'
        hIσ' h7' (by rw [h9', max_eq_right (Nat.one_le_iff_ne_zero.2 hc')])) ?_ (fun _ h => h)
      simp; omega

theorem gB2_spec (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : GF lim n) (hin : GIn S mem)
    (hX : ((q * n + 16 * q + 4 * n + 10 : ℕ) : ℤ) ≤ lim.word) (hp : 0 < p) (hpq : p < q)
    (j : ℕ) (σ : State) (hj : j < n) (hI : I2 n p q S mem j σ) :
    Ends lim P d gB2 σ (28 * n + 85)
      (fun σ' => σ'.loc 5 = j ∧ I2 n p q S mem (j + 1) (σ'.setv 5 (j + 1))) := by
  have hF' := hF
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  have hI' := hI
  obtain ⟨hB, h5, hFr, hR, hD⟩ := hI
  obtain ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := hB
  obtain ⟨b4, b8, b9, b10, b11, b12, b13, b14, b15⟩ := vb_vals n
  have hin' := gin_frame S mem σ.mem hin hFr
  obtain ⟨r8, -, -, -, -⟩ := hin' ⟨j, hj⟩
  change σ.mem (vb n 8 + j) = _ at r8
  have hskip : ⟨j, hj⟩ ∉ groups S →
      σ.loc 5 = j ∧ I2 n p q S mem (j + 1) (σ.setv 5 (j + 1)) := by
    intro hng
    refine ⟨h5, GBase.setv ⟨h0, h3, h4, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ 5 _ (by omega),
      by simp [State.setv], hFr, hR, fun g' hg' hgr => ?_⟩
    have : (g' : ℕ) ≠ j := fun h => hng (by rw [show (⟨j, hj⟩ : Fin n) = g' from Fin.ext h.symm]; exact hgr)
    exact hD g' (by omega) hgr
  have hN16 : (v 16 +' v 5).val σ = ((vb n 8 + j : ℕ) : ℤ) := by simp [h16, h5]
  have hN20 : (v 20 +' v 5).val σ = ((vb n 12 + j : ℕ) : ℤ) := by simp [h20, h5]
  unfold gB2
  refine Ends.iteL ⟨safe_load σ _ _ hN16 (by simp [h16, h5, abs_le]; omega) (by omega),
    by simp <;> omega⟩ (by simp) (fun hc => ?_) (fun hc => Ends.skip' (hskip ?_))
  · rw [holds_load_eq σ _ _ _ hN16, r8] at hc
    have hnr : ¬ Rejected S ⟨j, hj⟩ := (bit_eq_zero _).1 (by simpa using hc)
    have hrep : σ.mem (vb n 12 + j) = ((rep S ⟨j, hj⟩ : ℕ) : ℤ) := (hR ⟨j, hj⟩ hj hnr).1
    refine Ends.iteL ⟨safe_load σ _ _ hN20 (by simp [h20, h5, abs_le]; omega) (by omega), trivial⟩
      (by simp) (fun hc2 => ?_) (fun hc2 => Ends.skip' (hskip ?_))
    · rw [holds_load_eq σ _ _ _ hN20, hrep] at hc2
      have hrr : rep S ⟨j, hj⟩ = ⟨j, hj⟩ := by
        apply Fin.ext; have : ((rep S ⟨j, hj⟩ : ℕ) : ℤ) = j := by simpa [h5] using hc2
        exact_mod_cast this
      have hg : (⟨j, hj⟩ : Fin n) ∈ groups S := (mem_groups S _).2 ⟨hnr, hrr⟩
      exact Ends.mono (gT2_spec n p q S mem hF' hX hp hpq j ⟨j, hj⟩ rfl hg σ hI') (by simp <;> omega)
        (fun _ h => h)
    · rw [holds_load_eq σ _ _ _ hN20, hrep] at hc2
      intro hg
      apply hc2
      rw [((mem_groups S _).1 hg).2]; simp [h5]
  · rw [holds_load_eq σ _ _ _ hN16, r8] at hc
    intro hg
    apply hc
    simp [bit, ((mem_groups S _).1 hg).1]

theorem gP2_spec (n p q : ℕ) (S : Setup n) (mem : ℕ → ℤ) (hF : GF lim n) (hin : GIn S mem)
    (hX : ((q * n + 16 * q + 4 * n + 10 : ℕ) : ℤ) ≤ lim.word) (hp : 0 < p) (hpq : p < q)
    (σ : State) (hB : GBase n p q σ) (hFr : Frame mem σ.mem (RG n)) (hR : RepOK S σ.mem n) :
    Ends lim P d gP2 σ (n * (28 * n + 93) + 6)
      (fun σ' => Frame mem σ'.mem (RG n) ∧ RepOK S σ'.mem n ∧ DelOK S p q σ'.mem n) := by
  have hF' := hF
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  unfold gP2
  refine Ends.forL' 0 n (28 * n + 85) (I2 n p q S mem) (by simp <;> omega) (by simp) (by omega)
    (by omega) ?_ ?_ (fun j σ' _ hj hI => gB2_spec n p q S mem hF' hin hX hp hpq j σ' hj hI)
    (by simp [forOv]; ring_nf; omega) ?_
  · exact ⟨hB.setv 5 _ (by omega), by simp [State.setv], hFr, hR,
      fun g hg => absurd hg (Nat.not_lt_zero _)⟩
  · rintro j σ' - - ⟨hB', h5, -, -⟩
    exact ⟨h5, trivial, by simp [hB'.1]⟩
  · rintro σ' ⟨-, -, hFr', hR', hD'⟩; exact ⟨hFr', hR', hD'⟩

theorem gP0_spec (n K b p q : ℕ) (mem : ℕ → ℤ) (hF : GF lim n) (h17 : (17 : ℤ) ≤ lim.word) :
    Ends lim P d gP0 ⟨frame (stdArgs n K b p q), mem⟩ 54
      (fun σ => GBase n p q σ ∧ σ.mem = mem) := by
  obtain ⟨hS, hW⟩ := hF
  have hWS : (0:ℤ) ≤ lim.space := by positivity
  obtain ⟨b4, b8, b9, b10, b11, b12, b13, b14, b15⟩ := vb_vals n
  unfold gP0
  refine setVB (vb n 4 : ℤ) (by simp [frame, stdArgs, b4]) (by simp [frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 8 : ℤ) (by simp [State.setv, frame, stdArgs, b8]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 9 : ℤ) (by simp [State.setv, frame, stdArgs, b9]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 10 : ℤ) (by simp [State.setv, frame, stdArgs, b10]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 11 : ℤ) (by simp [State.setv, frame, stdArgs, b11]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 12 : ℤ) (by simp [State.setv, frame, stdArgs, b12]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 13 : ℤ) (by simp [State.setv, frame, stdArgs, b13]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVB (vb n 14 : ℤ) (by simp [State.setv, frame, stdArgs, b14]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine setVL (vb n 15 : ℤ) (by simp [State.setv, frame, stdArgs, b15]) (by simp [State.setv, frame, stdArgs, abs_le]; omega) (by simp) ?_
  refine ⟨?_, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [State.setv, frame, stdArgs]

end GroupsProof2

theorem specGroups (P : Program) (hP : P[iGroups]? = some bodyGroups) : SpecGroups P := by
  refine ⟨bodyGroups, hP, ?_⟩
  intro lim d n K b p q S mem hOk hb hθ hSc hRej hAA hBB hAnc
  have hS : 3 + 29 * n ≤ lim.space := by
    have := hOk.hspace; simp only [tbl0, upB] at this; omega
  have hX0 : q * n + 16 * q + 4 * n + 10 ≤ 2 ^ 20 * (n + q + 2) ^ 4 := by
    have h1 : (n + q + 2) ^ 2 ≤ (n + q + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    nlinarith
  have hword := hOk.hword
  have hX : ((q * n + 16 * q + 4 * n + 10 : ℕ) : ℤ) ≤ lim.word := by
    have : ((q * n + 16 * q + 4 * n + 10 : ℕ) : ℤ) ≤ ((2 ^ 20 * (n + q + 2) ^ 4 + 4 * lim.space : ℕ) : ℤ) := by
      exact_mod_cast (by omega)
    linarith
  have hW : 4 * (lim.space : ℤ) + 1 ≤ lim.word := by
    push_cast at hword
    have : (1 : ℤ) ≤ 2 ^ 20 * ((n : ℤ) + q + 2) ^ 4 := by
      have h2 : (1 : ℤ) ≤ ((n : ℤ) + q + 2) ^ 4 := one_le_pow₀ (by omega)
      nlinarith
    linarith
  have hF : GF lim n := ⟨hS, hW⟩
  have hin : GIn S mem := fun u => ⟨hRej u, hAnc u, hSc u, hAA u, hBB u⟩
  have hTT : 54 + (n * (53 * n + 55) + 6) + (n * (28 * n + 93) + 6) ≤ 1000 * (n + 1) ^ 2 := by
    nlinarith
  have h17 : (17 : ℤ) ≤ lim.word := by
    have := hOk.hp; have := hOk.hpq
    have h2 : (2 : ℤ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
    push_cast at hX; nlinarith
  unfold bodyGroups
  refine Ends.seqB (T₁ := 54) (by omega) (Ends.mono (gP0_spec n K b p q mem hF h17) le_rfl
    (fun σ ⟨hB, hm⟩ => ?_))
  refine Ends.seqB (T₁ := n * (53 * n + 55) + 6) (by omega) (Ends.mono
    (gP1_spec n p q S mem hF hin σ hB hm) le_rfl (fun σ ⟨hB, hFr, hR⟩ => ?_))
  refine Ends.mono (gP2_spec n p q S mem hF hin hX hOk.hp hOk.hpq σ hB hFr hR) (by omega) ?_
  rintro σ ⟨hFr, hR, hD⟩
  exact ⟨fun w hw => (hR w w.isLt hw).1, fun w hw => (hR w w.isLt hw).2,
    fun g hg => (hD g g.isLt hg).1, fun g hg => (hD g g.isLt hg).2, hFr⟩

end IntervalMaxCutEPTAS.Impl.F3
end


