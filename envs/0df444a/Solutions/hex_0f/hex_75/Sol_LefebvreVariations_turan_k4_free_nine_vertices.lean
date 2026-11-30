-- Prove2me | solution 1 for LefebvreVariations.turan_k4_free_nine_vertices
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:19:59.728132+00:00
-- url     : https://prove2.me/submissions/b225c6cb-2a80-4420-8d8a-f00a12d0d989

import Mathlib

namespace Turan7

def tri7 : List (Finset (Fin 7)) := [
  {0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 1, 6}, {0, 2, 3}, {0, 2, 4},
  {0, 2, 5}, {0, 2, 6}, {0, 3, 4}, {0, 3, 5}, {0, 3, 6}, {0, 4, 5}, {0, 4, 6},
  {0, 5, 6}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 4}, {1, 3, 5},
  {1, 3, 6}, {1, 4, 5}, {1, 4, 6}, {1, 5, 6}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6},
  {2, 4, 5}, {2, 4, 6}, {2, 5, 6}, {3, 4, 5}, {3, 4, 6}, {3, 5, 6}, {4, 5, 6}]

def quad7 : List (Finset (Fin 7)) := [
  {0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 3, 5}, {0, 1, 3, 6},
  {0, 1, 4, 5}, {0, 1, 4, 6}, {0, 1, 5, 6}, {0, 2, 3, 4}, {0, 2, 3, 5}, {0, 2, 3, 6}, {0, 2, 4, 5},
  {0, 2, 4, 6}, {0, 2, 5, 6}, {0, 3, 4, 5}, {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 4, 5, 6}, {1, 2, 3, 4},
  {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 2, 5, 6}, {1, 3, 4, 5}, {1, 3, 4, 6},
  {1, 3, 5, 6}, {1, 4, 5, 6}, {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 6}]

def qt7 : List (List Nat) := [
  [0, 1, 5, 15], [0, 2, 6, 16], [0, 3, 7, 17], [0, 4, 8, 18], [1, 2, 9, 19], [1, 3, 10, 20], [1, 4, 11, 21],
  [2, 3, 12, 22], [2, 4, 13, 23], [3, 4, 14, 24], [5, 6, 9, 25], [5, 7, 10, 26], [5, 8, 11, 27], [6, 7, 12, 28],
  [6, 8, 13, 29], [7, 8, 14, 30], [9, 10, 12, 31], [9, 11, 13, 32], [10, 11, 14, 33], [12, 13, 14, 34], [15, 16, 19, 25],
  [15, 17, 20, 26], [15, 18, 21, 27], [16, 17, 22, 28], [16, 18, 23, 29], [17, 18, 24, 30], [19, 20, 22, 31], [19, 21, 23, 32],
  [20, 21, 24, 33], [22, 23, 24, 34], [25, 26, 28, 31], [25, 27, 29, 32], [26, 27, 30, 33], [28, 29, 30, 34], [31, 32, 33, 34]]

def qs7 : List (Nat × List Nat) := [
  (32803, [0, 1, 5, 15]), (65605, [0, 2, 6, 16]), (131209, [0, 3, 7, 17]), (262417, [0, 4, 8, 18]),
  (524806, [1, 2, 9, 19]), (1049610, [1, 3, 10, 20]), (2099218, [1, 4, 11, 21]), (4198412, [2, 3, 12, 22]),
  (8396820, [2, 4, 13, 23]), (16793624, [3, 4, 14, 24]), (33555040, [5, 6, 9, 25]), (67110048, [5, 7, 10, 26]),
  (134220064, [5, 8, 11, 27]), (268439744, [6, 7, 12, 28]), (536879424, [6, 8, 13, 29]), (1073758592, [7, 8, 14, 30]),
  (2147489280, [9, 10, 12, 31]), (4294978048, [9, 11, 13, 32]), (8589954048, [10, 11, 14, 33]), (17179897856, [12, 13, 14, 34]),
  (34177024, [15, 16, 19, 25]), (68321280, [15, 17, 20, 26]), (136609792, [15, 18, 21, 27]), (272826368, [16, 17, 22, 28]),
  (545587200, [16, 18, 23, 29]), (1090912256, [17, 18, 24, 30]), (2153250816, [19, 20, 22, 31]), (4305977344, [19, 21, 23, 32]),
  (8609857536, [20, 21, 24, 33]), (17209229312, [22, 23, 24, 34]), (2516582400, [25, 26, 28, 31]), (4999610368, [25, 27, 29, 32]),
  (9865003008, [26, 27, 30, 33]), (19058917376, [28, 29, 30, 34]), (32212254720, [31, 32, 33, 34])]

/-- `bit m i` is `Nat.testBit m i`, written with kernel-accelerated primitives. -/
def bit (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- Quads of `U` that do not contain triple `i`. -/
noncomputable def filt (i : Nat) (U : List (Nat × List Nat)) : List (Nat × List Nat) :=
  List.rec [] (fun q _ r => Bool.rec (q :: r) r (bit q.1 i)) U

noncomputable def len (U : List (Nat × List Nat)) : Nat := List.rec 0 (fun _ _ r => Nat.succ r) U

/-- Try each triple of `l` in order; `ex` marks triples already excluded. -/
noncomputable def branch (g : Nat → Nat → Bool) (l : List Nat) : Nat → Bool :=
  List.rec (fun _ => true)
    (fun i _ r ex => Bool.rec (Bool.rec false (r (Nat.lor ex (Nat.pow 2 i))) (g i ex))
      (r (Nat.lor ex (Nat.pow 2 i))) (bit ex i)) l

/-- `go b U ex = true`: the quads `U` cannot be covered by `b` triples outside `ex`. -/
noncomputable def go (b : Nat) : List (Nat × List Nat) → Nat → Bool :=
  Nat.rec (fun U _ => List.rec false (fun _ _ _ => true) U)
    (fun b g U ex => List.rec false
      (fun p _ _ => Bool.rec (branch (fun i ex => g (filt i U) ex) p.2 ex) true
        (Nat.blt (Nat.mul 4 (Nat.succ b)) (len U)))
      U) b

theorem bit_eq (m i : Nat) : bit m i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bit
  have h1 : Nat.land (Nat.shiftRight m i) 1 = m / 2 ^ i % 2 := by
    show (m >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [h1]
  cases h : decide (m / 2 ^ i % 2 = 1)
  · simp only [decide_eq_false_iff_not] at h
    exact Bool.eq_false_iff.mpr (fun e => h (Nat.eq_of_beq_eq_true e))
  · simp only [decide_eq_true_eq] at h
    rw [h]; rfl

theorem bit_or (ex i k : Nat) : bit (Nat.lor ex (Nat.pow 2 i)) k = (bit ex k || decide (i = k)) := by
  rw [bit_eq, bit_eq]
  show (ex ||| 2 ^ i).testBit k = _
  rw [Nat.testBit_or, Nat.testBit_two_pow]

theorem bit_zero (k : Nat) : bit 0 k = false := by
  rw [bit_eq, Nat.zero_testBit]

theorem filt_eq (i : Nat) (U : List (Nat × List Nat)) :
    filt i U = U.filter (fun q => !bit q.1 i) := by
  induction U with
  | nil => rfl
  | cons q U ih =>
    change @Bool.rec (fun _ => List (Nat × List Nat)) (q :: filt i U) (filt i U) (bit q.1 i) = _
    rw [List.filter_cons, ih]
    generalize bit q.1 i = c
    cases c <;> rfl

theorem len_eq (U : List (Nat × List Nat)) : len U = U.length := by
  induction U with
  | nil => rfl
  | cons q U ih => change Nat.succ (len U) = _; rw [ih]; rfl

theorem branch_cons (g : Nat → Nat → Bool) (i : Nat) (l : List Nat) (ex : Nat) :
    branch g (i :: l) ex = ((bit ex i || g i ex) && branch g l (Nat.lor ex (Nat.pow 2 i))) := by
  change @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false (branch g l (Nat.lor ex (Nat.pow 2 i))) (g i ex))
    (branch g l (Nat.lor ex (Nat.pow 2 i))) (bit ex i) = _
  generalize bit ex i = c
  generalize g i ex = d
  cases c <;> cases d <;> rfl

theorem go_succ_cons (b : Nat) (p : Nat × List Nat) (U : List (Nat × List Nat)) (ex : Nat) :
    go (b + 1) (p :: U) ex = (Nat.blt (4 * (b + 1)) (len (p :: U)) ||
      branch (fun i ex => go b (filt i (p :: U)) ex) p.2 ex) := by
  change @Bool.rec (fun _ => Bool) (branch (fun i ex => go b (filt i (p :: U)) ex) p.2 ex) true
    (Nat.blt (Nat.mul 4 (Nat.succ b)) (len (p :: U))) = _
  generalize Nat.blt (Nat.mul 4 (Nat.succ b)) (len (p :: U)) = c
  cases c <;> rfl

theorem branch_sound (g : Nat → Nat → Bool) (R : Finset Nat) (l : List Nat) :
    ∀ ex, branch g l ex = true → (∀ k ∈ R, bit ex k = false) → (∃ k ∈ l, k ∈ R) →
      ∃ i ∈ l, i ∈ R ∧ ∃ ex', g i ex' = true ∧ ∀ k ∈ R, bit ex' k = false := by
  induction l with
  | nil => intro ex _ _ h; simp at h
  | cons i l ih =>
    intro ex h hex hl
    rw [branch_cons, Bool.and_eq_true, Bool.or_eq_true] at h
    by_cases hi : i ∈ R
    · refine ⟨i, List.mem_cons_self .., hi, ex, ?_, hex⟩
      rcases h.1 with h1 | h1
      · rw [hex i hi] at h1; exact absurd h1 (by decide)
      · exact h1
    · obtain ⟨k, hk, hkR⟩ := hl
      have hki : k ≠ i := fun e => hi (e ▸ hkR)
      have hkl : k ∈ l := by
        rcases List.mem_cons.mp hk with e | e
        · exact absurd e hki
        · exact e
      obtain ⟨j, hj, hjR, ex', h1, h2⟩ := ih _ h.2 (fun k hk => by
        rw [bit_or, hex k hk]
        simp only [Bool.false_or, decide_eq_false_iff_not]
        exact fun e => hi (e ▸ hk)) ⟨k, hkl, hkR⟩
      exact ⟨j, List.mem_cons_of_mem _ hj, hjR, ex', h1, h2⟩

theorem qs_bits : ∀ q ∈ qs7, ∀ k ∈ q.2, bit q.1 k = true := by decide

theorem qs_lt : ∀ q ∈ qs7, ∀ k ∈ q.2, k < 35 := by decide

theorem qs_nodup : qs7.Nodup := by decide

theorem fiber (k : Nat) : (qs7.filter (fun q => decide (k ∈ q.2))).length ≤ 4 := by
  by_cases hk : k < 35
  · have : ∀ k < 35, (qs7.filter (fun q => decide (k ∈ q.2))).length ≤ 4 := by decide
    exact this k hk
  · rw [List.filter_eq_nil_iff.mpr]
    · simp
    · intro q hq h
      exact hk (qs_lt q hq k (of_decide_eq_true h))

theorem count (R : Finset Nat) (U : List (Nat × List Nat)) (hU : U.Sublist qs7)
    (hcov : ∀ q ∈ U, ∃ k ∈ q.2, k ∈ R) : U.length ≤ 4 * R.card := by
  rw [← List.toFinset_card_of_nodup (qs_nodup.sublist hU)]
  have hsub : U.toFinset ⊆ R.biUnion
      (fun k => (qs7.filter (fun q => decide (k ∈ q.2))).toFinset) := by
    intro q hq
    rw [List.mem_toFinset] at hq
    obtain ⟨k, hk, hkR⟩ := hcov q hq
    rw [Finset.mem_biUnion]
    exact ⟨k, hkR, by
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨hU.subset hq, decide_eq_true hk⟩⟩
  calc U.toFinset.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ R, (qs7.filter (fun q => decide (k ∈ q.2))).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ R, 4 := Finset.sum_le_sum (fun k _ => (List.toFinset_card_le _).trans (fiber k))
    _ = 4 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem go_sound : ∀ b (R : Finset Nat) U ex, go b U ex = true → U.Sublist qs7 →
    (∀ q ∈ U, ∃ k ∈ q.2, k ∈ R) → (∀ k ∈ R, bit ex k = false) → b + 1 ≤ R.card := by
  intro b
  induction b with
  | zero =>
    intro R U ex h _ hcov _
    cases U with
    | nil => exact (Bool.false_ne_true h).elim
    | cons p U =>
      obtain ⟨k, _, hkR⟩ := hcov p (List.mem_cons_self ..)
      exact Finset.card_pos.mpr ⟨k, hkR⟩
  | succ b ih =>
    intro R U ex h hU hcov hex
    cases U with
    | nil => exact (Bool.false_ne_true h).elim
    | cons p U =>
      rw [go_succ_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · have h1 := (Nat.blt_eq ▸ h : 4 * (b + 1) < len (p :: U))
        rw [len_eq] at h1
        have h2 := count R _ hU hcov
        omega
      · obtain ⟨i, hi, hiR, ex', hg, hex'⟩ := branch_sound _ R p.2 ex h hex
          (hcov p (List.mem_cons_self ..))
        have := ih (R.erase i) _ ex' hg
          (by rw [filt_eq]; exact (List.filter_sublist).trans hU)
          (by
            intro q hq
            rw [filt_eq, List.mem_filter] at hq
            obtain ⟨k, hk, hkR⟩ := hcov q hq.1
            refine ⟨k, hk, Finset.mem_erase.mpr ⟨fun e => ?_, hkR⟩⟩
            have := qs_bits q (hU.subset hq.1) k hk
            rw [e] at this
            simp [this] at hq)
          (fun k hk => hex' k (Finset.mem_of_mem_erase hk))
        rw [Finset.card_erase_of_mem hiR] at this
        omega

set_option maxRecDepth 100000 in
theorem go_11 : go 11 qs7 0 = true := by decide +kernel

theorem cover_bound (S : Finset Nat) (hcov : ∀ q ∈ qs7, ∃ k ∈ q.2, k ∈ S) : 12 ≤ S.card :=
  go_sound 11 S qs7 0 go_11 (List.Sublist.refl _) hcov (fun k _ => bit_zero k)

theorem quad_card : ∀ j < 35, (quad7.getD j ∅).card = 4 := by decide +kernel

theorem quad_tri : ∀ j < 35, ∀ t ∈ (quad7.getD j ∅).powersetCard 3,
    ∃ k ∈ (qs7.getD j (0, [])).2, tri7.getD k ∅ = t := by decide +kernel

theorem tri_all : (Finset.univ : Finset (Fin 7)).powersetCard 3 ⊆
    (Finset.range 35).image (fun i => tri7.getD i ∅) := by decide +kernel

end Turan7

theorem turan7 (H : Finset (Finset (Fin 7)))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hK4 : ¬∃ S : Finset (Fin 7), S.card = 4 ∧ S.powersetCard 3 ⊆ H) :
    H.card ≤ 23 := by
  set S := (Finset.range 35).filter (fun i => Turan7.tri7.getD i ∅ ∉ H) with hS
  have hcov : ∀ q ∈ Turan7.qs7, ∃ k ∈ q.2, k ∈ S := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hj' : j < 35 := hj
    have hnot : ¬ (Turan7.quad7.getD j ∅).powersetCard 3 ⊆ H :=
      fun h => hK4 ⟨_, Turan7.quad_card j hj', h⟩
    obtain ⟨t, ht, htH⟩ := Finset.not_subset.mp hnot
    obtain ⟨k, hk, hkt⟩ := Turan7.quad_tri j hj' t ht
    rw [List.getD_eq_getElem _ _ hj] at hk
    refine ⟨k, hk, ?_⟩
    rw [hS, Finset.mem_filter, Finset.mem_range, hkt]
    exact ⟨Turan7.qs_lt _ hq k hk, htH⟩
  have h12 := Turan7.cover_bound S hcov
  have hsub : H ⊆ ((Finset.range 35).filter (fun i => Turan7.tri7.getD i ∅ ∈ H)).image
      (fun i => Turan7.tri7.getD i ∅) := by
    intro e he
    have : e ∈ (Finset.univ : Finset (Fin 7)).powersetCard 3 := by simp [h3 e he]
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Turan7.tri_all this)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, rfl⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : ((Finset.range 35).filter (fun i => Turan7.tri7.getD i ∅ ∈ H)).card + S.card = 35 := by
    rw [hS]; exact (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range 35)
  omega

/-- Averaging step: a bound `m` on `n` points gives `(n + 1 - 3) |H| ≤ (n + 1) m` on `n + 1` points. -/
theorem turan_step {n : ℕ} (m : ℕ)
    (base : ∀ H : Finset (Finset (Fin n)), (∀ e ∈ H, e.card = 3) →
      (¬∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) → H.card ≤ m)
    (H : Finset (Finset (Fin (n + 1)))) (h3 : ∀ e ∈ H, e.card = 3)
    (hK4 : ¬∃ S : Finset (Fin (n + 1)), S.card = 4 ∧ S.powersetCard 3 ⊆ H) :
    (n + 1 - 3) * H.card ≤ (n + 1) * m := by
  have hloc : ∀ x : Fin (n + 1), (H.filter (fun e => x ∉ e)).card ≤ m := by
    intro x
    let emb : Fin n ↪ Fin (n + 1) := ⟨x.succAbove, Fin.succAbove_right_injective⟩
    set H' := (Finset.univ : Finset (Finset (Fin n))).filter (fun e => e.map emb ∈ H) with hH'
    have hsub : H.filter (fun e => x ∉ e) ⊆ H'.map (Finset.mapEmbedding emb).toEmbedding := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_map]
      refine ⟨Finset.univ.filter (fun y => x.succAbove y ∈ e), ?_, ?_⟩
      · have : (Finset.univ.filter (fun y => x.succAbove y ∈ e)).map emb = e := by
          ext z
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact hy
          · intro hz
            have hzx : z ≠ x := fun h => he.2 (h ▸ hz)
            obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hzx
            exact ⟨y, hz, rfl⟩
        rw [hH', Finset.mem_filter, this]
        exact ⟨Finset.mem_univ _, he.1⟩
      · ext z
        simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hz
          have hzx : z ≠ x := fun h => he.2 (h ▸ hz)
          obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hzx
          exact ⟨y, hz, rfl⟩
    have h3' : ∀ e ∈ H', e.card = 3 := by
      intro e he
      rw [hH', Finset.mem_filter] at he
      rw [← Finset.card_map emb]; exact h3 _ he.2
    have hK4' : ¬∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H' := by
      rintro ⟨S, hS, hSH⟩
      refine hK4 ⟨S.map emb, by rw [Finset.card_map]; exact hS, ?_⟩
      intro t ht
      rw [Finset.powersetCard_map, Finset.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      have := hSH ht'
      rw [hH', Finset.mem_filter] at this
      simpa using this.2
    calc (H.filter (fun e => x ∉ e)).card ≤ _ := Finset.card_le_card hsub
      _ = H'.card := Finset.card_map _
      _ ≤ m := base H' h3' hK4'
  have hsum : ∑ x : Fin (n + 1), (H.filter (fun e => x ∉ e)).card = (n + 1 - 3) * H.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ e ∈ H, (∑ x : Fin (n + 1), if x ∉ e then 1 else 0) = n + 1 - 3 := by
      intro e he
      rw [← Finset.card_filter, Finset.filter_not, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.card_sdiff_of_subset (Finset.subset_univ _), h3 e he,
        Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : ∑ x : Fin (n + 1), (H.filter (fun e => x ∉ e)).card ≤ (n + 1) * m := by
    have := Finset.sum_le_card_nsmul Finset.univ
      (fun x : Fin (n + 1) => (H.filter (fun e => x ∉ e)).card) m (fun x _ => hloc x)
    simpa using this
  omega

theorem turan8 (H : Finset (Finset (Fin 8)))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hK4 : ¬∃ S : Finset (Fin 8), S.card = 4 ∧ S.powersetCard 3 ⊆ H) :
    H.card ≤ 36 := by
  have := turan_step 23 turan7 H h3 hK4
  omega

theorem solution (H : Finset (Finset (Fin 9)))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hK4 : ¬∃ S : Finset (Fin 9), S.card = 4 ∧ S.powersetCard 3 ⊆ H) :
    H.card ≤ 54 := by
  have := turan_step 36 turan8 H h3 hK4
  omega
