-- Prove2me | solution 1 for RiskExposure.RingComplete.eq_I15_ring_received_distribution
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T15:09:57.121361+00:00
-- url     : https://prove2.me/submissions/0a4ee5b7-a3d1-47dd-964c-01660ef70774

import Definitions.hex_30.hex_92.Def_RiskExposure_RingComplete_Model

open Finset
open scoped Fin.NatCast
open RiskExposure.RingComplete

private theorem upstream_eq_sub {N : ℕ} [NeZero N] (i : Fin N) (k : ℕ) :
    upstream i k = i - (k : Fin N) := by
  apply Fin.ext
  rw [Fin.val_sub, Fin.val_natCast]
  change (i.val + N - k % N) % N = (N - k % N + i.val) % N
  have := Nat.mod_lt k (NeZero.pos N)
  congr 1
  omega

private theorem upstream_zero {N : ℕ} (i : Fin N) : upstream i 0 = i := by
  let : NeZero N := ⟨i.pos.ne'⟩
  rw [upstream_eq_sub, Nat.cast_zero, sub_zero]

private theorem upstream_step {N : ℕ} (i : Fin N) (k : ℕ) :
    upstream (upstream i 1) k = upstream i (k + 1) := by
  let : NeZero N := ⟨i.pos.ne'⟩
  simp only [upstream_eq_sub, Nat.cast_add, Nat.cast_one, sub_sub, add_comm (1 : Fin N)]

private theorem upstream_cycle {N : ℕ} (i : Fin N) : upstream i N = i := by
  apply Fin.ext
  change (i.val + N - N % N) % N = i.val
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem upstream_inj {N : ℕ} (i : Fin N) {a b : ℕ} (ha : a < N) (hb : b < N)
    (h : upstream i a = upstream i b) : a = b := by
  let : NeZero N := ⟨i.pos.ne'⟩
  simp only [upstream_eq_sub] at h
  have hc := congrArg Fin.val (sub_right_injective h)
  simpa only [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hc

private theorem runLength_spec {N : ℕ} (ω : Fin N → Bool) (j : Fin N)
    (h : ∃ k, ω (upstream j k) = true) :
    ω (upstream j (runLength ω j)) = true ∧
      ∀ k < runLength ω j, ω (upstream j k) = false := by
  classical
  simp only [runLength, dif_pos h]
  exact ⟨Nat.find_spec h, fun k hk => Bool.eq_false_of_not_eq_true (Nat.find_min h hk)⟩

private theorem runLength_eq_of_first {N : ℕ} (ω : Fin N → Bool) (j : Fin N) (l : ℕ)
    (hs : ω (upstream j l) = true)
    (hf : ∀ k < l, ω (upstream j k) = false) : runLength ω j = l := by
  have h : ∃ k, ω (upstream j k) = true := ⟨l, hs⟩
  obtain ⟨hs', _⟩ := runLength_spec ω j h
  have hle : runLength ω j ≤ l := by
    classical
    simpa only [runLength, dif_pos h] using Nat.find_min' h hs
  by_contra hne
  have hlt : runLength ω j < l := by omega
  simp [hf _ hlt] at hs'

private theorem upRun_eq_iff {N : ℕ} (ω : Fin N → Bool) (i : Fin N)
    (hi : ω i = true) (l : ℕ) : upRun ω i = l ↔
    ω (upstream i (l + 1)) = true ∧ ∀ k < l, ω (upstream i (k + 1)) = false := by
  have h : ∃ k, ω (upstream (upstream i 1) k) = true := by
    refine ⟨N - 1, ?_⟩
    rw [upstream_step, Nat.sub_add_cancel i.pos, upstream_cycle, hi]
  constructor
  · intro hl
    have hs := runLength_spec ω (upstream i 1) h
    change runLength ω (upstream i 1) = l at hl
    simpa only [hl, upstream_step] using hs
  · rintro ⟨hs, hf⟩
    exact runLength_eq_of_first ω (upstream i 1) l (by rwa [upstream_step])
      (fun k hk => by rw [upstream_step]; exact hf k hk)

private theorem ring_sum {N : ℕ} (hN : 2 ≤ N) (i : Fin N) (d : Fin N → ℝ) :
    ∑ j, thetaRing N i j * d j = d (upstream i 1) := by
  have hval : (upstream i 1).val = (i.val + N - 1) % N := by
    simp [upstream, Nat.mod_eq_of_lt (show 1 < N by omega)]
  calc
    _ = ∑ j : Fin N, if j = upstream i 1 then d j else 0 := by
      apply sum_congr rfl
      intro j _
      simp [thetaRing, ← hval, ← Fin.val_inj, apply_ite (· * d j)]
    _ = _ := by simp

private theorem ring_payment {N : ℕ} (hN : 2 ≤ N) (dbar v : ℝ) (hd : 0 < dbar)
    (hv : 0 < v) (ω : Fin N → Bool) (Z : Fin N → ℝ) (hZ : ∀ j, v + dbar ≤ Z j)
    (i : Fin N) (hi : ω i = true) : ∀ j,
    paymentEq (thetaRing N) dbar v ω Z j = max (dbar - (runLength ω j : ℝ) * v) 0 := by
  let d (j : Fin N) := max (dbar - (runLength ω j : ℝ) * v) 0
  have hb : ∀ j, 0 ≤ d j ∧ d j ≤ dbar := by
    intro j
    exact ⟨le_max_right .., max_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hv.le)) hd.le⟩
  have hex (j : Fin N) : ∃ k, ω (upstream j k) = true := by
    have hinj : Function.Injective (fun k : Fin N => upstream j k.val) :=
      fun a b h => Fin.ext (upstream_inj j a.isLt b.isLt h)
    obtain ⟨k, hk⟩ := Finite.surjective_of_injective hinj i
    change upstream j k.val = i at hk
    exact ⟨k.val, by rwa [hk]⟩
  have hzero (j : Fin N) (hj : ω j = true) : runLength ω j = 0 :=
    runLength_eq_of_first ω j 0 (by rwa [upstream_zero]) (by omega)
  have hsucc (j : Fin N) (hj : ω j = false) :
      runLength ω j = runLength ω (upstream j 1) + 1 := by
    obtain ⟨hs, hf⟩ := runLength_spec ω (upstream j 1) (hex (upstream j 1))
    apply runLength_eq_of_first ω j _ (by rwa [← upstream_step])
    intro k hk
    cases k with
    | zero => rwa [upstream_zero]
    | succ k => rw [← upstream_step]; exact hf k (by omega)
  have hclear : IsPaymentEq (thetaRing N) dbar v ω Z d := by
    intro j
    rw [clear, ring_sum hN]
    cases hj : ω j with
    | false =>
        simp only [cash, hj, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [min_eq_left (by linarith [(hb (upstream j 1)).2])]
        dsimp only [d]
        rw [hsucc j hj, Nat.cast_add, Nat.cast_one, ← max_sub_sub_right, max_assoc,
          max_eq_right (by linarith : (0 : ℝ) - v ≤ 0)]
        congr 1
        ring
    | true =>
        have hcap : dbar ≤ d (upstream j 1) + Z j - v := by
          linarith [(hb (upstream j 1)).1, hZ j]
        simp [d, hzero j hj, cash, hj, min_eq_right hcap, max_eq_left hd.le]
  have hunique (p : Fin N → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ dbar)
      (he : IsPaymentEq (thetaRing N) dbar v ω Z p) : p = d := by
    funext j
    generalize hlen : runLength ω j = n
    induction n using Nat.strong_induction_on generalizing j with
    | h n ih =>
      have hpay := he j
      rw [clear, ring_sum hN] at hpay
      cases hj : ω j with
      | false =>
          have hlt : runLength ω (upstream j 1) < n := by linarith [hsucc j hj]
          rw [ih _ hlt _ rfl] at hpay
          rw [hpay, hclear j, clear, ring_sum hN]
      | true =>
          have hcap : dbar ≤ p (upstream j 1) + Z j - v := by
            linarith [(hp (upstream j 1)).1, hZ j]
          simpa [d, hzero j hj, cash, hj, min_eq_right hcap, max_eq_left hd.le] using hpay
  have hset : {p : Fin N → ℝ | (∀ j, 0 ≤ p j ∧ p j ≤ dbar) ∧
      IsPaymentEq (thetaRing N) dbar v ω Z p} = {d} := by
    ext p
    exact ⟨fun h => Set.mem_singleton_iff.mpr (hunique p h.1 h.2),
      fun h => (Set.mem_singleton_iff.mp h).symm ▸ ⟨hb, hclear⟩⟩
  intro j
  rw [paymentEq, hset, csSup_singleton]

private theorem card_outcomes {N : ℕ} (ω : Fin N → Bool) :
    (univ.filter (fun j => ω j = true)).card + (univ.filter (fun j => ω j = false)).card = N := by
  have h : univ.filter (fun j => ω j = false) =
      (univ : Finset (Fin N)) \ univ.filter (fun j => ω j = true) := by
    ext j
    cases hj : ω j <;> simp [hj]
  rw [h, Nat.add_comm, card_sdiff_add_card_eq_card (subset_univ _)]
  simp

private theorem ring_count {N : ℕ} (i : Fin N) (l m : ℕ) (hlm : l ≤ m) (hm : m + 2 ≤ N) :
    (univ.filter (fun ω : Fin N → Bool =>
      ω i = true ∧ (univ.filter (fun k => ω k = false)).card = m ∧ upRun ω i = l)).card =
      (N - 2 - l).choose (N - 2 - m) := by
  classical
  let stop := upstream i (l + 1)
  let runSites := (range (l + 2)).image (upstream i)
  let free := univ \ runSites
  let fixed : Finset (Fin N) := {i, stop}
  have hstop : i ≠ stop := by
    intro h
    have he : upstream i 0 = upstream i (l + 1) := (upstream_zero i).trans h
    have := upstream_inj i (by omega) (by omega) he
    omega
  have hfixed : fixed ⊆ runSites := by
    intro j hj
    simp only [fixed, mem_insert, mem_singleton] at hj
    rcases hj with hj | hj <;> subst j
    · exact mem_image.mpr ⟨0, mem_range.mpr (by omega), upstream_zero i⟩
    · exact mem_image.mpr ⟨l + 1, mem_range.mpr (by omega), rfl⟩
  have hfixedCard : fixed.card = 2 := by simp [fixed, hstop]
  have hfreeCard : free.card = N - 2 - l := by
    have hprefix : runSites.card = l + 2 := by
      unfold runSites
      rw [card_image_of_injOn]
      · simp
      · intro a ha b hb hab
        exact upstream_inj i (by have := mem_range.mp ha; omega)
          (by have := mem_range.mp hb; omega) hab
    dsimp only [free]
    rw [card_sdiff_of_subset (subset_univ _), hprefix, card_univ, Fintype.card_fin]
    omega
  have hdisj (t : Finset (Fin N)) (ht : t ⊆ free) : Disjoint fixed t := by
    refine disjoint_left.mpr (fun j hj hjt => ?_)
    exact (mem_sdiff.mp (ht hjt)).2 (hfixed hj)
  have hprefix_success (ω : Fin N → Bool) (hi : ω i = true) (hl : upRun ω i = l)
      (j : Fin N) (hj : j ∈ runSites) : ω j = true ↔ j ∈ fixed := by
    obtain ⟨hs, hf⟩ := (upRun_eq_iff ω i hi l).mp hl
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have hk' := mem_range.mp hk
    by_cases hk0 : k = 0
    · simp [hk0, upstream_zero, hi, fixed]
    by_cases hkl : k = l + 1
    · simp [hkl, hs, fixed, stop]
    have hfailed : ω (upstream i k) = false := by
      simpa [Nat.sub_add_cancel (show 1 ≤ k by omega)] using hf (k - 1) (by omega)
    have hneq_i : upstream i k ≠ i := by
      intro he
      rw [he, hi] at hfailed
      contradiction
    have hneq_stop : upstream i k ≠ stop := by
      intro he
      change upstream i k = upstream i (l + 1) at he
      rw [he, hs] at hfailed
      contradiction
    simp [hfailed, fixed, hneq_i, hneq_stop]
  let success (ω : Fin N → Bool) := univ.filter (fun j => ω j = true)
  let select (ω : Fin N → Bool) := success ω ∩ free
  let restore (t : Finset (Fin N)) (j : Fin N) := decide (j ∈ fixed ∪ t)
  have hrestore (t : Finset (Fin N)) : success (restore t) = fixed ∪ t := by
    ext j
    simp [success, restore]
  have hsplit (ω : Fin N → Bool) (hi : ω i = true) (hl : upRun ω i = l) :
      success ω = fixed ∪ select ω := by
    ext j
    by_cases hj : j ∈ runSites
    · simpa [success, select, free, hj] using hprefix_success ω hi hl j hj
    · have hj' : j ∉ fixed := fun hh => hj (hfixed hh)
      simp [success, select, free, hj, hj']
  have hselect (ω : Fin N → Bool) : select ω ⊆ free := inter_subset_right
  rw [← hfreeCard, ← card_powersetCard]
  refine card_bij' (fun ω _ => select ω) (fun t _ => restore t) ?_ ?_ ?_ ?_
  · intro ω hω
    obtain ⟨hi, hm', hl⟩ := mem_filter.mp hω |>.2
    have hc := card_outcomes ω
    change (success ω).card + _ = N at hc
    rw [hsplit ω hi hl, card_union_of_disjoint (hdisj _ (hselect ω)), hfixedCard, hm'] at hc
    exact mem_powersetCard.mpr ⟨hselect ω, by omega⟩
  · intro t ht
    obtain ⟨htsub, htcard⟩ := mem_powersetCard.mp ht
    have hi : restore t i = true := by simp [restore, fixed]
    have hs : restore t stop = true := by simp [restore, fixed]
    have hf (k : ℕ) (hk : k < l) : restore t (upstream i (k + 1)) = false := by
      have nei : upstream i (k + 1) ≠ i := by
        intro he
        have he' := he.trans (upstream_zero i).symm
        have := upstream_inj i (by omega) i.pos he'
        omega
      have nes : upstream i (k + 1) ≠ stop := by
        intro he
        have := upstream_inj i (by omega) (by omega) he
        omega
      have hnot : upstream i (k + 1) ∉ t := by
        intro hj
        exact (mem_sdiff.mp (htsub hj)).2 (mem_image.mpr ⟨_, mem_range.mpr (by omega), rfl⟩)
      simp [restore, fixed, nei, nes, hnot]
    have hc := card_outcomes (restore t)
    change (success (restore t)).card + _ = N at hc
    rw [hrestore, card_union_of_disjoint (hdisj t htsub), hfixedCard, htcard] at hc
    exact mem_filter.mpr ⟨mem_univ _, hi, by omega, (upRun_eq_iff _ i hi l).mpr ⟨hs, hf⟩⟩
  · intro ω hω
    obtain ⟨hi, _, hl⟩ := mem_filter.mp hω |>.2
    funext j
    have hj := congrArg (fun s : Finset (Fin N) => j ∈ s) (hsplit ω hi hl)
    change (j ∈ success ω) = (j ∈ fixed ∪ select ω) at hj
    simp only [success, mem_filter, mem_univ, true_and] at hj
    change decide (j ∈ fixed ∪ select ω) = ω j
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact Iff.of_eq hj.symm
  · intro t ht
    have ht' := (mem_powersetCard.mp ht).1
    ext j
    simp only [select, hrestore, mem_inter, mem_union]
    exact ⟨fun ⟨h, hf⟩ => h.resolve_left (fun hj => (mem_sdiff.mp hf).2 (hfixed hj)),
      fun hj => ⟨Or.inr hj, ht' hj⟩⟩

private theorem ring_all_others_fail {N : ℕ} (i : Fin N) (ω : Fin N → Bool)
    (hi : ω i = true) (hm : (univ.filter (fun j => ω j = false)).card = N - 1) :
    upRun ω i = N - 1 := by
  have hc := card_outcomes ω
  rw [hm] at hc
  have hone : (univ.filter (fun j => ω j = true)).card = 1 := by have := i.pos; omega
  have hsingle : univ.filter (fun j => ω j = true) = {i} := by
    symm
    apply eq_of_subset_of_card_le
    · intro j hj
      rw [mem_singleton.mp hj]
      simp [hi]
    · simp [hone]
  apply (upRun_eq_iff ω i hi (N - 1)).mpr
  refine ⟨by simpa [Nat.sub_add_cancel i.pos, upstream_cycle] using hi, fun k hk => ?_⟩
  apply Bool.eq_false_of_not_eq_true
  intro htrue
  have hmem : upstream i (k + 1) ∈ univ.filter (fun j => ω j = true) := by simp [htrue]
  rw [hsingle, mem_singleton] at hmem
  have := upstream_inj i (by omega) i.pos (hmem.trans (upstream_zero i).symm)
  omega

set_option linter.unusedVariables false in
theorem solution (N : ℕ) (hN : 2 ≤ N) (dbar v : ℝ) (hdbar : 0 < dbar)
    (hv : 0 < v) (Zlo Zhi : ℝ) (hZ : Zlo ≤ Zhi) (hnd : v + dbar ≤ Zlo)
    (Z : Fin N → ℝ) (hZbox : ∀ j, Z j ∈ Set.Icc Zlo Zhi) (i : Fin N) :
    (∀ l m : ℕ, l ≤ m → m + 2 ≤ N →
      (Finset.univ.filter (fun ω : Fin N → Bool =>
          ω i = true ∧ (Finset.univ.filter (fun k => ω k = false)).card = m ∧
            upRun ω i = l)).card = (N - 2 - l).choose (N - 2 - m)) ∧
    (∀ ω : Fin N → Bool, ω i = true →
      ∑ j, thetaRing N i j * paymentEq (thetaRing N) dbar v ω Z j =
        max (dbar - (upRun ω i : ℝ) * v) 0) ∧
    (∀ ω : Fin N → Bool, ω i = true →
      (Finset.univ.filter (fun k => ω k = false)).card = N - 1 → upRun ω i = N - 1) := by
  refine ⟨ring_count i, ?_, ring_all_others_fail i⟩
  intro ω hi
  rw [ring_sum hN]
  exact ring_payment hN dbar v hdbar hv ω Z (fun j => hnd.trans (hZbox j).1) i hi _
