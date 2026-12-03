-- Prove2me | solution 1 for RevisitXor.lemma_6_increments
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T22:01:50.657854+00:00
-- url     : https://prove2.me/submissions/c3bd55ee-15c2-4812-a09e-e952bf49b45c

import Mathlib
import Definitions.hex_e8.hex_06.Def_RevisitXor_Wi

open RevisitXor Classical

lemma rx3_vtx_card {α : Type*} [Fintype α] [DecidableEq α] (e : Sym2 α) (he : ¬ e.IsDiag) :
    (Finset.univ.filter (fun v => v ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
  have hab : a ≠ b := by simpa using he
  have : Finset.univ.filter (fun v => v ∈ s(a, b)) = {a, b} := by ext v; simp
  rw [this, Finset.card_pair hab]

lemma rx3_valid {m : ℕ} {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ validSeqs m) :
    (∀ j, ¬ (xs j).IsDiag) ∧ ∀ j k, j ≠ k → ∀ v, v ∈ xs j → v ∉ xs k := by
  simpa [validSeqs, IsEdgeSeq] using hxs

lemma rx3_union_card {m : ℕ} {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ validSeqs m)
    (J : Finset (Fin (2 ^ m / 2))) :
    (J.biUnion (fun j => Finset.univ.filter (fun v => v ∈ xs j))).card = 2 * J.card := by
  obtain ⟨hd, hdisj⟩ := rx3_valid hxs
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun j _ => rx3_vtx_card (xs j) (hd j)), Finset.sum_const,
      smul_eq_mul, mul_comm]
  · intro j _ k _ hjk
    simp only [Function.onFun]; rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    exact hdisj j k hjk v hv hv'

lemma rx3_cover {m : ℕ} (hm : 1 ≤ m) {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)}
    (hxs : xs ∈ validSeqs m) (v : Cube m) : ∃ j, v ∈ xs j := by
  have hc := rx3_union_card hxs Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hc
  have h2 : 2 * (2 ^ m / 2) = Fintype.card (Cube m) := by
    rw [Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))]; simp
  rw [h2] at hc
  have := Finset.eq_univ_of_card _ hc
  have hv : v ∈ Finset.univ.biUnion (fun j => Finset.univ.filter (fun v => v ∈ xs j)) := by
    rw [this]; exact Finset.mem_univ _
  simpa using hv

lemma rx3_remaining_card {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hys : ys ∈ validSeqs m)
    (i : ℕ) (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) :
    (remaining ys i).card = 2 ^ m - 2 * (i - 1) := by
  set J := Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j.val + 1 < i)
  have hJ : J.card = i - 1 := by
    have : J = Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j < i - 1) := by
      ext j; simp [J]; omega
    rw [this, Fin.card_filter_val_lt]; omega
  have hR : remaining ys i =
      Finset.univ \ J.biUnion (fun j => Finset.univ.filter (fun v => v ∈ ys j)) := by
    ext v; simp [remaining, J]
  rw [hR, Finset.card_univ_sdiff, rx3_union_card hys, hJ]; simp

lemma rx3_map_fix {α : Type*} (σ : Equiv.Perm α) (e : Sym2 α) (h : ∀ v ∈ e, σ v = v) :
    e.map σ = e := by
  induction e using Sym2.ind with
  | _ a b => simp [h a (Sym2.mem_mk_left a b), h b (Sym2.mem_mk_right a b)]

lemma rx3_mapC {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ} {e : Sym2 (Cube m)}
    {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (σ : Equiv.Perm (Cube m))
    (hσ : ∀ j : Fin (2 ^ m / 2), j.val + 1 < i → ∀ v ∈ ys j, σ v = v)
    (hxs : xs ∈ completions ys i e) :
    (fun j => (xs j).map σ) ∈ completions ys i (e.map σ) := by
  simp only [completions, Finset.mem_filter] at hxs ⊢
  obtain ⟨hv, hpre, hmid⟩ := hxs
  obtain ⟨hd, hdisj⟩ := rx3_valid hv
  refine ⟨?_, fun j hj => ?_, fun j hj => by rw [hmid j hj]⟩
  · simp only [validSeqs, IsEdgeSeq, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun j => by rw [Sym2.isDiag_map σ.injective]; exact hd j, ?_⟩
    intro j k hjk v hvj hvk
    rw [Sym2.mem_map] at hvj hvk
    obtain ⟨u, hu, rfl⟩ := hvj
    obtain ⟨u', hu', hu'e⟩ := hvk
    rw [σ.injective hu'e] at hu'
    exact hdisj j k hjk u hu hu'
  · rw [hpre j hj]; exact rx3_map_fix σ _ (hσ j hj)

lemma rx3_count2 {α : Type*} [DecidableEq α] (S : Finset α) {c d : α} (hcd : c ≠ d)
    (hc : c ∈ S) (hd : d ∈ S) (X : ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, (if s(c, d) = s(a, b) then X else 0) = 2 * X := by
  have : ∀ a b, (if s(c, d) = s(a, b) then X else 0) =
      (if a = c then (if b = d then X else 0) else 0) +
        (if a = d then (if b = c then X else 0) else 0) := by
    intro a b
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> by_cases h3 : a = d <;>
      by_cases h4 : b = c <;> subst_vars <;> simp_all <;> tauto
  simp only [this, Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq', hc, hd]; ring

lemma rx3_wdiag {m : ℕ} (h : Cube m × Cube m → ZMod 2) (a : Cube m) : wEdge h s(a, a) = 0 := by
  simp [wEdge]

lemma rx3_pairs {m : ℕ} (h : Cube m × Cube m → ZMod 2) (R : Finset (Cube m)) :
    ∑ p ∈ pairsIn R, wEdge h p = (1 / 2) * ∑ a ∈ R, ∑ b ∈ R, wEdge h s(a, b) := by
  have h1 : ∀ a ∈ R, ∀ b ∈ R, wEdge h s(a, b) =
      ∑ p ∈ pairsIn R, (if p = s(a, b) then wEdge h p else 0) := by
    intro a ha b hb
    rw [Finset.sum_ite_eq']
    by_cases hab : a = b
    · subst hab; simp [rx3_wdiag]
    · rw [if_pos]; simp [pairsIn, hab, ha, hb]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => h1 a ha b hb))]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := R) (t := pairsIn R)]
  rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun p hp => ?_).symm
  simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hnd, hmem⟩ := hp
  induction p using Sym2.ind with
  | _ c d =>
  have hcd : c ≠ d := by simpa using hnd
  rw [Finset.sum_comm, rx3_count2 R hcd (hmem c (Sym2.mem_mk_left _ _)) (hmem d (Sym2.mem_mk_right _ _))]
  ring

lemma rx3_ie {α : Type*} [DecidableEq α] (f : α → α → ℝ) (hsym : ∀ a b, f a b = f b a)
    (hdiag : ∀ a, f a a = 0) (R : Finset α) {U V : α} (hU : U ∈ R) (hV : V ∈ R) (hUV : U ≠ V) :
    ∑ a ∈ (R.erase U).erase V, ∑ b ∈ (R.erase U).erase V, f a b =
      ∑ a ∈ R, ∑ b ∈ R, f a b - 2 * ∑ y ∈ R, f U y - 2 * ∑ y ∈ R, f V y + 2 * f U V := by
  have hV' : V ∈ R.erase U := Finset.mem_erase.mpr ⟨hUV.symm, hV⟩
  have split : ∀ g : α → ℝ, ∑ a ∈ R, g a = g U + g V + ∑ a ∈ (R.erase U).erase V, g a := by
    intro g
    rw [← Finset.add_sum_erase _ _ hU, ← Finset.add_sum_erase _ _ hV']; ring
  have e1 := split (fun a => ∑ b ∈ R, f a b)
  have e2 : ∀ a, ∑ b ∈ R, f a b = f a U + f a V + ∑ b ∈ (R.erase U).erase V, f a b :=
    fun a => split (fun b => f a b)
  have e3 := split (fun a => f a U)
  have e4 := split (fun a => f a V)
  have e7 : ∑ a ∈ (R.erase U).erase V, ∑ b ∈ R, f a b = ∑ a ∈ (R.erase U).erase V, f a U +
      ∑ a ∈ (R.erase U).erase V, f a V +
      ∑ a ∈ (R.erase U).erase V, ∑ b ∈ (R.erase U).erase V, f a b := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => e2 a
  have s1 : ∑ a ∈ R, f a U = ∑ y ∈ R, f U y := Finset.sum_congr rfl fun a _ => hsym a U
  have s2 : ∑ a ∈ R, f a V = ∑ y ∈ R, f V y := Finset.sum_congr rfl fun a _ => hsym a V
  have e5 := e2 U
  have e6 := e2 V
  simp only [hdiag] at e3 e4 e5 e6
  rw [hsym V U] at e3 e6
  linarith

def rx3Q {m : ℕ} (i : ℕ) (xs : Fin (2 ^ m / 2) → Sym2 (Cube m)) (a b : Cube m) : Prop :=
  ∃ j : Fin (2 ^ m / 2), i < j.val + 1 ∧ xs j = s(a, b)

lemma rx3_compl {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ} {e : Sym2 (Cube m)}
    {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ completions ys i e) :
    xs ∈ validSeqs m ∧ (∀ j : Fin (2 ^ m / 2), j.val + 1 < i → xs j = ys j) ∧
      ∀ j : Fin (2 ^ m / 2), j.val + 1 = i → xs j = e := by
  simpa [completions] using hxs

lemma rx3_not_rem {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ}
    (j : Fin (2 ^ m / 2)) (hj : j.val + 1 < i) (v : Cube m) (hv : v ∈ ys j) :
    v ∉ remaining ys i := by
  simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
  exact ⟨j, hj, not_not.mpr hv⟩

lemma rx3_tailmem {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ} (hi : 1 ≤ i)
    (hiM : i ≤ 2 ^ m / 2) {U V : Cube m}
    {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ completions ys i s(U, V))
    (j : Fin (2 ^ m / 2)) (hj : i < j.val + 1) (v : Cube m) (hv : v ∈ xs j) :
    v ∈ ((remaining ys i).erase U).erase V := by
  obtain ⟨hval, hpre, hmid⟩ := rx3_compl hxs
  obtain ⟨-, hdisj⟩ := rx3_valid hval
  set i0 : Fin (2 ^ m / 2) := ⟨i - 1, by omega⟩
  have hi0 : xs i0 = s(U, V) := hmid i0 (by simp [i0]; omega)
  have hne : j ≠ i0 := by intro h; rw [h] at hj; simp [i0] at hj; omega
  have hvU : v ∉ xs i0 := hdisj j i0 hne v hv
  rw [hi0] at hvU
  simp only [Sym2.mem_iff, not_or] at hvU
  simp only [Finset.mem_erase, remaining, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hvU.2, hvU.1, fun k hk hvk => ?_⟩
  have hjk : j ≠ k := by intro h; rw [h] at hj; omega
  exact hdisj j k hjk v hv (by rw [hpre k hk]; exact hvk)

lemma rx3_partner {m : ℕ} (hm : 1 ≤ m) {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ}
    (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) {U V : Cube m}
    {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ completions ys i s(U, V))
    {a : Cube m} (ha : a ∈ ((remaining ys i).erase U).erase V) :
    (((((remaining ys i).erase U).erase V).erase a).filter (rx3Q i xs a)).card = 1 := by
  obtain ⟨hval, hpre, hmid⟩ := rx3_compl hxs
  obtain ⟨hd, hdisj⟩ := rx3_valid hval
  rw [Finset.card_eq_one]
  obtain ⟨j, hj⟩ := rx3_cover hm hval a
  have haR := ha
  simp only [Finset.mem_erase] at haR
  obtain ⟨haV, haU, haR⟩ := haR
  have hjt : i < j.val + 1 := by
    rcases lt_trichotomy (j.val + 1) i with h | h | h
    · exact absurd haR (rx3_not_rem j h a (by rw [← hpre j h]; exact hj))
    · rw [hmid j h] at hj; simp at hj; tauto
    · exact h
  obtain ⟨b, hb⟩ := (Sym2.mem_iff_exists).mp hj
  refine ⟨b, ?_⟩
  ext b'
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, k, hk, hkb⟩
    have hak : a ∈ xs k := by rw [hkb]; exact Sym2.mem_mk_left _ _
    have hjk : j = k := by
      by_contra hne; exact hdisj j k hne a hj hak
    subst hjk
    rw [hb] at hkb
    exact (Sym2.congr_right.mp hkb).symm
  · intro hb'
    rw [hb']
    have hbm : b ∈ xs j := by rw [hb]; exact Sym2.mem_mk_right _ _
    have hbR := rx3_tailmem hi hiM hxs j hjt b hbm
    have hab : b ≠ a := by
      intro h; subst h; exact hd j (by rw [hb]; simp)
    simp only [Finset.mem_erase] at hbR
    exact ⟨⟨hab, hbR⟩, j, hjt, hb⟩

lemma rx3_Nle {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ} {U V : Cube m}
    {a b c : Cube m} (hb : b ∈ ((remaining ys i).erase U).erase V)
    (hc : c ∈ ((remaining ys i).erase U).erase V) (hab : a ≠ b) (hac : a ≠ c) :
    ((completions ys i s(U, V)).filter (fun xs => rx3Q i xs a b)).card ≤
      ((completions ys i s(U, V)).filter (fun xs => rx3Q i xs a c)).card := by
  set σ := Equiv.swap b c
  simp only [Finset.mem_erase] at hb hc
  obtain ⟨hbV, hbU, hbR⟩ := hb
  obtain ⟨hcV, hcU, hcR⟩ := hc
  have hσpre : ∀ j : Fin (2 ^ m / 2), j.val + 1 < i → ∀ v ∈ ys j, σ v = v := by
    intro j hj v hv
    have := rx3_not_rem j hj v hv
    exact Equiv.swap_apply_of_ne_of_ne (fun h => this (h ▸ hbR)) (fun h => this (h ▸ hcR))
  have hσe : s(U, V).map σ = s(U, V) := by
    simp [σ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbU) (Ne.symm hcU),
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hbV) (Ne.symm hcV)]
  refine Finset.card_le_card_of_injOn (fun xs j => (xs j).map σ) ?_ ?_
  · intro xs hxs
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hxs ⊢
    obtain ⟨hxC, j, hj, hjab⟩ := hxs
    refine ⟨hσe ▸ rx3_mapC σ hσpre hxC, j, hj, ?_⟩
    simp [hjab, σ, Equiv.swap_apply_of_ne_of_ne hab hac]
  · intro xs _ xs' _ hx
    funext j
    have := congrFun hx j
    simp only at this
    have h2 := congrArg (Sym2.map σ) this
    simpa [Sym2.map_map, σ, Function.comp_def, Sym2.map_id'] using h2

lemma rx3_N {m : ℕ} (hm : 1 ≤ m) {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} {i : ℕ}
    (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) {U V : Cube m}
    {a b : Cube m} (ha : a ∈ ((remaining ys i).erase U).erase V)
    (hb : b ∈ ((remaining ys i).erase U).erase V) (hab : a ≠ b) :
    (((completions ys i s(U, V)).filter (fun xs => rx3Q i xs a b)).card : ℝ) *
      ((((remaining ys i).erase U).erase V).card - 1 : ℝ) = (completions ys i s(U, V)).card := by
  set R' := ((remaining ys i).erase U).erase V
  set C := completions ys i s(U, V)
  have hsum : ∑ b' ∈ R'.erase a, (C.filter (fun xs => rx3Q i xs a b')).card = C.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun xs hxs => ?_
    rw [← Finset.card_filter]
    exact rx3_partner hm hi hiM hxs ha
  have hconst : ∀ b' ∈ R'.erase a, (C.filter (fun xs => rx3Q i xs a b')).card =
      (C.filter (fun xs => rx3Q i xs a b)).card := by
    intro b' hb'
    obtain ⟨hab', hb'R⟩ := Finset.mem_erase.mp hb'
    exact le_antisymm (rx3_Nle hb'R hb (Ne.symm hab') hab) (rx3_Nle hb hb'R hab (Ne.symm hab'))
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem ha] at hsum
  have h1 : 1 ≤ R'.card := Finset.card_pos.mpr ⟨a, ha⟩
  rw [← hsum]; push_cast [h1]; ring

lemma rx3_count2' {α : Type*} [DecidableEq α] (S : Finset α) (e : Sym2 α) (hnd : ¬ e.IsDiag)
    (hmem : ∀ v ∈ e, v ∈ S) (X : ℝ) :
    ∑ a ∈ S, ∑ b ∈ S, (if e = s(a, b) then X else 0) = 2 * X := by
  induction e using Sym2.ind with
  | _ c d =>
  exact rx3_count2 S (by simpa using hnd) (hmem c (Sym2.mem_mk_left _ _))
    (hmem d (Sym2.mem_mk_right _ _)) X

lemma rx3_tail {m : ℕ} (h : Cube m × Cube m → ZMod 2) {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)}
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) {U V : Cube m}
    {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ completions ys i s(U, V)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => i < j.val + 1), wEdge h (xs j) =
      (1 / 2) * ∑ a ∈ ((remaining ys i).erase U).erase V, ∑ b ∈ ((remaining ys i).erase U).erase V,
        (if rx3Q i xs a b then wEdge h s(a, b) else 0) := by
  obtain ⟨hval, -, -⟩ := rx3_compl hxs
  obtain ⟨hd, hdisj⟩ := rx3_valid hval
  set T := Finset.univ.filter (fun j : Fin (2 ^ m / 2) => i < j.val + 1)
  have step1 : ∀ a b, (if rx3Q i xs a b then wEdge h s(a, b) else 0) =
      ∑ j ∈ T, (if xs j = s(a, b) then wEdge h (xs j) else 0) := by
    intro a b
    by_cases hq : rx3Q i xs a b
    · obtain ⟨j, hj, hjab⟩ := hq
      rw [if_pos ⟨j, hj, hjab⟩, Finset.sum_eq_single j]
      · rw [if_pos hjab, hjab]
      · intro k _ hkj
        rw [if_neg]
        intro hk
        exact hdisj j k (Ne.symm hkj) a (by rw [hjab]; exact Sym2.mem_mk_left _ _)
          (by rw [hk]; exact Sym2.mem_mk_left _ _)
      · intro hj'; exact absurd (by simp [T]; omega) hj'
    · rw [if_neg hq]
      refine (Finset.sum_eq_zero fun j hj => ?_).symm
      rw [if_neg]
      intro hjab
      exact hq ⟨j, by simpa [T] using hj, hjab⟩
  simp only [step1]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjt : i < j.val + 1 := by simpa [T] using hj
  rw [rx3_count2' _ (xs j) (hd j) (fun v hv => rx3_tailmem hi hiM hxs j hjt v hv)]
  ring

lemma rx3_i0_rem {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hys : ys ∈ validSeqs m)
    {i : ℕ} (i0 : Fin (2 ^ m / 2)) (hi0 : i0.val + 1 = i) (v : Cube m) (hv : v ∈ ys i0) :
    v ∈ remaining ys i := by
  obtain ⟨-, hdisj⟩ := rx3_valid hys
  simp only [remaining, Finset.mem_filter, Finset.mem_univ, true_and]
  intro k hk hvk
  have : i0 ≠ k := by intro h; rw [← h] at hk; omega
  exact hdisj i0 k this v hv hvk

lemma rx3_nonempty {m : ℕ} {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hys : ys ∈ validSeqs m)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) {U V : Cube m} (hU : U ∈ remaining ys i)
    (hV : V ∈ remaining ys i) (hUV : U ≠ V) : (completions ys i s(U, V)).Nonempty := by
  obtain ⟨hd, -⟩ := rx3_valid hys
  set i0 : Fin (2 ^ m / 2) := ⟨i - 1, by omega⟩
  have hi0 : i0.val + 1 = i := by simp [i0]; omega
  have hys0 : ys ∈ completions ys i (ys i0) := by
    rw [completions, Finset.mem_filter]
    refine ⟨hys, fun _ _ => rfl, fun j hj => ?_⟩
    congr 1; ext; simp [i0]; omega
  have key : ∀ a b, ys i0 = s(a, b) → (completions ys i s(U, V)).Nonempty := by
    intro a b hab
    have ha := rx3_i0_rem hys i0 hi0 a (by rw [hab]; exact Sym2.mem_mk_left _ _)
    have hb := rx3_i0_rem hys i0 hi0 b (by rw [hab]; exact Sym2.mem_mk_right _ _)
    have hne : a ≠ b := by intro h; subst h; exact hd i0 (by rw [hab]; simp)
    set τ := Equiv.swap a U
    set b' := τ b
    have hb'R : b' ∈ remaining ys i := by
      simp only [b', τ, Equiv.swap_apply_def]
      split_ifs <;> assumption
    set σ := τ.trans (Equiv.swap b' V)
    have hUb' : U ≠ b' := by
      intro h; apply hne; apply τ.injective; simp only [b'] at h; rw [← h]; simp [τ]
    have hσa : σ a = U := by
      simp [σ, τ, Equiv.swap_apply_of_ne_of_ne hUb' hUV]
    have hσb : σ b = V := by simp [σ, b']
    have hσpre : ∀ j : Fin (2 ^ m / 2), j.val + 1 < i → ∀ v ∈ ys j, σ v = v := by
      intro j hj v hv
      have hvR := rx3_not_rem j hj v hv
      have h1 : τ v = v := Equiv.swap_apply_of_ne_of_ne (fun h => hvR (h ▸ ha))
        (fun h => hvR (h ▸ hU))
      simp only [σ, Equiv.trans_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hvR (h ▸ hb'R)) (fun h => hvR (h ▸ hV))
    have := rx3_mapC σ hσpre hys0
    rw [hab, Sym2.map_mk, hσa, hσb] at this
    exact ⟨_, this⟩
  induction hq : ys i0 using Sym2.ind with
  | _ a b => exact key a b hq

lemma rx3_Wsplit {m : ℕ} (h : Cube m × Cube m → ZMod 2) {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)}
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) {e : Sym2 (Cube m)}
    {xs : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hxs : xs ∈ completions ys i e) :
    W h xs = (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j.val + 1 < i), wEdge h (ys j)) +
      wEdge h e +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => i < j.val + 1), wEdge h (xs j) := by
  obtain ⟨-, hpre, hmid⟩ := rx3_compl hxs
  set i0 : Fin (2 ^ m / 2) := ⟨i - 1, by omega⟩
  rw [W, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 ^ m / 2) => j.val + 1 < i),
    ← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j : Fin (2 ^ m / 2) => ¬ j.val + 1 < i)) (fun j => j.val + 1 = i)]
  have h1 : (Finset.univ.filter (fun j : Fin (2 ^ m / 2) => ¬ j.val + 1 < i)).filter
      (fun j => j.val + 1 = i) = {i0} := by
    ext j; simp [i0, Fin.ext_iff]; omega
  have h2 : (Finset.univ.filter (fun j : Fin (2 ^ m / 2) => ¬ j.val + 1 < i)).filter
      (fun j => ¬ j.val + 1 = i) = Finset.univ.filter (fun j : Fin (2 ^ m / 2) => i < j.val + 1) := by
    ext j; simp; omega
  rw [h1, h2, Finset.sum_singleton, hmid i0 (by simp [i0]; omega)]
  rw [Finset.sum_congr rfl (fun j hj => by rw [hpre j (by simpa using hj)])]
  ring

lemma rx3_main {m : ℕ} (hm : 1 ≤ m) (h : Cube m × Cube m → ZMod 2)
    {ys : Fin (2 ^ m / 2) → Sym2 (Cube m)} (hys : ys ∈ validSeqs m)
    {i : ℕ} (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) {U V : Cube m} (hU : U ∈ remaining ys i)
    (hV : V ∈ remaining ys i) (hUV : U ≠ V) :
    Wi h ys i s(U, V) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j.val + 1 < i), wEdge h (ys j)) +
        wEdge h s(U, V) +
        1 / ((((remaining ys i).erase U).erase V).card - 1 : ℝ) *
          ((1 / 2) * ∑ a ∈ ((remaining ys i).erase U).erase V,
            ∑ b ∈ ((remaining ys i).erase U).erase V, wEdge h s(a, b)) := by
  set R' := ((remaining ys i).erase U).erase V
  set C := completions ys i s(U, V)
  set P := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j.val + 1 < i), wEdge h (ys j)
  set T := Finset.univ.filter (fun j : Fin (2 ^ m / 2) => i < j.val + 1)
  have hC : (C.card : ℝ) ≠ 0 := by
    have := (rx3_nonempty hys hi hiM hU hV hUV).card_pos
    positivity
  have hsplit : ∑ xs ∈ C, W h xs =
      C.card * (P + wEdge h s(U, V)) + ∑ xs ∈ C, ∑ j ∈ T, wEdge h (xs j) := by
    rw [Finset.sum_congr rfl (fun xs hxs => rx3_Wsplit h hi hiM hxs), Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul]
  have hterm : ∀ a ∈ R', ∀ b ∈ R',
      ∑ xs ∈ C, (if rx3Q i xs a b then wEdge h s(a, b) else 0) =
        C.card / ((R'.card : ℝ) - 1) * wEdge h s(a, b) := by
    intro a ha b hb
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hab : a = b
    · subst hab; simp [rx3_wdiag]
    · have hN : ((C.filter (fun xs => rx3Q i xs a b)).card : ℝ) * ((R'.card : ℝ) - 1) =
          C.card := rx3_N hm hi hiM ha hb hab
      have h2 : 2 ≤ R'.card := by
        have : ({a, b} : Finset (Cube m)) ⊆ R' := by
          intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        have := Finset.card_le_card this
        rwa [Finset.card_pair hab] at this
      have h2' : (2 : ℝ) ≤ R'.card := by exact_mod_cast h2
      have : (R'.card : ℝ) - 1 ≠ 0 := by linarith
      rw [← hN]; field_simp
  have htail : ∑ xs ∈ C, ∑ j ∈ T, wEdge h (xs j) =
      C.card / ((R'.card : ℝ) - 1) * ((1 / 2) * ∑ a ∈ R', ∑ b ∈ R', wEdge h s(a, b)) := by
    rw [Finset.sum_congr rfl (fun xs hxs => rx3_tail h hi hiM hxs), ← Finset.mul_sum,
      Finset.sum_comm, Finset.sum_congr rfl (fun a _ => Finset.sum_comm)]
    rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hterm a ha b hb))]
    simp only [← Finset.mul_sum]; ring
  rw [Wi, avg]
  change (C.card : ℝ)⁻¹ * ∑ xs ∈ C, W h xs = _
  rw [hsplit, htail]
  field_simp

lemma rx3_eq3 {m : ℕ} (h : Cube m × Cube m → ZMod 2) (ys : Fin (2 ^ m / 2) → Sym2 (Cube m))
    (hys : ys ∈ validSeqs m) (i : ℕ) (hi : 1 ≤ i) (hiM : i ≤ 2 ^ m / 2) :
    (2 ^ m = 2 + 2 * (i - 1) →
      ∀ e ∈ pairsIn (remaining ys i), Wi h ys i e = EWi h ys i) ∧
    (4 + 2 * (i - 1) ≤ 2 ^ m → ∀ U V : Cube m, s(U, V) ∈ pairsIn (remaining ys i) →
      Wi h ys i s(U, V) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j.val + 1 < i), wEdge h (ys j)) +
          wEdge h s(U, V) +
          1 / (((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)) - 3) *
            (∑ p ∈ pairsIn (remaining ys i), wEdge h p -
              ∑ y ∈ remaining ys i, wEdge h s(U, y) -
              ∑ y ∈ remaining ys i, wEdge h s(V, y) + wEdge h s(U, V))) := by
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp at hiM; omega
    · exact h0
  have hRc := rx3_remaining_card hys i hi hiM
  have hmem : ∀ e ∈ pairsIn (remaining ys i), ∃ a b, e = s(a, b) ∧ a ≠ b ∧
      a ∈ remaining ys i ∧ b ∈ remaining ys i := by
    intro e he
    simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
    exact ⟨a, b, rfl, by simpa using he.1, he.2 a (Sym2.mem_mk_left _ _),
      he.2 b (Sym2.mem_mk_right _ _)⟩
  refine ⟨fun hr e he => ?_, fun hr U V hUV => ?_⟩
  · have huniq : pairsIn (remaining ys i) = {e} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨he, fun e' he' => ?_⟩
      obtain ⟨a, b, rfl, hab, ha, hb⟩ := hmem e he
      obtain ⟨c, d, rfl, hcd, hc, hd⟩ := hmem e' he'
      have hR : remaining ys i = {a, b} := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab, hRc]; omega
      rw [hR] at hc hd
      simp at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all [Sym2.eq_swap]
    simp [EWi, avg, huniq]
  · simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hUV
    have hne : U ≠ V := by simpa using hUV.1
    have hU := hUV.2 U (Sym2.mem_mk_left _ _)
    have hV := hUV.2 V (Sym2.mem_mk_right _ _)
    rw [rx3_main hm h hys hi hiM hU hV hne]
    have hV' : V ∈ (remaining ys i).erase U := Finset.mem_erase.mpr ⟨hne.symm, hV⟩
    have hc : (((remaining ys i).erase U).erase V).card + 2 = 2 ^ m - 2 * (i - 1) := by
      rw [Finset.card_erase_of_mem hV', Finset.card_erase_of_mem hU, hRc]; omega
    have hcR : ((((remaining ys i).erase U).erase V).card : ℝ) + 2 =
        (2 : ℝ) ^ m - 2 * ((i : ℝ) - 1) := by
      have h1 : 2 * (i - 1) ≤ 2 ^ m := by omega
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      simp only [Nat.cast_add, Nat.cast_ofNat] at this
      rw [this, Nat.cast_sub h1]; push_cast [Nat.cast_sub hi]; ring
    have hie := rx3_ie (fun a b => wEdge h s(a, b)) (fun a b => by rw [Sym2.eq_swap])
      (rx3_wdiag h) (remaining ys i) hU hV hne
    have hp := rx3_pairs h (remaining ys i)
    rw [hie, hp]
    have : (((((remaining ys i).erase U).erase V).card : ℝ) - 1) =
        (2 : ℝ) ^ m - 2 * ((i : ℝ) - 1) - 3 := by linarith
    rw [this]; ring

lemma rx73_sgn0 : sgn 0 = 1 := by simp [sgn]

lemma rx73_sgn1 : sgn 1 = -1 := by simp [sgn, ZMod.val_one]

lemma rx73_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

lemma rx73_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases rx73_cases a with rfl | rfl <;> rcases rx73_cases b with rfl | rfl <;>
    simp [rx73_sgn0, rx73_sgn1, show (1 : ZMod 2) + 1 = 0 from rfl]

lemma rx73_sgn_sq (a : ZMod 2) : sgn a * sgn a = 1 := by
  rcases rx73_cases a with rfl | rfl <;> simp [rx73_sgn0, rx73_sgn1]

lemma rx73_sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, rx73_sgn_add, ih]

lemma rx73_orth {m : ℕ} (v : Cube m) :
    ∑ z : Cube m, sgn (v ⬝ᵥ z) = if v = 0 then (Fintype.card (Cube m) : ℝ) else 0 := by
  have h1 : ∀ z : Cube m, sgn (v ⬝ᵥ z) = ∏ i, sgn (v i * z i) := fun z => by
    simp only [dotProduct]; exact rx73_sgn_sum _ _
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun i c => sgn (v i * c))]
  split_ifs with hv
  · subst hv
    simp [rx73_sgn0, Fintype.card_fin]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have : v i = 1 := by
      rcases rx73_cases (v i) with h | h
      · exact absurd h hi
      · exact h
    rw [this]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    simp [rx73_sgn0, rx73_sgn1]

lemma rx73_parseval {m : ℕ} (h : Cube m × Cube m → ZMod 2) (y : Cube m) :
    ∑ z : Cube m, wDir h y z ^ 2 = 1 := by
  set N : ℝ := (Fintype.card (Cube m) : ℝ) with hN
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have key : ∀ z : Cube m, wDir h y z ^ 2 = N⁻¹ ^ 2 * ∑ x : Cube m, ∑ x' : Cube m,
      sgn (h (x, y)) * sgn (h (x', y)) * sgn ((x + x') ⬝ᵥ z) := by
    intro z
    simp only [wDir, ← hN]
    rw [mul_pow, sq (∑ x : Cube m, _), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    simp only [add_dotProduct, rx73_sgn_add]
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have inner : ∀ x : Cube m, ∑ z : Cube m, ∑ x' : Cube m,
      sgn (h (x, y)) * sgn (h (x', y)) * sgn ((x + x') ⬝ᵥ z) = N := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, rx73_orth]
    rw [Finset.sum_eq_single x]
    · have : x + x = 0 := by ext i; exact CharTwo.add_self_eq_zero (x i)
      simp [this, rx73_sgn_sq, hN]
    · intro x' _ hx'
      have : x + x' ≠ 0 := by
        intro hc; apply hx'; ext i
        have := congrFun hc i
        simp only [Pi.add_apply, Pi.zero_apply] at this
        exact (CharTwo.add_eq_zero.mp this).symm
      simp [this]
    · simp
  simp_rw [inner]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  field_simp

lemma rx73_claim {m : ℕ} (h : Cube m × Cube m → ZMod 2) (R : Finset (Cube m)) :
    ∑ y ∈ R, ∑ z ∈ R, wEdge h s(y, z) ^ 2 ≤ 4 * (R.card : ℝ) := by
  have step1 : ∀ y z : Cube m, wEdge h s(y, z) ^ 2 ≤
      2 * wDir h y z ^ 2 + 2 * wDir h z y ^ 2 := by
    intro y z
    by_cases hyz : y = z
    · simp only [wEdge, Sym2.lift_mk, hyz, if_true]; nlinarith [sq_nonneg (wDir h z z)]
    · simp only [wEdge, Sym2.lift_mk, hyz, if_false]
      nlinarith [sq_nonneg (wDir h y z - wDir h z y)]
  calc ∑ y ∈ R, ∑ z ∈ R, wEdge h s(y, z) ^ 2
      ≤ ∑ y ∈ R, ∑ z ∈ R, (2 * wDir h y z ^ 2 + 2 * wDir h z y ^ 2) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => step1 y z
    _ = 4 * ∑ y ∈ R, ∑ z ∈ R, wDir h y z ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun y z => wDir h z y ^ 2)]
        ring
    _ ≤ 4 * ∑ y ∈ R, ∑ z : Cube m, wDir h y z ^ 2 := by
        gcongr with y _
        exact Finset.subset_univ R
    _ = 4 * (R.card : ℝ) := by simp [rx73_parseval]

lemma rx6i_sgn_abs (a : ZMod 2) : |sgn a| ≤ 1 := by
  rcases rx73_cases a with rfl | rfl <;> simp [rx73_sgn0, rx73_sgn1]

lemma rx6i_wDir_abs {m : ℕ} (h : Cube m × Cube m → ZMod 2) (y z : Cube m) :
    |wDir h y z| ≤ 1 := by
  have hN : (0 : ℝ) < (Fintype.card (Cube m) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold wDir
  rw [abs_mul, abs_inv, abs_of_pos hN, inv_mul_le_iff₀ hN, mul_one]
  calc |∑ x : Cube m, sgn (x ⬝ᵥ z + h (x, y))|
      ≤ ∑ x : Cube m, |sgn (x ⬝ᵥ z + h (x, y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Cube m, (1 : ℝ) := Finset.sum_le_sum fun x _ => rx6i_sgn_abs _
    _ = _ := by simp

lemma rx6i_wEdge_abs {m : ℕ} (h : Cube m × Cube m → ZMod 2) (a b : Cube m) :
    |wEdge h s(a, b)| ≤ 2 := by
  by_cases hab : a = b
  · simp [wEdge, hab]
  · simp only [wEdge, Sym2.lift_mk, hab, if_false]
    have h1 := rx6i_wDir_abs h a b
    have h2 := rx6i_wDir_abs h b a
    calc |wDir h a b + wDir h b a| ≤ |wDir h a b| + |wDir h b a| := abs_add_le _ _
      _ ≤ 2 := by linarith

lemma rx6i_dc {m : ℕ} (R : Finset (Cube m)) (F : Sym2 (Cube m) → ℝ) :
    ∑ a ∈ R, ∑ b ∈ R, (if a = b then 0 else F s(a, b)) = 2 * ∑ p ∈ pairsIn R, F p := by
  have h1 : ∀ a ∈ R, ∀ b ∈ R, (if a = b then 0 else F s(a, b)) =
      ∑ p ∈ pairsIn R, (if p = s(a, b) then F p else 0) := by
    intro a ha b hb
    rw [Finset.sum_ite_eq']
    by_cases hab : a = b
    · subst hab; simp [pairsIn]
    · rw [if_neg hab, if_pos]; simp [pairsIn, hab, ha, hb]
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => h1 a ha b hb))]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [pairsIn, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  exact rx3_count2' R p hp.1 hp.2 (F p)

lemma rx6i_card {m : ℕ} (R : Finset (Cube m)) :
    2 * ((pairsIn R).card : ℝ) = R.card * ((R.card : ℝ) - 1) := by
  have h := rx6i_dc R (fun _ => 1)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [← h]
  have hrow : ∀ a ∈ R, ∑ b ∈ R, (if a = b then (0 : ℝ) else 1) = (R.card : ℝ) - 1 := by
    intro a ha
    have e : ∀ b, (if a = b then (0 : ℝ) else 1) = 1 - (if a = b then 1 else 0) := by
      intro b; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_sub_distrib, Finset.sum_ite_eq,
      if_pos ha]
    simp
  rw [Finset.sum_congr rfl hrow]; simp; ring

lemma rx6i_avg_congr {β : Type*} (s : Finset β) (f g : β → ℝ) (hfg : ∀ x ∈ s, f x = g x) :
    avg s f = avg s g := by
  unfold avg; rw [Finset.sum_congr rfl hfg]

lemma rx6i_dc_le {m : ℕ} (R : Finset (Cube m)) (F : Sym2 (Cube m) → ℝ) (hF : ∀ p, 0 ≤ F p) :
    2 * ∑ p ∈ pairsIn R, F p ≤ ∑ a ∈ R, ∑ b ∈ R, F s(a, b) := by
  rw [← rx6i_dc]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
    split_ifs
    · exact hF _
    · exact le_rfl

lemma rx6i_var_le {β : Type*} (s : Finset β) (f : β → ℝ) :
    avg s (fun x => (f x - avg s f) ^ 2) ≤ avg s (fun x => f x ^ 2) := by
  unfold avg
  set n : ℝ := (s.card : ℝ) with hn
  set μ := n⁻¹ * ∑ x ∈ s, f x with hμ
  have hexp : ∑ x ∈ s, (f x - μ) ^ 2 = ∑ x ∈ s, f x ^ 2 + (-2 * μ) * ∑ x ∈ s, f x + n * μ ^ 2 := by
    rw [Finset.sum_congr rfl (fun x _ => (by ring : (f x - μ) ^ 2 = f x ^ 2 + (-2 * μ) * f x + μ ^ 2)),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
  rw [hexp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases eq_or_ne n 0 with h0 | h0
  · have : μ = 0 := by rw [hμ, h0, inv_zero, zero_mul]
    rw [this]; ring_nf; rfl
  · have e : ∑ x ∈ s, f x = n * μ := by rw [hμ]; field_simp
    rw [e]
    have : 0 ≤ n := Nat.cast_nonneg _
    nlinarith [sq_nonneg μ, mul_nonneg this (sq_nonneg μ)]

lemma rx6i_avg_add {β : Type*} (s : Finset β) (hs : s.Nonempty) (K : ℝ) (g : β → ℝ) :
    avg s (fun x => K + g x) = K + avg s g := by
  unfold avg
  have : (s.card : ℝ) ≠ 0 := by have := hs.card_pos; positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; field_simp

lemma rx6i_abs_avg {β : Type*} (s : Finset β) (g : β → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ x ∈ s, |g x| ≤ B) : |avg s g| ≤ B := by
  unfold avg
  rw [abs_mul, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · simp [h0, hB]
  · have hn : (0 : ℝ) < s.card := by exact_mod_cast h0
    rw [inv_mul_le_iff₀ hn]
    calc |∑ x ∈ s, g x| ≤ ∑ x ∈ s, |g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum hg
      _ = s.card * B := by simp

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, ∀ h : Cube m × Cube m → ZMod 2, ∀ ys ∈ validSeqs m,
      ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ m / 2 →
        (∀ e ∈ pairsIn (remaining ys i), |Wi h ys i e - EWi h ys i| ≤ c) ∧
          varWi h ys i ≤ c / ((2 : ℝ) ^ m - 2 * ((i : ℝ) - 1)) := by
  refine ⟨2000, by norm_num, fun m h ys hys i hi hiM => ?_⟩
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · simp at hiM; omega
    · exact h0
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ m = 2 * k := ⟨2 ^ (m - 1), by rw [← pow_succ']; congr 1; omega⟩
  have hRc := rx3_remaining_card hys i hi hiM
  obtain ⟨h3a, h3b⟩ := rx3_eq3 h ys hys i hi hiM
  set R := remaining ys i with hRdef
  set r : ℝ := (2 : ℝ) ^ m - 2 * ((i : ℝ) - 1) with hr
  have hrR : (R.card : ℝ) = r := by
    have h1 : 2 * (i - 1) ≤ 2 ^ m := by rw [hk] at hiM ⊢; omega
    rw [hRc, hr, Nat.cast_sub h1]; push_cast [Nat.cast_sub hi]; ring
  have hcard2 : 2 ≤ R.card := by rw [hRc, hk] ; rw [hk] at hiM; omega
  have hr2 : (2 : ℝ) ≤ r := by rw [← hrR]; exact_mod_cast hcard2
  rcases (by rw [hk] at hiM ⊢; omega : 2 ^ m = 2 + 2 * (i - 1) ∨ 4 + 2 * (i - 1) ≤ 2 ^ m)
    with hm2 | hm4
  · have hW := h3a hm2
    refine ⟨fun e he => by rw [hW e he]; norm_num, ?_⟩
    have : varWi h ys i = 0 := by
      unfold varWi avg
      rw [Finset.sum_eq_zero (fun e he => by rw [hW e he]; ring)]; simp
    rw [this]; positivity
  · have hr4 : (4 : ℝ) ≤ r := by
      rw [← hrR]
      have : 4 ≤ R.card := by rw [hRc]; omega
      exact_mod_cast this
    set P := pairsIn R with hP
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / (r - 3) := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; apply div_pos one_pos; linarith
    have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
    have htr : t * r ≤ 4 := by
      rw [ht, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]; linarith
    obtain ⟨g, hg⟩ : ∃ g : Sym2 (Cube m) → ℝ, ∀ a b, g s(a, b) =
        (1 + t) * wEdge h s(a, b) - t * (∑ y ∈ R, wEdge h s(a, y) + ∑ y ∈ R, wEdge h s(b, y)) :=
      ⟨Sym2.lift ⟨fun a b => (1 + t) * wEdge h s(a, b) -
          t * (∑ y ∈ R, wEdge h s(a, y) + ∑ y ∈ R, wEdge h s(b, y)),
        fun a b => by simp only; rw [Sym2.eq_swap, add_comm (∑ y ∈ R, wEdge h s(a, y))]⟩,
        fun a b => rfl⟩
    set A := ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ m / 2) => j.val + 1 < i), wEdge h (ys j)
    set K := A + t * ∑ p ∈ P, wEdge h p with hK
    have hWi : ∀ e ∈ P, Wi h ys i e = K + g e := by
      intro e he
      induction e using Sym2.ind with
      | _ U V =>
      rw [h3b hm4 U V he, hg, ← ht, hK]; ring
    have hPc := rx6i_card R
    rw [← hP, hrR] at hPc
    have hPpos : (0 : ℝ) < P.card := by nlinarith
    have hPne : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPpos)
    have hE : EWi h ys i = K + avg P g := by
      rw [← rx6i_avg_add P hPne]
      exact rx6i_avg_congr P _ _ hWi
    have hrow : ∀ a, |∑ y ∈ R, wEdge h s(a, y)| ≤ 2 * r := by
      intro a
      calc |∑ y ∈ R, wEdge h s(a, y)| ≤ ∑ y ∈ R, |wEdge h s(a, y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ R, (2 : ℝ) := Finset.sum_le_sum fun y _ => rx6i_wEdge_abs h a y
        _ = 2 * r := by rw [Finset.sum_const, nsmul_eq_mul, hrR]; ring
    have hgb : ∀ e, |g e| ≤ 20 := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
      rw [hg]
      have hw := rx6i_wEdge_abs h a b
      have hab : |∑ y ∈ R, wEdge h s(a, y) + ∑ y ∈ R, wEdge h s(b, y)| ≤ 4 * r := by
        have := abs_add_le (∑ y ∈ R, wEdge h s(a, y)) (∑ y ∈ R, wEdge h s(b, y))
        linarith [hrow a, hrow b]
      calc |(1 + t) * wEdge h s(a, b) - t * (∑ y ∈ R, wEdge h s(a, y) + ∑ y ∈ R, wEdge h s(b, y))|
          ≤ |(1 + t) * wEdge h s(a, b)| +
            |t * (∑ y ∈ R, wEdge h s(a, y) + ∑ y ∈ R, wEdge h s(b, y))| := abs_sub _ _
        _ = (1 + t) * |wEdge h s(a, b)| +
            t * |∑ y ∈ R, wEdge h s(a, y) + ∑ y ∈ R, wEdge h s(b, y)| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + t), abs_of_pos ht0]
        _ ≤ 20 := by
          nlinarith [abs_nonneg (wEdge h s(a, b)), mul_nonneg ht0.le (sub_nonneg.mpr hab)]
    refine ⟨fun e he => ?_, ?_⟩
    · rw [hWi e he, hE]
      have h1 := hgb e
      have h2 := rx6i_abs_avg P g 20 (by norm_num) (fun x _ => hgb x)
      have := abs_sub (g e) (avg P g)
      calc |K + g e - (K + avg P g)| = |g e - avg P g| := by ring_nf
        _ ≤ 2000 := by linarith
    · have hV : varWi h ys i = avg P (fun e => (g e - avg P g) ^ 2) := by
        exact rx6i_avg_congr P _ _ fun e he => by rw [hWi e he, hE]; ring
      rw [hV]
      refine (rx6i_var_le P g).trans ?_
      obtain ⟨F, hF⟩ : ∃ F : Sym2 (Cube m) → ℝ, ∀ a b, F s(a, b) =
          8 * wEdge h s(a, b) ^ 2 +
            4 * t ^ 2 * ((∑ y ∈ R, wEdge h s(a, y)) ^ 2 + (∑ y ∈ R, wEdge h s(b, y)) ^ 2) :=
        ⟨Sym2.lift ⟨fun a b => 8 * wEdge h s(a, b) ^ 2 +
            4 * t ^ 2 * ((∑ y ∈ R, wEdge h s(a, y)) ^ 2 + (∑ y ∈ R, wEdge h s(b, y)) ^ 2),
          fun a b => by simp only; rw [Sym2.eq_swap, add_comm ((∑ y ∈ R, wEdge h s(a, y)) ^ 2)]⟩,
          fun a b => rfl⟩
      have hF0 : ∀ p, 0 ≤ F p := by
        intro p; induction p using Sym2.ind with
        | _ a b => rw [hF]; positivity
      have hgF : ∀ p, g p ^ 2 ≤ F p := by
        intro p; induction p using Sym2.ind with
        | _ a b =>
        rw [hg, hF]
        set w := wEdge h s(a, b)
        set u := ∑ y ∈ R, wEdge h s(a, y)
        set v := ∑ y ∈ R, wEdge h s(b, y)
        have e1 : ((1 + t) * w - t * (u + v)) ^ 2 ≤ 2 * ((1 + t) * w) ^ 2 + 2 * (t * (u + v)) ^ 2 := by
          nlinarith [sq_nonneg ((1 + t) * w + t * (u + v))]
        have e2 : ((1 + t) * w) ^ 2 ≤ 4 * w ^ 2 := by
          rw [mul_pow]
          have : (1 + t) ^ 2 ≤ 4 := by nlinarith
          nlinarith [sq_nonneg w]
        have e3 : (t * (u + v)) ^ 2 ≤ 2 * t ^ 2 * (u ^ 2 + v ^ 2) := by
          rw [mul_pow]; nlinarith [sq_nonneg (u - v), sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg (u - v))]
        linarith
      have hS1 := rx73_claim h R
      rw [hrR] at hS1
      have hrows : ∑ a ∈ R, (∑ y ∈ R, wEdge h s(a, y)) ^ 2 ≤ r * (4 * r) := by
        calc ∑ a ∈ R, (∑ y ∈ R, wEdge h s(a, y)) ^ 2
            ≤ ∑ a ∈ R, (R.card : ℝ) * ∑ y ∈ R, wEdge h s(a, y) ^ 2 :=
              Finset.sum_le_sum fun a _ => sq_sum_le_card_mul_sum_sq
          _ = r * ∑ a ∈ R, ∑ y ∈ R, wEdge h s(a, y) ^ 2 := by rw [← Finset.mul_sum, hrR]
          _ ≤ r * (4 * r) := by gcongr
      have hsumF : ∑ a ∈ R, ∑ b ∈ R, F s(a, b) =
          8 * ∑ a ∈ R, ∑ b ∈ R, wEdge h s(a, b) ^ 2 +
            4 * t ^ 2 * (2 * r * ∑ a ∈ R, (∑ y ∈ R, wEdge h s(a, y)) ^ 2) := by
        simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
        simp only [Finset.sum_const, nsmul_eq_mul, hrR]
        simp only [← Finset.mul_sum]
        ring
      have hSg : ∑ p ∈ P, g p ^ 2 ≤ 272 * r := by
        have hdc := rx6i_dc_le R F hF0
        rw [← hP, hsumF] at hdc
        have hle : ∑ p ∈ P, g p ^ 2 ≤ ∑ p ∈ P, F p := Finset.sum_le_sum fun p _ => hgF p
        have htr2 : t ^ 2 * r ^ 2 ≤ 16 := by
          rw [← mul_pow]
          have h0 : 0 ≤ t * r := mul_nonneg ht0.le (by linarith)
          calc (t * r) ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ h0 htr 2
            _ = 16 := by norm_num
        have hX : 4 * t ^ 2 * (2 * r * ∑ a ∈ R, (∑ y ∈ R, wEdge h s(a, y)) ^ 2) ≤
            4 * t ^ 2 * (2 * r * (r * (4 * r))) := by
          have : 0 ≤ r := by linarith
          gcongr
        have hB : 4 * t ^ 2 * (2 * r * (r * (4 * r))) = 32 * r * (t ^ 2 * r ^ 2) := by ring
        have hB2 : 32 * r * (t ^ 2 * r ^ 2) ≤ 32 * r * 16 := by
          have : 0 ≤ 32 * r := by linarith
          exact mul_le_mul_of_nonneg_left htr2 this
        linarith only [hdc, hle, hX, hB, hB2, hS1]
      unfold avg
      rw [inv_mul_le_iff₀ hPpos]
      have e : (P.card : ℝ) * (2000 / r) = 1000 * (r - 1) := by
        field_simp; linarith only [hPc]
      rw [e]; linarith only [hSg, hr4]
