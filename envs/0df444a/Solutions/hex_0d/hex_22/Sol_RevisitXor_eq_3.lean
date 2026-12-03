-- Prove2me | solution 1 for RevisitXor.eq_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:54:54.684888+00:00
-- url     : https://prove2.me/submissions/00f50089-8d42-4292-a5b7-6c3e2757592e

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

theorem solution {m : ℕ} (h : Cube m × Cube m → ZMod 2) (ys : Fin (2 ^ m / 2) → Sym2 (Cube m))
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
