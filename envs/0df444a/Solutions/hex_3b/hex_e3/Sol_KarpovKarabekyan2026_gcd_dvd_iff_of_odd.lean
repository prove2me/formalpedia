-- Prove2me | solution 1 for KarpovKarabekyan2026.gcd_dvd_iff_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T16:32:18.855066+00:00
-- url     : https://prove2.me/submissions/02dc68f6-27f0-42c4-b640-1a3eb11d9ab4

import Definitions.hex_47.hex_28.Def_KarpovKarabekyan2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace KarpovKarabekyan2026

open Finset
/-- One ballot hands out the scores `1, …, m` once each, a total of `m(m+1)/2`. -/
theorem ballot_sum {m : ℕ} (σ : Ballot m) : ∑ z, ((σ z : ℕ) + 1) = m * (m + 1) / 2 := by
  rw [Equiv.sum_comp σ (fun i : Fin m => (i : ℕ) + 1), Fin.sum_univ_eq_sum_range (fun i => i + 1) m]
  have h : ∀ k : ℕ, (∑ i ∈ range k, (i + 1)) * 2 = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have := h m
  omega

/-- The total of all Borda scores is `n · m(m+1)/2`. -/
theorem total_score {n m : ℕ} (P : Profile n m) :
    ∑ z, bordaScore P z = n * (m * (m + 1) / 2) := by
  unfold bordaScore
  rw [Finset.sum_comm]
  simp only [ballot_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem listGcd_dvd {L : List ℕ} {x : ℕ} (hx : x ∈ L) : listGcd L ∣ x := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    unfold listGcd
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (ih h)

theorem card_level_mem_pattern {n m : ℕ} (P : Profile n m) (z : Fin m) :
    (univ.filter (fun y => bordaScore P y = bordaScore P z)).card ∈ pattern P := by
  unfold pattern
  rw [List.mem_map]
  exact ⟨bordaScore P z, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ (mem_univ z)), rfl⟩

/-- Necessity in Corollary 1: if `L` is the pattern of a profile of `n` ballots, then
`gcd(L) ∣ n · S` with `S = m(m+1)/2`. -/
theorem gcd_dvd_of_pattern {n : ℕ} {L : List ℕ} (P : Profile n L.sum) (hP : pattern P = L) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  rw [← total_score P]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (bordaScore P))
    (g := bordaScore P) (fun z _ => Finset.mem_image_of_mem _ (mem_univ z))]
  refine Finset.dvd_sum fun s hs => ?_
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hs
  rw [Finset.sum_congr rfl (fun y hy => (Finset.mem_filter.mp hy).2), Finset.sum_const,
    smul_eq_mul]
  have hm := card_level_mem_pattern P z
  rw [hP] at hm
  exact Dvd.dvd.mul_right (listGcd_dvd hm) _

/-- Adding the same constant to every Borda score leaves the pattern unchanged. -/
theorem pattern_eq_of_shift {n n' m : ℕ} (P : Profile n m) (Q : Profile n' m) (c : ℕ)
    (h : ∀ z, bordaScore Q z = bordaScore P z + c) : pattern Q = pattern P := by
  have himg : univ.image (bordaScore Q) = (univ.image (bordaScore P)).map (addRightEmbedding c) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
    funext z
    simp only [Function.comp_apply, addRightEmbedding_apply, h]
  unfold pattern
  rw [himg, ← Finset.map_sort (addRightEmbedding c) _ (· ≤ ·) (· ≤ ·)
    (fun a _ b _ => by simp only [addRightEmbedding_apply, add_le_add_iff_right]),
    List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, addRightEmbedding_apply, h, add_left_inj]

/-- The reversed ballot: position `p` becomes `m + 1 - p` (in `Fin m`, `p ↦ m - 1 - p`). -/
def revBallot {m : ℕ} (σ : Ballot m) : Ballot m := σ.trans Fin.revPerm

/-- Principle 2 of the paper: add a ballot together with its reverse. -/
def addPair {n m : ℕ} (P : Profile n m) (σ : Ballot m) : Profile (n + 2) m :=
  Fin.cons σ (Fin.cons (revBallot σ) P)

/-- Principle 2: a ballot and its reverse add `m + 1` to every Borda score. -/
theorem bordaScore_addPair {n m : ℕ} (P : Profile n m) (σ : Ballot m) (z : Fin m) :
    bordaScore (addPair P σ) z = bordaScore P z + (m + 1) := by
  unfold bordaScore addPair
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, revBallot, Equiv.trans_apply, Fin.revPerm_apply,
    Fin.val_rev]
  have := (σ z).isLt
  omega

/-- Principle 2 consequence: a pattern attainable with `n` voters is attainable with `n + 2`. -/
theorem attainable_add_two {n : ℕ} {L : List ℕ} (h : Attainable n L) : Attainable (n + 2) L := by
  obtain ⟨P, hP⟩ := h
  exact ⟨addPair P (Equiv.refl _), (pattern_eq_of_shift P _ _ (bordaScore_addPair P _)).trans hP⟩

/-- Attainability passes from `n` voters to `n + 2k` voters. -/
theorem attainable_add_two_mul {n : ℕ} {L : List ℕ} (h : Attainable n L) (k : ℕ) :
    Attainable (n + 2 * k) L := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := attainable_add_two ih
    rwa [show n + 2 * k + 2 = n + 2 * (k + 1) by ring] at this

/-- Necessity of Corollary 1, stated with `Attainable`. -/
theorem gcd_dvd_of_attainable {n : ℕ} {L : List ℕ} (h : Attainable n L) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  obtain ⟨P, hP⟩ := h
  exact gcd_dvd_of_pattern P hP

theorem dvd_listGcd {L : List ℕ} {d : ℕ} (h : ∀ x ∈ L, d ∣ x) : d ∣ listGcd L := by
  induction L with
  | nil => exact dvd_zero d
  | cons a L ih =>
    unfold listGcd
    simp only [List.foldr_cons]
    exact Nat.dvd_gcd (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- The pattern sum is `2^μ · I(L)`. -/
theorem sum_eq_pow_mul_index (L : List ℕ) :
    L.sum = 2 ^ padicValNat 2 (listGcd L) * index L := by
  unfold index
  rw [Nat.mul_div_cancel' (pow_padicValNat_dvd.trans (List.dvd_sum fun x hx => listGcd_dvd hx))]

/-- Arithmetic core of the parity barrier: for odd `n`, if every entry of `L` is even and
`I(L)` is odd, then `gcd(L) ∤ n · S`. -/
theorem not_gcd_dvd_of_index_odd {n : ℕ} {L : List ℕ} (hn : Odd n)
    (heven : ∀ x ∈ L, Even x) (hI : Odd (index L)) :
    ¬ listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  intro hdiv
  set g := listGcd L with hg
  set μ := padicValNat 2 g with hμ
  set I := index L with hI'
  have hsum := sum_eq_pow_mul_index L
  rw [← hg, ← hμ, ← hI'] at hsum
  have hg0 : g ≠ 0 := by
    intro h0
    have hI0 : I = 0 := by
      rw [hI', index, ← hg, h0]
      have : L.sum = 0 := by
        rw [List.sum_eq_zero]
        intro x hx
        exact Nat.eq_zero_of_zero_dvd (h0 ▸ listGcd_dvd hx)
      rw [this, Nat.zero_div]
    rw [hI0] at hI
    exact Nat.not_odd_zero hI
  have h2g : 2 ∣ g := dvd_listGcd fun x hx => even_iff_two_dvd.mp (heven x hx)
  have hμ1 : 1 ≤ μ := one_le_padicValNat_of_dvd hg0 h2g
  obtain ⟨k, hk⟩ : ∃ k, μ = k + 1 := ⟨μ - 1, by omega⟩
  have hq : 2 ^ μ ∣ n * (L.sum * (L.sum + 1) / 2) := pow_padicValNat_dvd.trans hdiv
  have hS : L.sum * (L.sum + 1) / 2 = 2 ^ k * (I * (L.sum + 1)) := by
    rw [hsum, hk, pow_succ]
    rw [show 2 ^ k * 2 * I * (2 ^ k * 2 * I + 1) = 2 * (2 ^ k * (I * (2 ^ k * 2 * I + 1))) by ring]
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hS, hk, pow_succ,
    show n * (2 ^ k * (I * (L.sum + 1))) = 2 ^ k * (n * I * (L.sum + 1)) by ring,
    mul_comm (2 ^ k) 2, mul_assoc,
    show 2 * 2 ^ k = 2 ^ k * 2 by ring, Nat.mul_dvd_mul_iff_left (by positivity)] at hq
  have hodd : Odd (n * I * (L.sum + 1)) := by
    refine Nat.odd_mul.mpr ⟨Nat.odd_mul.mpr ⟨hn, hI⟩, ?_⟩
    rw [Nat.odd_add_one, Nat.not_odd_iff_even, hsum, hk, pow_succ]
    exact ⟨2 ^ k * I, by ring⟩
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by rwa [mul_assoc]))

/-- The parity barrier (Kelly–Qi, Theorem 3), the impossibility half of Corollary 1: with an odd
number of voters, a pattern whose levels all have even size and whose index is odd is not
attainable. -/
theorem not_attainable_of_index_odd {n : ℕ} {L : List ℕ} (hn : Odd n)
    (_hpos : ∀ x ∈ L, 0 < x) (heven : ∀ x ∈ L, Even x) (hI : Odd (index L)) :
    ¬ Attainable n L :=
  fun hA => not_gcd_dvd_of_index_odd hn heven hI (gcd_dvd_of_attainable hA)

theorem listGcd_dvd_sum (L : List ℕ) : listGcd L ∣ L.sum :=
  List.dvd_sum fun _ hx => listGcd_dvd hx

theorem two_mul_tri (m : ℕ) : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

/-- Corollary 1, case 1 (arithmetic side): for even `n`, `gcd(L) ∣ n · S` always holds. -/
theorem gcd_dvd_of_even (n : ℕ) (hn : Even n) (L : List ℕ) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) := by
  obtain ⟨k, rfl⟩ := hn
  rw [show (k + k) * (L.sum * (L.sum + 1) / 2) = k * (2 * (L.sum * (L.sum + 1) / 2)) by ring,
    two_mul_tri]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (listGcd_dvd_sum L) _) _

/-- If `2^μ ∣ S` and the odd part of `g` divides `m`, then `g ∣ S`. -/
theorem gcd_dvd_tri_of_pow_dvd (L : List ℕ) (hg : listGcd L ≠ 0)
    (hpow : 2 ^ padicValNat 2 (listGcd L) ∣ L.sum * (L.sum + 1) / 2) :
    listGcd L ∣ L.sum * (L.sum + 1) / 2 := by
  set g := listGcd L with hgdef
  set μ := padicValNat 2 g
  have hdec : 2 ^ μ * (g / 2 ^ μ) = g := Nat.mul_div_cancel' pow_padicValNat_dvd
  have hodd : ¬ 2 ∣ g / 2 ^ μ := by
    intro h2
    apply pow_succ_padicValNat_not_dvd (p := 2) hg
    have h3 := Nat.mul_dvd_mul_left (2 ^ μ) h2
    rw [hdec] at h3
    rw [pow_succ]
    exact h3
  have hcop : Nat.Coprime 2 (g / 2 ^ μ) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
  have hr : g / 2 ^ μ ∣ L.sum * (L.sum + 1) / 2 := by
    have h1 : g / 2 ^ μ ∣ 2 * (L.sum * (L.sum + 1) / 2) := by
      rw [two_mul_tri]
      exact Dvd.dvd.mul_right ((Nat.div_dvd_of_dvd pow_padicValNat_dvd).trans
        (listGcd_dvd_sum L)) _
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h1
  rw [← hdec]
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow_left _ hcop) hpow hr

/-- Corollary 1, case 2 (arithmetic side): for odd `n` and positive entries, `gcd(L) ∣ n · S`
exactly when some entry is odd, or all entries are even and the index is even. -/
theorem gcd_dvd_iff_of_odd_arch (n : ℕ) (hn : Odd n) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) ↔
      (∃ x ∈ L, Odd x) ∨ ((∀ x ∈ L, Even x) ∧ Even (index L)) := by
  constructor
  · intro hdiv
    by_cases hex : ∃ x ∈ L, Odd x
    · exact Or.inl hex
    · have heven : ∀ x ∈ L, Even x := fun x hx =>
        Nat.not_odd_iff_even.mp fun ho => hex ⟨x, hx, ho⟩
      refine Or.inr ⟨heven, ?_⟩
      by_contra hI
      exact not_gcd_dvd_of_index_odd hn heven (Nat.not_even_iff_odd.mp hI) hdiv
  · intro h
    rcases eq_or_ne L [] with rfl | hne
    · simp
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil L hne
    have hg : listGcd L ≠ 0 := fun h0 =>
      (hpos a ha).ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ listGcd_dvd ha))
    refine Dvd.dvd.mul_left (gcd_dvd_tri_of_pow_dvd L hg ?_) n
    rcases h with ⟨x, hx, hxo⟩ | ⟨_, hI⟩
    · have h0 : padicValNat 2 (listGcd L) = 0 := by
        refine padicValNat.eq_zero_of_not_dvd fun h2 => ?_
        exact (Nat.not_even_iff_odd.mpr hxo) (even_iff_two_dvd.mpr (h2.trans (listGcd_dvd hx)))
      rw [h0, pow_zero]
      exact one_dvd _
    · obtain ⟨J, hJ⟩ := hI
      have hsum := sum_eq_pow_mul_index L
      set μ := padicValNat 2 (listGcd L)
      rw [hsum, hJ, show 2 ^ μ * (J + J) * (2 ^ μ * (J + J) + 1) =
        2 * (2 ^ μ * (J * (2 ^ μ * (J + J) + 1))) by ring,
        Nat.mul_div_cancel_left _ (by norm_num)]
      exact Dvd.intro _ rfl

/-- Computing a pattern from an explicit strictly increasing list of the distinct scores. -/
theorem pattern_eq_of_image {n m : ℕ} (P : Profile n m) (vs : List ℕ) (hnd : vs.Nodup)
    (hs : vs.Pairwise (· ≤ ·)) (himg : univ.image (bordaScore P) = vs.toFinset) :
    pattern P = vs.map (fun s => (univ.filter (fun z => bordaScore P z = s)).card) := by
  unfold pattern
  rw [himg, (List.toFinset_sort _ hnd).2 hs]

/-- Computing a pattern once the score function is known explicitly. -/
theorem pattern_eq_of_scores {n m : ℕ} (P : Profile n m) (S : Fin m → ℕ) (hS : ∀ z, bordaScore P z = S z)
    (vs : List ℕ) (hnd : vs.Nodup) (hs : vs.Pairwise (· ≤ ·))
    (himg : univ.image S = vs.toFinset) :
    pattern P = vs.map (fun s => (univ.filter (fun z => S z = s)).card) := by
  have h : bordaScore P = S := funext hS
  rw [pattern_eq_of_image P vs hnd hs (by rw [h]; exact himg), h]

theorem example_6_4_6 : Attainable 3 [6, 4, 6] := by
  show ∃ P : Profile 3 16, pattern P = [6, 4, 6]
  refine ⟨![Equiv.ofBijective (![9,8,7,6,15,5,4,3,2,1,0,11,10,14,13,12] : Fin 16 → Fin 16)
      (by decide),
    Equiv.ofBijective (![8,0,9,1,10,2,11,3,12,4,13,5,14,6,15,7] : Fin 16 → Fin 16) (by decide),
    Equiv.ofBijective (![4,13,5,14,6,8,0,9,1,10,2,15,7,11,3,12] : Fin 16 → Fin 16) (by decide)],
    ?_⟩
  rw [pattern_eq_of_scores _ ![24,24,24,24,34,18,18,18,18,18,18,34,34,34,34,34] (by decide)
    [18, 24, 34] (by decide) (by decide) (by decide)]
  decide

theorem example_2_4_4_4_2 : Attainable 3 [2, 4, 4, 4, 2] := by
  show ∃ P : Profile 3 16, pattern P = [2, 4, 4, 4, 2]
  refine ⟨![Equiv.ofBijective (![9,1,0,5,4,3,2,15,14,8,7,6,13,12,11,10] : Fin 16 → Fin 16)
      (by decide),
    Equiv.ofBijective (![8,0,9,1,10,2,11,3,12,4,13,5,14,6,15,7] : Fin 16 → Fin 16) (by decide),
    Equiv.ofBijective (![6,8,0,9,1,10,2,15,7,11,3,12,4,13,5,14] : Fin 16 → Fin 16) (by decide)],
    ?_⟩
  rw [pattern_eq_of_scores _ ![26,12,12,18,18,18,18,36,36,26,26,26,34,34,34,34] (by decide)
    [12, 18, 26, 34, 36] (by decide) (by decide) (by decide)]
  decide

theorem example_2_2_ch : IsCHPattern [2, 2] := by
  refine ⟨2, rfl, ?_⟩
  show ∃ P : Profile 3 4, (∀ z, 2 < (P 1 z : ℕ) + 1 ↔ (P 2 z : ℕ) + 1 ≤ 2) ∧ pattern P = [2, 2]
  refine ⟨![Equiv.ofBijective (![1,3,2,0] : Fin 4 → Fin 4) (by decide),
    Equiv.ofBijective (![2,0,3,1] : Fin 4 → Fin 4) (by decide),
    Equiv.ofBijective (![0,3,1,2] : Fin 4 → Fin 4) (by decide)], by decide, ?_⟩
  rw [pattern_eq_of_scores _ ![6,9,9,6] (by decide) [6, 9] (by decide) (by decide) (by decide)]
  decide

theorem not_attainable_2_2_2 (n : ℕ) (hn : Odd n) : ¬ Attainable n [2, 2, 2] := by
  refine not_attainable_of_index_odd hn (by decide) (by decide) ?_
  have h1 : listGcd [2, 2, 2] = 2 := by decide
  have h2 : index [2, 2, 2] = 3 := by
    rw [index, h1, padicValNat_self]; rfl
  rw [h2]; decide

theorem sumABelow_mirror {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) (k : Fin T) :
    sumABelow (fun k => m (Fin.rev k)) (fun k => !c (Fin.rev k)) k = sumBAbove m c (Fin.rev k) := by
  unfold sumABelow sumBAbove
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Bool.not_eq_eq_eq_not, Bool.not_true]

theorem sumBAbove_mirror {T : ℕ} (m : Fin T → ℕ) (c : Fin T → Bool) (k : Fin T) :
    sumBAbove (fun k => m (Fin.rev k)) (fun k => !c (Fin.rev k)) k = sumABelow m c (Fin.rev k) := by
  unfold sumABelow sumBAbove
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [Fin.revPerm_apply, Fin.rev_lt_rev, Bool.not_eq_eq_eq_not, Bool.not_false]

/-- Lemma 7 (mirror symmetry). -/
theorem mirror_symmetry (T u : ℕ) (m : Fin T → ℕ) (c : Fin T → Bool)
    (hc : IsValidColouring m u c) :
    IsValidColouring (fun k => m (Fin.rev k)) u (fun k => !c (Fin.rev k)) := by
  intro k hk
  have hj : T - 2 - k + 1 < T := by omega
  have e1 : Fin.rev (⟨k, by omega⟩ : Fin T) = ⟨T - 2 - k + 1, hj⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have e2 : Fin.rev (⟨k + 1, hk⟩ : Fin T) = ⟨T - 2 - k, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  obtain ⟨h1, h2⟩ := hc (T - 2 - k) hj
  simp only [sumABelow_mirror, sumBAbove_mirror, e1, e2]
  constructor
  · intro ha hb
    have := h1 (by simpa using hb) (by simpa using ha)
    omega
  · intro ha hb
    have := h2 (by simpa using hb) (by simpa using ha)
    omega

/-- Principle 3 profile: every voter places the second set (`Fin b`) entirely above the first. -/
def concatProfile {n a b : ℕ} (P : Profile n a) (Q : Profile n b) : Profile n (a + b) :=
  fun r => finSumFinEquiv.symm.trans ((Equiv.sumCongr (P r) (Q r)).trans finSumFinEquiv)

theorem concat_castAdd {n a b : ℕ} (P : Profile n a) (Q : Profile n b) (r : Fin n) (i : Fin a) :
    concatProfile P Q r (Fin.castAdd b i) = Fin.castAdd b (P r i) := by
  simp [concatProfile]

theorem concat_natAdd {n a b : ℕ} (P : Profile n a) (Q : Profile n b) (r : Fin n) (j : Fin b) :
    concatProfile P Q r (Fin.natAdd a j) = Fin.natAdd a (Q r j) := by
  simp [concatProfile]

theorem score_castAdd {n a b : ℕ} (P : Profile n a) (Q : Profile n b) (i : Fin a) :
    bordaScore (concatProfile P Q) (Fin.castAdd b i) = bordaScore P i := by
  simp [bordaScore, concat_castAdd]

theorem score_natAdd {n a b : ℕ} (P : Profile n a) (Q : Profile n b) (j : Fin b) :
    bordaScore (concatProfile P Q) (Fin.natAdd a j) = bordaScore Q j + n * a := by
  simp only [bordaScore, concat_natAdd, Fin.val_natAdd]
  rw [Finset.sum_congr rfl (fun r _ => show a + (Q r j : ℕ) + 1 = ((Q r j : ℕ) + 1) + a by ring),
    Finset.sum_add_distrib]
  simp

theorem score_le {n a : ℕ} (P : Profile n a) (i : Fin a) : bordaScore P i ≤ n * a := by
  unfold bordaScore
  calc ∑ r, ((P r i : ℕ) + 1) ≤ ∑ _r : Fin n, a :=
        Finset.sum_le_sum fun r _ => (P r i).isLt
    _ = n * a := by simp

theorem card_level_concat_left {n a b : ℕ} (hn : 1 ≤ n) (P : Profile n a) (Q : Profile n b)
    (s : ℕ) (hs : s ≤ n * a) :
    (univ.filter (fun z => bordaScore (concatProfile P Q) z = s)).card =
      (univ.filter (fun z => bordaScore P z = s)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp only [score_castAdd, score_natAdd]
  have : ∀ j : Fin b, (if bordaScore Q j + n * a = s then 1 else 0) = 0 := fun j => by
    have : 1 ≤ bordaScore Q j := by
      unfold bordaScore
      calc 1 ≤ ∑ _r : Fin n, 1 := by simpa using hn
        _ ≤ _ := Finset.sum_le_sum fun r _ => by omega
    rw [if_neg (by omega)]
  simp [this]

theorem card_level_concat_right {n a b : ℕ} (P : Profile n a) (Q : Profile n b)
    (s : ℕ) (hs : 1 ≤ s) :
    (univ.filter (fun z => bordaScore (concatProfile P Q) z = s + n * a)).card =
      (univ.filter (fun z => bordaScore Q z = s)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_add]
  simp only [score_castAdd, score_natAdd, add_left_inj]
  have : ∀ i : Fin a, (if bordaScore P i = s + n * a then 1 else 0) = 0 := fun i => by
    have := score_le P i
    rw [if_neg (by omega)]
  simp [this]

theorem one_le_score {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m) (z : Fin m) : 1 ≤ bordaScore P z := by
  unfold bordaScore
  calc 1 ≤ ∑ _r : Fin n, 1 := by simpa using hn
    _ ≤ _ := Finset.sum_le_sum fun r _ => by omega

theorem sort_union_of_lt (s t : Finset ℕ) (h : ∀ x ∈ s, ∀ y ∈ t, x < y) :
    (s ∪ t).sort (· ≤ ·) = s.sort (· ≤ ·) ++ t.sort (· ≤ ·) := by
  have hnd : (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).Nodup :=
    List.nodup_append.2 ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, fun x hx y hy =>
      (h x ((Finset.mem_sort _).1 hx) y ((Finset.mem_sort _).1 hy)).ne⟩
  have hpw : (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).Pairwise (· ≤ ·) :=
    List.pairwise_append.2 ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, fun x hx y hy =>
      (h x ((Finset.mem_sort _).1 hx) y ((Finset.mem_sort _).1 hy)).le⟩
  have hfs : (s.sort (· ≤ ·) ++ t.sort (· ≤ ·)).toFinset = s ∪ t := by
    rw [List.toFinset_append, Finset.sort_toFinset, Finset.sort_toFinset]
  rw [← hfs]
  exact (List.toFinset_sort _ hnd).2 hpw

theorem image_concat {n a b : ℕ} (P : Profile n a) (Q : Profile n b) :
    univ.image (bordaScore (concatProfile P Q)) =
      univ.image (bordaScore P) ∪ (univ.image (bordaScore Q)).map (addRightEmbedding (n * a)) := by
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
    addRightEmbedding_apply]
  constructor
  · rintro ⟨z, rfl⟩
    induction z using Fin.addCases with
    | left i => exact Or.inl ⟨i, (score_castAdd P Q i).symm⟩
    | right j => exact Or.inr ⟨_, ⟨j, rfl⟩, (score_natAdd P Q j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact ⟨Fin.castAdd b i, score_castAdd P Q i⟩
    · exact ⟨Fin.natAdd a j, score_natAdd P Q j⟩

theorem pattern_concat {n a b : ℕ} (hn : 1 ≤ n) (P : Profile n a) (Q : Profile n b) :
    pattern (concatProfile P Q) = pattern P ++ pattern Q := by
  unfold pattern
  rw [image_concat, sort_union_of_lt, List.map_append]
  · congr 1
    · refine List.map_congr_left fun s hs => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 hs)
      exact card_level_concat_left hn P Q _ (score_le P i)
    · rw [← Finset.map_sort (addRightEmbedding (n * a)) _ (· ≤ ·) (· ≤ ·)
        (fun x _ y _ => by simp only [addRightEmbedding_apply, add_le_add_iff_right]),
        List.map_map]
      refine List.map_congr_left fun s hs => ?_
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 hs)
      exact card_level_concat_right P Q _ (one_le_score hn Q j)
  · intro x hx y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy'
    have h1 := score_le P i
    have h2 := one_le_score hn Q j
    simp only [addRightEmbedding_apply]
    omega

/-- Principle 3 of Kelly and Qi: concatenation of attainable patterns. -/
theorem attainable_append {n : ℕ} (hn : 1 ≤ n) {L L' : List ℕ} (h : Attainable n L)
    (h' : Attainable n L') : Attainable n (L ++ L') := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨Q, hQ⟩ := h'
  unfold Attainable
  rw [List.sum_append]
  exact ⟨concatProfile P Q, by rw [pattern_concat hn, hP, hQ]⟩

theorem attainable_nil (n : ℕ) : Attainable n [] := by
  show ∃ P : Profile n 0, pattern P = []
  refine ⟨fun _ => Equiv.refl _, ?_⟩
  unfold pattern
  rw [Finset.univ_eq_empty, Finset.image_empty, Finset.sort_empty]
  rfl

/-- A single level of size `x ≥ 1` with two voters: a ballot and its reverse tie everything. -/
theorem attainable_two_singleton (x : ℕ) (hx : 0 < x) : Attainable 2 [x] := by
  show ∃ P : Profile 2 x, pattern P = [x]
  refine ⟨addPair (fun i => Fin.elim0 i) (Equiv.refl _), ?_⟩
  have hS : ∀ z, bordaScore (addPair (fun i => Fin.elim0 i) (Equiv.refl (Fin x))) z = x + 1 := by
    intro z
    rw [bordaScore_addPair]
    simp [bordaScore]
  rw [pattern_eq_of_scores _ (fun _ => x + 1) hS [x + 1] (List.nodup_singleton _)
    (List.pairwise_singleton _ _) ?_]
  · simp
  · have : (univ : Finset (Fin x)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hx⟩⟩
    rw [Finset.image_const this]
    simp

theorem attainable_two (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) : Attainable 2 L := by
  induction L with
  | nil => exact attainable_nil 2
  | cons a L ih =>
    have := attainable_append (by norm_num) (attainable_two_singleton a (hpos a List.mem_cons_self))
      (ih fun x hx => hpos x (List.mem_cons_of_mem a hx))
    simpa using this

/-- Theorem 1 of Kelly and Qi (2016): with an even number `n ≥ 2` of voters every pattern is
attainable. -/
theorem attainable_of_even (n : ℕ) (hn : Even n) (hn2 : 2 ≤ n) (L : List ℕ)
    (hpos : ∀ x ∈ L, 0 < x) : Attainable n L := by
  obtain ⟨k, rfl⟩ := hn
  have := attainable_add_two_mul (attainable_two L hpos) (k - 1)
  rwa [show 2 + 2 * (k - 1) = k + k by omega] at this

end KarpovKarabekyan2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open KarpovKarabekyan2026 in
theorem solution (n : ℕ) (hn : Odd n) (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) :
    listGcd L ∣ n * (L.sum * (L.sum + 1) / 2) ↔
      (∃ x ∈ L, Odd x) ∨ ((∀ x ∈ L, Even x) ∧ Even (index L)) := by
  apply KarpovKarabekyan2026.gcd_dvd_iff_of_odd_arch <;> assumption
