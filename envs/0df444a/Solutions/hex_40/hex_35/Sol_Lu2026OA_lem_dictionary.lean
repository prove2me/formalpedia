-- Prove2me | solution 1 for Lu2026OA.lem_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:51:41.124684+00:00
-- url     : https://prove2.me/submissions/d25c4cf6-257c-413c-84c6-2cc25ba0e36f

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Lu2026OA

/-- A decidable sufficient condition for admissibility: `|L| = |G|` and each expression is onto. -/
theorem admissible_of_card {G : Type} [AddCommGroup G] [Fintype G] (L : Finset (Quad G))
    (hc : L.card = Fintype.card G) (hs : ∀ e : Fin 11, ∀ y : G, ∃ q ∈ L, form e q = y) :
    IsAdmissible L := by
  intro e y
  obtain ⟨q, hq, hqy⟩ := hs e y
  refine ⟨q, ⟨hq, hqy⟩, fun q' ⟨hq', hq'y⟩ => ?_⟩
  have hinj := Finset.injOn_of_surjOn_of_card_le (s := L) (t := (Finset.univ : Finset G))
    (form e) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun y _ => by obtain ⟨q, hq, h⟩ := hs e y; exact ⟨q, hq, h⟩)
    (by rw [hc, Finset.card_univ])
  exact hinj hq' hq (hq'y.trans hqy.symm)

/-- `admissible_of_card` with the order of the group given explicitly. -/
theorem admissible_of_card' {G : Type} [AddCommGroup G] [Fintype G] (n : ℕ)
    (hG : Fintype.card G = n) (L : Finset (Quad G))
    (hc : L.card = n) (hs : ∀ e : Fin 11, ∀ y : G, ∃ q ∈ L, form e q = y) :
    IsAdmissible L :=
  admissible_of_card L (hc.trans hG.symm) hs

set_option maxRecDepth 100000 in
theorem adm_5 : IsAdmissible (Lset 5) :=
  admissible_of_card' 15 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_7 : IsAdmissible (Lset 7) :=
  admissible_of_card' 21 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_11 : IsAdmissible (Lset 11) :=
  admissible_of_card' 33 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_13 : IsAdmissible (Lset 13) :=
  admissible_of_card' 39 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_17 : IsAdmissible (Lset 17) :=
  admissible_of_card' 51 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_19 : IsAdmissible (Lset 19) :=
  admissible_of_card' 57 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_23 : IsAdmissible (Lset 23) :=
  admissible_of_card' 69 (ZMod.card _) _ (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem adm_25 : IsAdmissible (Lset 25) :=
  admissible_of_card' 75 (ZMod.card _) _ (by decide) (by decide)

theorem construction_small :
    IsAdmissible (Lset 5) ∧ IsAdmissible (Lset 7) ∧ IsAdmissible (Lset 11) ∧
      IsAdmissible (Lset 13) ∧ IsAdmissible (Lset 17) ∧ IsAdmissible (Lset 19) ∧
      IsAdmissible (Lset 23) ∧ IsAdmissible (Lset 25) :=
  ⟨adm_5, adm_7, adm_11, adm_13, adm_17, adm_19, adm_23, adm_25⟩

set_option maxRecDepth 100000 in
theorem example_nine :
    IsAdmissible (closeRS 9 {mkQ 9 0 1 (-1) 0, mkQ 9 2 3 10 8, mkQ 9 4 8 20 6, mkQ 9 6 22 12 8,
      mkQ 9 9 11 14 1}) ∧
    IsAdmissible (closeRS 15 {mkQ 15 0 1 (-1) 0, mkQ 15 17 18 11 2, mkQ 15 15 37 10 14,
      mkQ 15 12 26 14 14, mkQ 15 21 29 7 10, mkQ 15 22 9 25 0, mkQ 15 4 13 39 2,
      mkQ 15 2 3 5 0}) :=
  ⟨admissible_of_card' 27 (ZMod.card _) _ (by decide) (by decide),
    admissible_of_card' 45 (ZMod.card _) _ (by decide) (by decide)⟩

theorem example_21 :
    IsDiffMatrix 4 (fun (i : Fin 4) (j : Fin 21) =>
        ((![![2, 5, 8, 19, 13, 16, 3, 6, 9, 18, 12, 15, 1, 11, 14, 20, 7, 10, 0, 4, 17],
            ![19, 16, 13, 2, 8, 5, 18, 15, 12, 3, 9, 6, 20, 10, 7, 1, 14, 11, 0, 17, 4],
            ![1, 11, 0, 20, 0, 10, 6, 16, 5, 15, 16, 5, 3, 20, 9, 18, 12, 1, 0, 11, 10],
            ![11, 6, 4, 4, 11, 6, 18, 13, 11, 18, 4, 20, 4, 6, 11, 11, 11, 20, 8, 3, 10]] i j : ℕ) :
          ZMod 21)) ∧
    IsAdder (fun (i : Fin 4) (j : Fin 21) =>
        ((![![2, 5, 8, 19, 13, 16, 3, 6, 9, 18, 12, 15, 1, 11, 14, 20, 7, 10, 0, 4, 17],
            ![19, 16, 13, 2, 8, 5, 18, 15, 12, 3, 9, 6, 20, 10, 7, 1, 14, 11, 0, 17, 4],
            ![1, 11, 0, 20, 0, 10, 6, 16, 5, 15, 16, 5, 3, 20, 9, 18, 12, 1, 0, 11, 10],
            ![11, 6, 4, 4, 11, 6, 18, 13, 11, 18, 4, 20, 4, 6, 11, 11, 11, 20, 8, 3, 10]] i j : ℕ) :
          ZMod 21))
      (fun j => ((![16, 4, 10, 11, 17, 5, 18, 6, 12, 9, 15, 3, 7, 2, 1, 20, 19, 14, 13, 0, 8] j : ℕ) :
        ZMod 21)) := by
  unfold IsAdder IsDiffMatrix withAdder
  decide

theorem mod6_of_coprime (s : ℕ) (hcop : Nat.Coprime s 6) : s % 6 = 1 ∨ s % 6 = 5 := by
  have h2 : ¬ 2 ∣ s := fun h => by
    have := Nat.dvd_gcd h (show 2 ∣ 6 by norm_num)
    rw [hcop] at this
    omega
  have h3 : ¬ 3 ∣ s := fun h => by
    have := Nat.dvd_gcd h (show 3 ∣ 6 by norm_num)
    rw [hcop] at this
    omega
  omega

theorem lam_sq (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) : lam s * lam s = 1 := by
  unfold lam
  split_ifs with h
  · obtain ⟨k, hk⟩ : 3 ∣ s + 2 := by omega
    have h0 : ((s * (s + 2) : ℕ) : ZMod (3 * s)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨k, by rw [hk]; ring⟩
    push_cast at h0
    linear_combination h0
  · have h5 : s % 6 = 5 := by have := mod6_of_coprime s hcop; omega
    obtain ⟨k, hk⟩ : 3 ∣ s - 2 := by omega
    have h0 : ((s * (s - 2) : ℕ) : ZMod (3 * s)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨k, by rw [hk]; ring⟩
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h0
    push_cast at h0
    linear_combination h0

theorem lem_necessary_card {G : Type} [AddCommGroup G] [Fintype G] (hG : 2 ≤ Fintype.card G)
    (D : Fin 4 → G → G) (hD : IsDiffMatrix 4 D) : 4 ≤ Fintype.card G := by
  obtain ⟨j₀⟩ : Nonempty G := ⟨0⟩
  obtain ⟨j₁, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) j₀
  have hinj : Function.Injective fun h : Fin 4 => D h j₁ - D h j₀ := by
    intro h l hhl
    by_contra hne
    apply hj
    apply (hD h l hne).1
    simp only at hhl ⊢
    exact sub_eq_sub_iff_sub_eq_sub.mp hhl
  simpa using Fintype.card_le_of_injective _ hinj

theorem lem_product (G₁ G₂ : Type) [AddCommGroup G₁] [AddCommGroup G₂]
    (h₁ : HasDMAdder G₁) (h₂ : HasDMAdder G₂) : HasDMAdder (G₁ × G₂) := by
  obtain ⟨D₁, w₁, hD₁, hw₁, hA₁⟩ := h₁
  obtain ⟨D₂, w₂, hD₂, hw₂, hA₂⟩ := h₂
  refine ⟨fun i j => (D₁ i j.1, D₂ i j.2), fun j => (w₁ j.1, w₂ j.2), ?_, ?_, ?_⟩
  · intro h l hhl
    have := (hD₁ h l hhl).prodMap (hD₂ h l hhl)
    convert this using 1
    funext j
    rfl
  · exact hw₁.prodMap hw₂
  · intro h l hhl
    have := (hA₁ h l hhl).prodMap (hA₂ h l hhl)
    convert this using 1
    funext j
    simp only [withAdder, Prod.map]
    split_ifs <;> rfl

theorem lem_field (F : Type) [Field F] [Fintype F] (hF : 4 ≤ Fintype.card F) :
    HasDMAdder F := by
  classical
  have hcard : 2 ≤ (Finset.univ \ ({0, 1, -1} : Finset F)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    by_cases h4 : Fintype.card F = 4
    · have h2 : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr (by omega)
      have hneg : (-1 : F) = 1 := neg_one_eq_one_iff.mpr h2
      have hset : ({0, 1, -1} : Finset F) = {0, 1} := by rw [hneg]; simp
      have : ({0, 1, -1} : Finset F).card ≤ 2 := by
        rw [hset]
        exact Finset.card_le_two
      omega
    · have : ({0, 1, -1} : Finset F).card ≤ 3 := Finset.card_le_three
      omega
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hcard
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hc₁ hc₂
  obtain ⟨h10, h11, h1m⟩ := hc₁
  obtain ⟨h20, h21, h2m⟩ := hc₂
  have key : ∀ (k : Fin 4 → F), Function.Injective k →
      ∀ h l : Fin 4, h ≠ l → Function.Bijective fun t : F => k h * t - k l * t := by
    intro k hk h l hhl
    have hne' : k h - k l ≠ 0 := sub_ne_zero.mpr (fun e => hhl (hk e))
    convert mulLeft_bijective₀ _ hne' using 1
    funext t
    ring
  refine ⟨fun i t => ![0, 1, c₁, c₂] i * t, fun t => t, ?_, Function.bijective_id, ?_⟩
  · apply key
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  · have : withAdder (fun i t => ![0, 1, c₁, c₂] i * t) (fun t => t) =
        fun i t => ![0, 1, c₁ + 1, c₂ + 1] i * t := by
      funext i t
      fin_cases i <;> simp [withAdder] <;> ring
    rw [this]
    apply key
    have e1 : c₁ + 1 ≠ 0 := fun e => h1m (eq_neg_of_add_eq_zero_left e)
    have e2 : c₂ + 1 ≠ 0 := fun e => h2m (eq_neg_of_add_eq_zero_left e)
    have e3 : c₁ + 1 ≠ 1 := fun e => h10 (by linear_combination e)
    have e4 : c₂ + 1 ≠ 1 := fun e => h20 (by linear_combination e)
    have e5 : c₁ + 1 ≠ c₂ + 1 := fun e => hne (by linear_combination e)
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

theorem bij_subtype_iff {G : Type} [AddCommGroup G] (L : Finset (Quad G)) (g : G ≃ G)
    (F : Quad G → G) (f : L → G) (hf : ∀ q : L, f q = g (F q.1)) :
    Function.Bijective f ↔ ∀ y, ∃! q, q ∈ L ∧ F q = y := by
  have hfe : f = g ∘ (fun q : L => F q.1) := funext hf
  rw [hfe, Equiv.comp_bijective, Function.bijective_iff_existsUnique]
  refine forall_congr' fun y => ⟨?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, h1, h2⟩
    refine ⟨q, ⟨hq, h1⟩, ?_⟩
    rintro q' ⟨hq', h'⟩
    exact congrArg Subtype.val (h2 ⟨q', hq'⟩ h')
  · rintro ⟨q, ⟨hq, h1⟩, h2⟩
    refine ⟨⟨q, hq⟩, h1, ?_⟩
    rintro ⟨q', hq'⟩ h'
    exact Subtype.ext (h2 q' ⟨hq', h'⟩)

/-- Doubling is a bijection of a finite abelian group of odd order. -/
noncomputable def dbl {G : Type} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G)) :
    G ≃ G :=
  nsmulCoprime (n := 2) (by
    rw [Nat.card_eq_fintype_card]; exact Nat.Coprime.symm (Nat.coprime_two_left.mpr hodd))

theorem dbl_apply {G : Type} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G)) (y : G) :
    dbl hodd y = y + y := by
  simp [dbl, two_nsmul]

theorem lem_dictionary_arch {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (L : Finset (Quad G)) :
    (IsDiffMatrix 4 (fun i (q : L) => colOf q.1 i) ∧
        IsAdder (fun i (q : L) => colOf q.1 i) (fun q => adderOf q.1)) ↔ IsAdmissible L := by
  set d := dbl hodd
  set n := Equiv.neg G
  set dn := d.trans n
  constructor
  · rintro ⟨hD, hw, hDw⟩ e
    fin_cases e
    · exact (bij_subtype_iff L d (form 0) _ (fun q => by
        simp [d, dbl_apply, colOf, form])).1 (hD 0 1 (by decide))
    · exact (bij_subtype_iff L dn (form 1) _ (fun q => by
        simp [dn, d, n, dbl_apply, colOf, form]; abel)).1 (hD 2 3 (by decide))
    · exact (bij_subtype_iff L d (form 2) _ (fun q => by
        simp [d, dbl_apply, adderOf, form])).1 hw
    · exact (bij_subtype_iff L n (form 3) _ (fun q => by
        simp [n, colOf, form, withAdder, adderOf]; abel)).1 (hDw 1 3 (by decide))
    · exact (bij_subtype_iff L n (form 4) _ (fun q => by
        simp [n, colOf, form]; abel)).1 (hD 1 3 (by decide))
    · exact (bij_subtype_iff L n (form 5) _ (fun q => by
        simp [n, colOf, form, withAdder, adderOf]; abel)).1 (hDw 1 2 (by decide))
    · exact (bij_subtype_iff L n (form 6) _ (fun q => by
        simp [n, colOf, form]; abel)).1 (hD 1 2 (by decide))
    · exact (bij_subtype_iff L n (form 7) _ (fun q => by
        simp [n, colOf, form, withAdder, adderOf]; abel)).1 (hDw 0 3 (by decide))
    · exact (bij_subtype_iff L n (form 8) _ (fun q => by
        simp [n, colOf, form]; abel)).1 (hD 0 3 (by decide))
    · exact (bij_subtype_iff L n (form 9) _ (fun q => by
        simp [n, colOf, form, withAdder, adderOf]; abel)).1 (hDw 0 2 (by decide))
    · exact (bij_subtype_iff L n (form 10) _ (fun q => by
        simp [n, colOf, form]; abel)).1 (hD 0 2 (by decide))
  · intro hA
    have B : ∀ (g : G ≃ G) (e : Fin 11) (f : L → G), (∀ q : L, f q = g (form e q.1)) →
        Function.Bijective f := fun g e f hf => (bij_subtype_iff L g (form e) f hf).2 (hA e)
    refine ⟨?_, ?_, ?_⟩
    · intro h l hhl
      fin_cases h <;> fin_cases l <;> simp at hhl
      · exact B d 0 _ (fun q => by simp [d, dbl_apply, colOf, form])
      · exact B n 10 _ (fun q => by simp [n, colOf, form]; abel)
      · exact B n 8 _ (fun q => by simp [n, colOf, form]; abel)
      · exact B dn 0 _ (fun q => by simp [dn, d, n, dbl_apply, colOf, form]; abel)
      · exact B n 6 _ (fun q => by simp [n, colOf, form]; abel)
      · exact B n 4 _ (fun q => by simp [n, colOf, form]; abel)
      · exact B (Equiv.refl G) 10 _ (fun q => by simp [colOf, form]; abel)
      · exact B (Equiv.refl G) 6 _ (fun q => by simp [colOf, form]; abel)
      · exact B dn 1 _ (fun q => by simp [dn, d, n, dbl_apply, colOf, form]; abel)
      · exact B (Equiv.refl G) 8 _ (fun q => by simp [colOf, form]; abel)
      · exact B (Equiv.refl G) 4 _ (fun q => by simp [colOf, form]; abel)
      · exact B d 1 _ (fun q => by simp [d, dbl_apply, colOf, form])
    · exact B d 2 _ (fun q => by simp [d, dbl_apply, adderOf, form])
    · intro h l hhl
      fin_cases h <;> fin_cases l <;> simp at hhl
      · exact B d 0 _ (fun q => by simp [d, dbl_apply, colOf, form, withAdder])
      · exact B n 9 _ (fun q => by simp [n, colOf, form, withAdder, adderOf]; abel)
      · exact B n 7 _ (fun q => by simp [n, colOf, form, withAdder, adderOf]; abel)
      · exact B dn 0 _ (fun q => by simp [dn, d, n, dbl_apply, colOf, form, withAdder]; abel)
      · exact B n 5 _ (fun q => by simp [n, colOf, form, withAdder, adderOf]; abel)
      · exact B n 3 _ (fun q => by simp [n, colOf, form, withAdder, adderOf]; abel)
      · exact B (Equiv.refl G) 9 _ (fun q => by simp [colOf, form, withAdder, adderOf]; abel)
      · exact B (Equiv.refl G) 5 _ (fun q => by simp [colOf, form, withAdder, adderOf]; abel)
      · exact B dn 1 _ (fun q => by simp [dn, d, n, dbl_apply, colOf, form, withAdder]; abel)
      · exact B (Equiv.refl G) 7 _ (fun q => by simp [colOf, form, withAdder, adderOf]; abel)
      · exact B (Equiv.refl G) 3 _ (fun q => by simp [colOf, form, withAdder, adderOf]; abel)
      · exact B d 1 _ (fun q => by simp [d, dbl_apply, colOf, form, withAdder])

/-- From an admissible set over a group of odd order, a four-row difference matrix with an adder,
with columns indexed by `G` itself (Lemma 3.3 plus re-indexing by `x₀`). -/
theorem dm_of_admissible {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (L : Finset (Quad G)) (hL : IsAdmissible L) :
    HasDMAdder G := by
  obtain ⟨hD, hw, hDw⟩ := (lem_dictionary_arch hodd L).2 hL
  have hx : Function.Bijective (fun q : L => q.1.1) :=
    (bij_subtype_iff L (Equiv.refl G) (form 0) _ (fun q => by simp [form])).2 (hL 0)
  set e : G ≃ L := (Equiv.ofBijective _ hx).symm
  refine ⟨fun i g => colOf (e g).1 i, fun g => adderOf (e g).1, ?_, ?_, ?_⟩
  · intro h l hhl
    exact (Equiv.bijective_comp e _).2 (hD h l hhl)
  · exact (Equiv.bijective_comp e _).2 hw
  · intro h l hhl
    have := (Equiv.bijective_comp e _).2 (hDw h l hhl)
    simpa [withAdder] using this

/-- Theorem 3.1 for `v = 15, 21, 33, 39`. -/
theorem dm_small :
    HasDMAdder (ZMod (3 * 5)) ∧ HasDMAdder (ZMod (3 * 7)) ∧ HasDMAdder (ZMod (3 * 11)) ∧
      HasDMAdder (ZMod (3 * 13)) :=
  ⟨dm_of_admissible (by rw [ZMod.card]; decide) _ adm_5,
    dm_of_admissible (by rw [ZMod.card]; decide) _ adm_7,
    dm_of_admissible (by rw [ZMod.card]; decide) _ adm_11,
    dm_of_admissible (by rw [ZMod.card]; decide) _ adm_13⟩

/-- Section 3 reduction: Theorem 3.1 follows from the admissibility of Construction 3.4 via
Lemma 3.3. -/
theorem dm_of_construction
    (hC : ∀ s : ℕ, 5 ≤ s → Nat.Coprime s 6 → IsAdmissible (Lset s)) :
    ∀ s : ℕ, 5 ≤ s → Nat.Coprime s 6 → HasDMAdder (ZMod (3 * s)) := by
  intro s hs hcop
  have : NeZero (3 * s) := ⟨by omega⟩
  have h2 : Nat.Coprime s 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hcop
  have hodd : Odd (3 * s) := Odd.mul (by decide) (Nat.coprime_two_right.mp h2)
  exact dm_of_admissible (by rw [ZMod.card]; exact hodd) _ (hC s hs hcop)

end Lu2026OA



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Lu2026OA in
theorem solution {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (L : Finset (Quad G)) :
    (IsDiffMatrix 4 (fun i (q : L) => colOf q.1 i) ∧
        IsAdder (fun i (q : L) => colOf q.1 i) (fun q => adderOf q.1)) ↔ IsAdmissible L := by
  apply Lu2026OA.lem_dictionary_arch <;> assumption
