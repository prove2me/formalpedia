-- Prove2me | Definitions.hex_33.hex_7e.Def_HRC_MEAS1
-- name    : HRC_MEAS1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:59:40.329372+00:00
-- url     : https://prove2.me/theorems/337e5a7e-905f-5d01-b318-9cbf576d9758
-- title:
--   Hypergraph recovery library, part MEAS1 (measurement registers)
-- statement:
--   Part `HRC_MEAS1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component MEAS (measurement registers).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. Measurement registers of the sketch: the Boolean Möbius calculus for set functions, the odd-characteristic registers of Proposition 2.1, the characteristic-two modular lifting of Lemma A.1, computable fragment updates over vertex lists, and the (FC) identity used by Theorem A.6.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.MEAS.Mobius`: MEAS/Mobius — Boolean Möbius calculus for set functions
--
--   - `Solutions.MEAS.Odd`: MEAS/Odd — Proposition 2.1 measurement registers (characteristic `0` or `> r`)
--
--   - `Solutions.MEAS.Lift`: MEAS/Lift — Lemma A.1: modular lifting in characteristic two
--
--   - `Solutions.MEAS.Comp`: MEAS/Comp — computable fragment updates over vertex lists
--
--   - `Solutions.MEAS.FC`: MEAS/FC — the (FC) identity of Theorem A.6
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Proposition 2.1, Lemma A.1, Theorem A.6

import Mathlib

section
namespace HypRecov.MEAS
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [DecidableEq α]
section AddGroup
variable {M : Type*} [AddCommGroup M]
def mob (f : Finset α → M) (B : Finset α) : M :=
  ∑ C ∈ B.powerset, ((-1 : ℤ) ^ (B \ C).card) • f C
def DegLE (f : Finset α → M) (q : ℕ) : Prop :=
  ∀ B : Finset α, q < B.card → mob f B = 0
theorem sum_interval {N : Type*} [AddCommMonoid N] (D B : Finset α) (hDB : D ⊆ B)
    (g : Finset α → N) :
    ∑ C ∈ B.powerset.filter (D ⊆ ·), g C = ∑ T ∈ (B \ D).powerset, g (D ∪ T) := by
  symm
  refine Finset.sum_nbij' (fun T => D ∪ T) (fun C => C \ D) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powerset] at hT ⊢
    exact ⟨union_subset hDB (hT.trans sdiff_subset), subset_union_left⟩
  · intro C hC
    simp only [mem_coe, mem_filter, mem_powerset] at hC ⊢
    exact sdiff_subset_sdiff hC.1 le_rfl
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powerset] at hT
    exact union_sdiff_cancel_left (disjoint_of_subset_right hT disjoint_sdiff)
  · intro C hC
    simp only [mem_coe, mem_filter, mem_powerset] at hC
    exact union_sdiff_of_subset hC.2
  · intro T _
    rfl
theorem neg_one_pow_sdiff (X T : Finset α) (hT : T ⊆ X) :
    (-1 : ℤ) ^ (X \ T).card = (-1) ^ X.card * (-1) ^ T.card := by
  rw [← card_sdiff_add_card_eq_card hT, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp
theorem sum_sign_low (D B : Finset α) (hDB : D ⊆ B) :
    ∑ C ∈ B.powerset.filter (D ⊆ ·), ((-1 : ℤ) ^ (C \ D).card) = if D = B then 1 else 0 := by
  rw [sum_interval D B hDB]
  have h : ∀ T ∈ (B \ D).powerset, (-1 : ℤ) ^ ((D ∪ T) \ D).card = (-1) ^ T.card := by
    intro T hT
    rw [mem_powerset] at hT
    rw [union_sdiff_cancel_left (disjoint_of_subset_right hT disjoint_sdiff)]
  rw [sum_congr rfl h, sum_powerset_neg_one_pow_card]
  by_cases hD : D = B
  · subst hD; simp
  · have : B \ D ≠ ∅ := by
      intro h0
      exact hD (Subset.antisymm hDB (sdiff_eq_empty_iff_subset.mp h0))
    simp [this, hD]
theorem sum_sign_high (D B : Finset α) (hDB : D ⊆ B) :
    ∑ C ∈ B.powerset.filter (D ⊆ ·), ((-1 : ℤ) ^ (B \ C).card) = if D = B then 1 else 0 := by
  rw [sum_interval D B hDB]
  have h : ∀ T ∈ (B \ D).powerset,
      (-1 : ℤ) ^ (B \ (D ∪ T)).card = (-1) ^ (B \ D).card * (-1) ^ T.card := by
    intro T hT
    rw [mem_powerset] at hT
    have e : B \ (D ∪ T) = (B \ D) \ T := by ext x; simp only [mem_sdiff, mem_union]; tauto
    rw [e, neg_one_pow_sdiff _ _ hT]
  rw [sum_congr rfl h, ← mul_sum, sum_powerset_neg_one_pow_card]
  by_cases hD : D = B
  · subst hD; simp
  · have : B \ D ≠ ∅ := by
      intro h0
      exact hD (Subset.antisymm hDB (sdiff_eq_empty_iff_subset.mp h0))
    simp [this, hD]
theorem powerset_swap (C : Finset α) (B D : Finset α) :
    B ∈ C.powerset ∧ D ∈ B.powerset ↔ B ∈ C.powerset.filter (D ⊆ ·) ∧ D ∈ C.powerset := by
  simp only [mem_powerset, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
  · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
theorem mob_inversion (f : Finset α → M) (C : Finset α) :
    ∑ B ∈ C.powerset, mob f B = f C := by
  unfold mob
  rw [Finset.sum_comm' (powerset_swap C)]
  have h : ∀ D ∈ C.powerset,
      ∑ B ∈ C.powerset.filter (D ⊆ ·), ((-1 : ℤ) ^ (B \ D).card) • f D =
        if D = C then f D else 0 := by
    intro D hD
    rw [← sum_smul, sum_sign_low D C (mem_powerset.mp hD)]
    split_ifs <;> simp
  rw [sum_congr rfl h, sum_ite_eq']
  simp
theorem mob_eq_of_sum (f c : Finset α → M) (B : Finset α)
    (h : ∀ C ∈ B.powerset, f C = ∑ D ∈ C.powerset, c D) : mob f B = c B := by
  unfold mob
  rw [sum_congr rfl (fun C hC => by rw [h C hC, smul_sum])]
  rw [Finset.sum_comm' (powerset_swap B)]
  have h2 : ∀ D ∈ B.powerset,
      ∑ C ∈ B.powerset.filter (D ⊆ ·), ((-1 : ℤ) ^ (B \ C).card) • c D =
        if D = B then c D else 0 := by
    intro D hD
    rw [← sum_smul, sum_sign_high D B (mem_powerset.mp hD)]
    split_ifs <;> simp
  rw [sum_congr rfl h2, sum_ite_eq']
  simp
theorem degLE_iff (f : Finset α → M) (q : ℕ) :
    DegLE f q ↔ ∃ c : Finset α → M, (∀ B : Finset α, q < B.card → c B = 0) ∧
      ∀ C, f C = ∑ B ∈ C.powerset, c B := by
  constructor
  · intro hf
    exact ⟨mob f, hf, fun C => (mob_inversion f C).symm⟩
  · rintro ⟨c, hc, hfc⟩ B hB
    rw [mob_eq_of_sum f c B (fun C _ => hfc C)]
    exact hc B hB
theorem sum_mob_filter (f : Finset α → M) (q : ℕ) (hf : DegLE f q) (C : Finset α) :
    ∑ B ∈ C.powerset.filter (fun B => B.card ≤ q), mob f B = f C := by
  rw [← mob_inversion f C, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rfl
  · exact (hf B (by omega)).symm
theorem DegLE.mono {f : Finset α → M} {q q' : ℕ} (hf : DegLE f q) (h : q ≤ q') : DegLE f q' :=
  fun B hB => hf B (by omega)
theorem mob_map {N : Type*} [AddCommGroup N] (φ : M →+ N) (f : Finset α → M) (B : Finset α) :
    mob (fun C => φ (f C)) B = φ (mob f B) := by
  unfold mob
  rw [map_sum]
  refine sum_congr rfl fun C _ => ?_
  rw [map_zsmul]
theorem DegLE.map {N : Type*} [AddCommGroup N] (φ : M →+ N) {f : Finset α → M} {q : ℕ}
    (hf : DegLE f q) : DegLE (fun C => φ (f C)) q := by
  intro B hB
  rw [mob_map, hf B hB, map_zero]
theorem mob_add (f g : Finset α → M) (B : Finset α) :
    mob (fun C => f C + g C) B = mob f B + mob g B := by
  unfold mob
  rw [← sum_add_distrib]
  exact sum_congr rfl fun C _ => smul_add _ _ _
theorem mob_neg (f : Finset α → M) (B : Finset α) :
    mob (fun C => - f C) B = - mob f B := by
  unfold mob
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun C _ => smul_neg _ _
theorem mob_sum {ι : Type*} (s : Finset ι) (f : ι → Finset α → M) (B : Finset α) :
    mob (fun C => ∑ i ∈ s, f i C) B = ∑ i ∈ s, mob (f i) B := by
  unfold mob
  rw [sum_comm]
  exact sum_congr rfl fun C _ => smul_sum
theorem mob_zsmul (z : ℤ) (f : Finset α → M) (B : Finset α) :
    mob (fun C => z • f C) B = z • mob f B :=
  mob_map (zsmulAddGroupHom z) f B
theorem DegLE.add {f g : Finset α → M} {q : ℕ} (hf : DegLE f q) (hg : DegLE g q) :
    DegLE (fun C => f C + g C) q := by
  intro B hB; rw [mob_add, hf B hB, hg B hB, add_zero]
theorem DegLE.neg {f : Finset α → M} {q : ℕ} (hf : DegLE f q) : DegLE (fun C => - f C) q := by
  intro B hB; rw [mob_neg, hf B hB, neg_zero]
theorem DegLE.sub {f g : Finset α → M} {q : ℕ} (hf : DegLE f q) (hg : DegLE g q) :
    DegLE (fun C => f C - g C) q := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this
theorem DegLE.sum {ι : Type*} (s : Finset ι) {f : ι → Finset α → M} {q : ℕ}
    (hf : ∀ i ∈ s, DegLE (f i) q) : DegLE (fun C => ∑ i ∈ s, f i C) q := by
  intro B hB
  rw [mob_sum]
  exact sum_eq_zero fun i hi => hf i hi B hB
theorem DegLE.zsmul (z : ℤ) {f : Finset α → M} {q : ℕ} (hf : DegLE f q) :
    DegLE (fun C => z • f C) q := hf.map (zsmulAddGroupHom z)
theorem degLE_const (m : M) : DegLE (fun _ : Finset α => m) 0 := by
  rw [degLE_iff]
  refine ⟨fun B => if B = ∅ then m else 0, fun B hB => ?_, fun C => ?_⟩
  · dsimp only; rw [if_neg]; intro h; subst h; simp at hB
  · rw [sum_ite_eq']; simp
theorem degLE_zero_fun (q : ℕ) : DegLE (fun _ : Finset α => (0 : M)) q :=
  (degLE_const (0 : M)).mono (Nat.zero_le q)
end AddGroup
section Ring
variable {R : Type*} [CommRing R]
theorem DegLE.smul {f : Finset α → R} {q : ℕ} (a : R) (hf : DegLE f q) :
    DegLE (fun C => a * f C) q := hf.map (AddMonoidHom.mulLeft a)
theorem degLE_indicator (v : α) : DegLE (fun C : Finset α => if v ∈ C then (1 : R) else 0) 1 := by
  rw [degLE_iff]
  refine ⟨fun B => if B = {v} then 1 else 0, fun B hB => ?_, fun C => ?_⟩
  · dsimp only; rw [if_neg]; intro h; subst h; simp at hB
  · rw [sum_ite_eq']; simp
theorem DegLE.mul {f g : Finset α → R} {a b : ℕ} (hf : DegLE f a) (hg : DegLE g b) :
    DegLE (fun C => f C * g C) (a + b) := by
  rw [degLE_iff] at hf hg ⊢
  obtain ⟨c, hc, hfc⟩ := hf
  obtain ⟨c', hc', hgc⟩ := hg
  refine ⟨fun D => ∑ p ∈ (D.powerset ×ˢ D.powerset).filter (fun p => p.1 ∪ p.2 = D),
    c p.1 * c' p.2, fun D hD => ?_, fun C => ?_⟩
  · refine sum_eq_zero fun p hp => ?_
    simp only [mem_filter] at hp
    have hcard : D.card ≤ p.1.card + p.2.card := by
      rw [← hp.2]; exact card_union_le _ _
    by_cases h1 : a < p.1.card
    · rw [hc _ h1, zero_mul]
    · rw [hc' _ (by omega), mul_zero]
  · rw [hfc C, hgc C, sum_mul_sum, ← sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to (s := C.powerset ×ˢ C.powerset) (t := C.powerset)
      (g := fun p => p.1 ∪ p.2)]
    · refine sum_congr rfl fun D hD => ?_
      rw [mem_powerset] at hD
      congr 1
      ext p
      simp only [mem_filter, mem_product, mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h3 ▸ subset_union_left, h3 ▸ subset_union_right⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1.trans hD, h2.trans hD⟩, h3⟩
    · intro p hp
      simp only [mem_product, mem_powerset] at hp ⊢
      exact union_subset hp.1 hp.2
theorem DegLE.prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → Finset α → R}
    {d : ι → ℕ} (hf : ∀ i ∈ s, DegLE (f i) (d i)) :
    DegLE (fun C => ∏ i ∈ s, f i C) (∑ i ∈ s, d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (degLE_const (1 : R) : DegLE (fun _ : Finset α => (1 : R)) 0)
  | insert j s hj ih =>
    have h1 := (hf j (mem_insert_self j s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))
    simp only [prod_insert hj, sum_insert hj]
    exact h1
theorem DegLE.pow {f : Finset α → R} {a : ℕ} (hf : DegLE f a) (m : ℕ) :
    DegLE (fun C => f C ^ m) (m * a) := by
  induction m with
  | zero => simpa using (degLE_const (1 : R) : DegLE (fun _ : Finset α => (1 : R)) 0)
  | succ m ih =>
    have := ih.mul hf
    simp only [pow_succ]
    exact this.mono (by rw [Nat.succ_mul])
theorem degLE_additive {M : Type*} [AddCommGroup M] (lam : α → M) :
    DegLE (fun C : Finset α => ∑ v ∈ C, lam v) 1 := by
  rw [degLE_iff]
  refine ⟨fun B => if B.card = 1 then ∑ v ∈ B, lam v else 0, fun B hB => ?_, fun C => ?_⟩
  · dsimp only; rw [if_neg (by omega)]
  · rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]
    simp
theorem degLE_prod_additive (m : ℕ) (lam : ℕ → α → R) :
    DegLE (fun C : Finset α => ∏ i ∈ Finset.range m, ∑ v ∈ C, lam i v) m := by
  have := DegLE.prod (Finset.range m) (f := fun i C => ∑ v ∈ C, lam i v) (d := fun _ => 1)
    (fun i _ => degLE_additive (lam i))
  simpa using this
end Ring
def popcount (j : ℕ) : ℕ := (Nat.digits 2 j).sum
@[simp] theorem popcount_zero : popcount 0 = 0 := by simp [popcount]
theorem popcount_eq (j : ℕ) (hj : 0 < j) : popcount j = j % 2 + popcount (j / 2) := by
  unfold popcount
  rw [Nat.digits_def' (by norm_num) hj, List.sum_cons]
theorem two_pow_popcount_le (j : ℕ) : 2 ^ popcount j ≤ j + 1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · rw [popcount_eq j h, pow_add]
      have h2 := ih (j / 2) (Nat.div_lt_self h (by norm_num))
      have : j % 2 = 0 ∨ j % 2 = 1 := Nat.mod_two_eq_zero_or_one j
      rcases this with h3 | h3 <;> rw [h3]
      · simp; omega
      · have := Nat.div_add_mod j 2
        calc 2 ^ 1 * 2 ^ popcount (j / 2) ≤ 2 * (j / 2 + 1) := by
              simpa using Nat.mul_le_mul_left 2 h2
          _ = j + 1 := by omega
theorem popcount_le_of_add_two_le (j d : ℕ) (h : j + 2 ≤ 2 ^ (d + 1)) : popcount j ≤ d := by
  have h1 := two_pow_popcount_le j
  by_contra hc
  push Not at hc
  have : 2 ^ (d + 1) ≤ 2 ^ popcount j := Nat.pow_le_pow_right (by norm_num) hc
  omega
theorem popcount_le_log (j : ℕ) : popcount j ≤ Nat.log 2 j + 1 := by
  have h1 := two_pow_popcount_le j
  by_contra hc
  push Not at hc
  have h2 : 2 ^ (Nat.log 2 j + 2) ≤ 2 ^ popcount j := Nat.pow_le_pow_right (by norm_num) hc
  have h3 : j < 2 ^ (Nat.log 2 j + 1) := Nat.lt_pow_succ_log_self (by norm_num) j
  have : 2 ^ (Nat.log 2 j + 2) = 2 * 2 ^ (Nat.log 2 j + 1) := by ring
  omega
theorem popcount_le_of_lt_two_mul (j K : ℕ) (h : j < 2 * K) : popcount j ≤ Nat.log 2 K + 1 := by
  apply popcount_le_of_add_two_le
  have h3 : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have : 2 ^ (Nat.log 2 K + 1 + 1) = 2 * 2 ^ (Nat.log 2 K + 1) := by ring
  omega
section CharTwo
variable {R : Type*} [CommRing R] [CharP R 2]
theorem sum_sq_char_two {ι : Type*} (s : Finset ι) (g : ι → R) :
    (∑ i ∈ s, g i) ^ 2 = ∑ i ∈ s, g i ^ 2 := sum_pow_char 2 s g
theorem degLE_alpha_pow (j : ℕ) : ∀ γ : α → R,
    DegLE (fun C : Finset α => (∑ v ∈ C, γ v) ^ j) (popcount j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro γ
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      simpa using (degLE_const (1 : R) : DegLE (fun _ : Finset α => (1 : R)) 0)
    · have hj : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
      have key : ∀ C : Finset α, (∑ v ∈ C, γ v) ^ j =
          (∑ v ∈ C, γ v ^ 2) ^ (j / 2) * (∑ v ∈ C, γ v) ^ (j % 2) := by
        intro C
        rw [← sum_sq_char_two, ← pow_mul]
        conv_lhs => rw [hj]
        rw [pow_add]
      have h1 := ih (j / 2) (Nat.div_lt_self h (by norm_num)) (fun v => γ v ^ 2)
      have h2 : DegLE (fun C : Finset α => (∑ v ∈ C, γ v) ^ (j % 2)) (j % 2) := by
        rcases Nat.mod_two_eq_zero_or_one j with h3 | h3 <;> rw [h3]
        · simpa using (degLE_const (1 : R) : DegLE (fun _ : Finset α => (1 : R)) 0)
        · simpa using (degLE_additive γ)
      have := h1.mul h2
      rw [popcount_eq j h, add_comm]
      simp only [key]
      exact this
theorem degLE_alpha_pow_log (j : ℕ) (γ : α → R) :
    DegLE (fun C : Finset α => (∑ v ∈ C, γ v) ^ j) (Nat.log 2 j + 1) :=
  (degLE_alpha_pow j γ).mono (popcount_le_log j)
theorem degLE_alpha_pow_lt (K j : ℕ) (hj : j < 2 * K) (γ : α → R) :
    DegLE (fun C : Finset α => (∑ v ∈ C, γ v) ^ j) (Nat.log 2 K + 1) :=
  (degLE_alpha_pow j γ).mono (popcount_le_of_lt_two_mul j K hj)
end CharTwo
end HypRecov.MEAS

end
section
namespace HypRecov.MEAS
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [DecidableEq α]
def yOf [Fintype α] (r : ℕ) (z : Finset α → ℤ) (A : Finset α) : ℤ :=
  ∑ e ∈ (univ.powersetCard r).filter (A ⊆ ·), z e
def indF (E : Finset (Finset α)) (e : Finset α) : ℤ := if e ∈ E then 1 else 0
theorem register_swap [Fintype α] {N : Type*} [AddCommGroup N] (q r : ℕ) (z : Finset α → ℤ)
    (g : Finset α → N) :
    ∑ A ∈ univ.powersetCard q, yOf r z A • g A =
      ∑ e ∈ univ.powersetCard r, z e • ∑ A ∈ e.powersetCard q, g A := by
  unfold yOf
  simp only [sum_smul, smul_sum]
  refine Finset.sum_comm' fun A e => ?_
  simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
  tauto
theorem sum_powersetCard_sum_powerset {N : Type*} [AddCommMonoid N] (q : ℕ) (e : Finset α)
    (G : Finset α → N) :
    ∑ A ∈ e.powersetCard q, ∑ B ∈ A.powerset, G B =
      ∑ B ∈ e.powerset.filter (fun B => B.card ≤ q),
        ((e.card - B.card).choose (q - B.card)) • G B := by
  rw [Finset.sum_comm' (t' := e.powerset.filter (fun B => B.card ≤ q))
    (s' := fun B => (e.powersetCard q).filter (B ⊆ ·))]
  · refine Finset.sum_congr rfl fun B hB => ?_
    simp only [mem_filter, mem_powerset] at hB
    rw [Finset.sum_const, card_filter_powersetCard_subset B e q hB.1 hB.2]
  · intro A B
    simp only [mem_powersetCard, mem_powerset, mem_filter]
    constructor
    · rintro ⟨⟨hAe, hAq⟩, hBA⟩
      exact ⟨⟨⟨hAe, hAq⟩, hBA⟩, hBA.trans hAe, hAq ▸ card_le_card hBA⟩
    · rintro ⟨⟨⟨hAe, hAq⟩, hBA⟩, _, _⟩
      exact ⟨⟨hAe, hAq⟩, hBA⟩
section Odd
variable {𝕜 : Type*} [Field 𝕜]
def gOdd (r q : ℕ) (f : Finset α → 𝕜) (A : Finset α) : 𝕜 :=
  ∑ B ∈ A.powerset, mob f B / (((r - B.card).choose (q - B.card) : ℕ) : 𝕜)
theorem choose_cast_ne_zero {b q r : ℕ} (hqr : q ≤ r) (hchar : (r.factorial : 𝕜) ≠ 0) :
    (((r - b).choose (q - b) : ℕ) : 𝕜) ≠ 0 := by
  have h1 : (r - b).choose (q - b) ∣ r.factorial := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.sub_le r b))
    rw [← Nat.choose_mul_factorial_mul_factorial (show q - b ≤ r - b by omega), mul_assoc]
    exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := h1
  intro h0
  apply hchar
  rw [hk, Nat.cast_mul, h0, zero_mul]
theorem sum_gOdd_edge {q r : ℕ} (hqr : q ≤ r) (hchar : (r.factorial : 𝕜) ≠ 0)
    (f : Finset α → 𝕜) (hf : DegLE f q) (e : Finset α) (he : e.card = r) :
    ∑ A ∈ e.powersetCard q, gOdd r q f A = f e := by
  unfold gOdd
  rw [sum_powersetCard_sum_powerset, he, ← sum_mob_filter f q hf e]
  refine sum_congr rfl fun B _ => ?_
  rw [nsmul_eq_mul]
  exact mul_div_cancel₀ _ (choose_cast_ne_zero hqr hchar)
def regOdd [Fintype α] (r q : ℕ) (f : Finset α → 𝕜) (z : Finset α → ℤ) : 𝕜 :=
  ∑ A ∈ univ.powersetCard q, yOf r z A • gOdd r q f A
theorem regOdd_eq [Fintype α] {q r : ℕ} (hqr : q ≤ r) (hchar : (r.factorial : 𝕜) ≠ 0)
    (f : Finset α → 𝕜) (hf : DegLE f q) (z : Finset α → ℤ) :
    regOdd r q f z = ∑ e ∈ univ.powersetCard r, z e • f e := by
  unfold regOdd
  rw [register_swap]
  refine sum_congr rfl fun e he => ?_
  rw [sum_gOdd_edge hqr hchar f hf e (mem_powersetCard.mp he).2]
theorem gOdd_self (r : ℕ) (f : Finset α → 𝕜) (A : Finset α) : gOdd r r f A = f A := by
  unfold gOdd
  rw [← mob_inversion f A]
  refine sum_congr rfl fun B _ => ?_
  rw [Nat.choose_self, Nat.cast_one, div_one]
theorem regOdd_sub [Fintype α] (r q : ℕ) (f : Finset α → 𝕜) (z z' : Finset α → ℤ) :
    regOdd r q f (fun e => z e - z' e) = regOdd r q f z - regOdd r q f z' := by
  unfold regOdd yOf
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← sub_smul, sum_sub_distrib]
theorem sum_indF_smul {N : Type*} [AddCommGroup N] (S E : Finset (Finset α)) (hE : E ⊆ S)
    (F : Finset α → N) : ∑ e ∈ S, indF E e • F e = ∑ e ∈ E, F e := by
  unfold indF
  simp only [ite_smul, one_smul, zero_smul]
  rw [← sum_filter]
  congr 1
  ext e; simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
theorem regOdd_indF [Fintype α] {q r : ℕ} (hqr : q ≤ r) (hchar : (r.factorial : 𝕜) ≠ 0)
    (f : Finset α → 𝕜) (hf : DegLE f q) (E : Finset (Finset α))
    (hE : ∀ e ∈ E, e.card = r) :
    regOdd r q f (indF E) = ∑ e ∈ E, f e := by
  rw [regOdd_eq hqr hchar f hf]
  exact sum_indF_smul _ _ (fun e he => mem_powersetCard.mpr ⟨subset_univ _, hE e he⟩) _
theorem regOdd_sdiff [Fintype α] {q r : ℕ} (hqr : q ≤ r) (hchar : (r.factorial : 𝕜) ≠ 0)
    (f : Finset α → 𝕜) (hf : DegLE f q) (E D : Finset (Finset α))
    (hE : ∀ e ∈ E, e.card = r) (hDE : D ⊆ E) :
    regOdd r q f (indF (E \ D)) = regOdd r q f (indF E) - ∑ e ∈ D, f e := by
  rw [regOdd_indF hqr hchar f hf E hE,
    regOdd_indF hqr hchar f hf (E \ D) (fun e he => hE e (mem_sdiff.mp he).1),
    eq_sub_iff_add_eq, sum_sdiff hDE]
end Odd
end HypRecov.MEAS

end
section
namespace HypRecov.MEAS
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
def v2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m ≠ 0 ∧ m % 2 = 0 then v2Aux f (m / 2) + 1 else 0
def v2 (m : ℕ) : ℕ := v2Aux m m
def oddPart (m : ℕ) : ℕ := m / 2 ^ v2 m
theorem v2Aux_spec : ∀ (f m : ℕ), m ≠ 0 → m ≤ f → ∃ u, m = 2 ^ v2Aux f m * u ∧ u % 2 = 1 := by
  intro f
  induction f with
  | zero => intro m hm hmf; omega
  | succ f ih =>
    intro m hm hmf
    unfold v2Aux
    by_cases h2 : m % 2 = 0
    · rw [if_pos ⟨hm, h2⟩]
      obtain ⟨u, hu, hu2⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨u, ?_, hu2⟩
      rw [pow_succ]
      have := Nat.div_add_mod m 2
      rw [h2, add_zero] at this
      calc m = 2 * (m / 2) := this.symm
        _ = 2 * (2 ^ v2Aux f (m / 2) * u) := by rw [← hu]
        _ = _ := by ring
    · rw [if_neg (fun h => h2 h.2)]
      exact ⟨m, by simp, by omega⟩
theorem v2_spec (m : ℕ) (hm : m ≠ 0) : m = 2 ^ v2 m * oddPart m ∧ oddPart m % 2 = 1 := by
  obtain ⟨u, hu, hu2⟩ := v2Aux_spec m m hm le_rfl
  have hv : v2 m = v2Aux m m := rfl
  have : oddPart m = u := by
    unfold oddPart; rw [hv]
    exact Nat.div_eq_of_eq_mul_left (by positivity) (by rw [mul_comm]; exact hu)
  rw [this]; exact ⟨hv ▸ hu, hu2⟩
theorem v2_le_factorization (m : ℕ) (hm : m ≠ 0) : v2 m ≤ m.factorization 2 := by
  rw [← Nat.prime_two.pow_dvd_iff_le_factorization hm]
  exact ⟨oddPart m, (v2_spec m hm).1⟩
theorem v2_choose_le_log (t k : ℕ) (hkt : k ≤ t) : v2 (t.choose k) ≤ Nat.log 2 t :=
  (v2_le_factorization _ (Nat.choose_pos hkt).ne').trans Nat.factorization_choose_le_log
def aS (r q s : ℕ) : ℕ := v2 ((r - s).choose (q - s))
def uS (r q s : ℕ) : ℕ := oddPart ((r - s).choose (q - s))
def liftA (r q : ℕ) : ℕ := (List.range (q + 1)).foldr (fun s m => max (aS r q s) m) 0
theorem le_foldr_max (g : ℕ → ℕ) (l : List ℕ) (s : ℕ) (hs : s ∈ l) :
    g s ≤ l.foldr (fun s m => max (g s) m) 0 := by
  induction l with
  | nil => simp at hs
  | cons x l ih =>
    simp only [List.mem_cons] at hs
    simp only [List.foldr_cons]
    rcases hs with rfl | hs
    · exact le_max_left _ _
    · exact (ih hs).trans (le_max_right _ _)
theorem foldr_max_le (g : ℕ → ℕ) (l : List ℕ) (b : ℕ) (hb : ∀ s ∈ l, g s ≤ b) :
    l.foldr (fun s m => max (g s) m) 0 ≤ b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (hb x (by simp)) (ih fun s hs => hb s (by simp [hs]))
theorem aS_le_liftA {r q s : ℕ} (hs : s ≤ q) : aS r q s ≤ liftA r q :=
  le_foldr_max _ _ s (List.mem_range.mpr (by omega))
theorem liftA_le_log (r q : ℕ) (hqr : q ≤ r) : liftA r q ≤ Nat.log 2 r := by
  apply foldr_max_le
  intro s hs
  rw [List.mem_range] at hs
  exact (v2_choose_le_log (r - s) (q - s) (by omega)).trans (Nat.log_mono_right (by omega))
theorem choose_eq_aS_uS {r q s : ℕ} (hs : s ≤ q) (hqr : q ≤ r) :
    (r - s).choose (q - s) = 2 ^ aS r q s * uS r q s ∧ uS r q s % 2 = 1 :=
  v2_spec _ (Nat.choose_pos (by omega)).ne'
def wS (r q s : ℕ) : ZMod (2 ^ (liftA r q + 1)) :=
  2 ^ (liftA r q - aS r q s) * ((uS r q s : ℕ) : ZMod (2 ^ (liftA r q + 1)))⁻¹
theorem choose_mul_wS {r q s : ℕ} (hs : s ≤ q) (hqr : q ≤ r) :
    (((r - s).choose (q - s) : ℕ) : ZMod (2 ^ (liftA r q + 1))) * wS r q s =
      2 ^ liftA r q := by
  obtain ⟨h1, h2⟩ := choose_eq_aS_uS hs hqr
  have hcop : Nat.Coprime (uS r q s) (2 ^ (liftA r q + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact Nat.odd_iff.mpr h2
  have hinv := ZMod.coe_mul_inv_eq_one (uS r q s) hcop
  unfold wS
  rw [h1]
  push_cast
  have hle := aS_le_liftA (r := r) hs
  calc (2 : ZMod (2 ^ (liftA r q + 1))) ^ aS r q s * (uS r q s : ZMod _) *
        (2 ^ (liftA r q - aS r q s) * ((uS r q s : ℕ) : ZMod _)⁻¹)
      = 2 ^ (aS r q s + (liftA r q - aS r q s)) * ((uS r q s : ZMod _) *
          ((uS r q s : ℕ) : ZMod _)⁻¹) := by ring
    _ = 2 ^ liftA r q := by rw [hinv, mul_one, Nat.add_sub_cancel' hle]
def lft (a : ℕ) (x : ZMod 2) : ZMod (2 ^ (a + 1)) := (x.val : ZMod (2 ^ (a + 1)))
theorem two_pow_mul_mod_two (a m : ℕ) :
    (2 : ZMod (2 ^ (a + 1))) ^ a * ((m % 2 : ℕ) : ZMod (2 ^ (a + 1))) =
      2 ^ a * (m : ZMod (2 ^ (a + 1))) := by
  have h := Nat.mod_add_div m 2
  conv_rhs => rw [← h]
  push_cast
  have h0 : (2 : ZMod (2 ^ (a + 1))) ^ (a + 1) = 0 := by
    rw [show (2 : ZMod (2 ^ (a + 1))) = ((2 : ℕ) : ZMod (2 ^ (a + 1))) by norm_num,
      ← Nat.cast_pow, ZMod.natCast_self]
  calc (2 : ZMod (2 ^ (a + 1))) ^ a * ((m % 2 : ℕ) : ZMod (2 ^ (a + 1)))
      = 2 ^ a * ((m % 2 : ℕ) : ZMod (2 ^ (a + 1))) + 2 ^ (a + 1) * ((m / 2 : ℕ) : ZMod _) := by
        rw [h0]; ring
    _ = _ := by ring
def liftHom (a : ℕ) : ZMod 2 →+ ZMod (2 ^ (a + 1)) where
  toFun x := 2 ^ a * lft a x
  map_zero' := by simp [lft]
  map_add' x y := by
    simp only [lft]
    rw [ZMod.val_add, two_pow_mul_mod_two, Nat.cast_add, mul_add]
theorem liftHom_apply (a : ℕ) (x : ZMod 2) : liftHom a x = 2 ^ a * lft a x := rfl
theorem two_pow_ne_zero (a : ℕ) : (2 : ZMod (2 ^ (a + 1))) ^ a ≠ 0 := by
  rw [show (2 : ZMod (2 ^ (a + 1))) = ((2 : ℕ) : ZMod (2 ^ (a + 1))) by norm_num,
    ← Nat.cast_pow, Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by positivity) h
  rw [pow_succ] at this
  have : 0 < 2 ^ a := by positivity
  omega
theorem liftHom_eq_zero_iff (a : ℕ) (x : ZMod 2) : liftHom a x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    have h1 : x = 1 := by
      fin_cases x
      · exact absurd rfl hx
      · rfl
    subst h1
    rw [liftHom_apply] at h
    simp only [lft, ZMod.val_one, Nat.cast_one, mul_one] at h
    exact two_pow_ne_zero a h
  · rintro rfl; exact map_zero _
variable {F : Type*} [AddCommGroup F] {ℓ : ℕ} {α : Type*} [DecidableEq α]
def encHom (a : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) : F →+ (Fin ℓ → ZMod (2 ^ (a + 1))) :=
  (AddMonoidHom.compLeft (liftHom a) (Fin ℓ)).comp ι
theorem encHom_apply (a : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (x : F) (t : Fin ℓ) :
    encHom a ι x t = 2 ^ a * lft a (ι x t) := rfl
def decV {N : ℕ} (w : Fin ℓ → ZMod N) : Fin ℓ → ZMod 2 := fun t => if w t = 0 then 0 else 1
theorem encHom_ne_zero_iff (a : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (x : F) (t : Fin ℓ) :
    encHom a ι x t ≠ 0 ↔ ι x t ≠ 0 := by
  rw [encHom_apply, ← liftHom_apply, Ne, Ne, liftHom_eq_zero_iff]
theorem decV_encHom (a : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (x : F) :
    decV (encHom a ι x) = ι x := by
  funext t
  unfold decV
  by_cases h : ι x t = 0
  · rw [if_pos (by rw [encHom_apply, ← liftHom_apply, h, map_zero]), h]
  · rw [if_neg ((encHom_ne_zero_iff a ι x t).mpr h)]
    have h01 : ∀ y : ZMod 2, y ≠ 0 → 1 = y := by decide
    exact h01 _ h
def gLift (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (f : Finset α → F) (A : Finset α) :
    Fin ℓ → ZMod (2 ^ (liftA r q + 1)) :=
  ∑ B ∈ A.powerset, fun t => wS r q B.card * lft (liftA r q) (ι (mob f B) t)
theorem sum_gLift_edge {q r : ℕ} (hqr : q ≤ r) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : Finset α → F) (hf : DegLE f q) (e : Finset α) (he : e.card = r) :
    ∑ A ∈ e.powersetCard q, gLift r q ι f A = encHom (liftA r q) ι (f e) := by
  unfold gLift
  rw [sum_powersetCard_sum_powerset, he, ← sum_mob_filter f q hf e, map_sum]
  refine sum_congr rfl fun B hB => ?_
  simp only [mem_filter, mem_powerset] at hB
  funext t
  rw [Pi.smul_apply, nsmul_eq_mul, ← mul_assoc, choose_mul_wS hB.2 hqr, encHom_apply]
def regLift [Fintype α] (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (f : Finset α → F)
    (z : Finset α → ℤ) : Fin ℓ → ZMod (2 ^ (liftA r q + 1)) :=
  ∑ A ∈ univ.powersetCard q, yOf r z A • gLift r q ι f A
theorem regLift_eq [Fintype α] {q r : ℕ} (hqr : q ≤ r) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : Finset α → F) (hf : DegLE f q) (z : Finset α → ℤ) :
    regLift r q ι f z = encHom (liftA r q) ι (∑ e ∈ univ.powersetCard r, z e • f e) := by
  unfold regLift
  rw [register_swap, map_sum]
  refine sum_congr rfl fun e he => ?_
  rw [sum_gLift_edge hqr ι f hf e (mem_powersetCard.mp he).2, map_zsmul]
theorem decV_regLift [Fintype α] {q r : ℕ} (hqr : q ≤ r) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : Finset α → F) (hf : DegLE f q) (z : Finset α → ℤ) :
    decV (regLift r q ι f z) = ι (∑ e ∈ univ.powersetCard r, z e • f e) := by
  rw [regLift_eq hqr ι f hf, decV_encHom]
theorem regLift_eq_linear [Fintype α] [Module (ZMod 2) F] {q r : ℕ} (hqr : q ≤ r)
    (ι : F →ₗ[ZMod 2] (Fin ℓ → ZMod 2)) (f : Finset α → F) (hf : DegLE f q)
    (z : Finset α → ℤ) :
    regLift r q ι.toAddMonoidHom f z =
        (fun t => 2 ^ liftA r q * lft (liftA r q) (ι (∑ e ∈ univ.powersetCard r, z e • f e) t)) ∧
      decV (regLift r q ι.toAddMonoidHom f z) = ι (∑ e ∈ univ.powersetCard r, z e • f e) :=
  ⟨regLift_eq hqr _ f hf z, decV_regLift hqr _ f hf z⟩
theorem liftA_self (r : ℕ) : liftA r r = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply foldr_max_le
  intro s _
  simp [aS, Nat.choose_self, v2, v2Aux]
theorem gLift_self (r : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (f : Finset α → F) (A : Finset α)
    (hA : A.card = r) :
    gLift r r ι f A = fun t => lft (liftA r r) (ι (f A) t) := by
  have h1 : (2 : ZMod (2 ^ (liftA r r + 1))) ^ liftA r r = 1 := by rw [liftA_self, pow_zero]
  have hw : ∀ B ∈ A.powerset, wS r r B.card = 1 := by
    intro B hB
    have hle : B.card ≤ r := hA ▸ card_le_card (mem_powerset.mp hB)
    have := choose_mul_wS (r := r) (q := r) hle le_rfl
    rw [Nat.choose_self, Nat.cast_one, one_mul, h1] at this
    exact this
  have hf : ∀ x : F, (fun t => lft (liftA r r) (ι x t)) = encHom (liftA r r) ι x := by
    intro x; funext t; rw [encHom_apply, h1, one_mul]
  unfold gLift
  rw [hf, ← mob_inversion f A, map_sum]
  refine sum_congr rfl fun B hB => ?_
  funext t
  rw [hw B hB, one_mul, encHom_apply, h1, one_mul]
theorem regLift_sub [Fintype α] (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2)) (f : Finset α → F)
    (z z' : Finset α → ℤ) :
    regLift r q ι f (fun e => z e - z' e) = regLift r q ι f z - regLift r q ι f z' := by
  unfold regLift yOf
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun A _ => ?_
  rw [← sub_smul, sum_sub_distrib]
theorem regLift_indF [Fintype α] {q r : ℕ} (hqr : q ≤ r) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : Finset α → F) (hf : DegLE f q) (E : Finset (Finset α)) (hE : ∀ e ∈ E, e.card = r) :
    regLift r q ι f (indF E) = ∑ e ∈ E, encHom (liftA r q) ι (f e) := by
  rw [regLift_eq hqr ι f hf, sum_indF_smul _ _
    (fun e he => mem_powersetCard.mpr ⟨subset_univ _, hE e he⟩), map_sum]
theorem regLift_sdiff [Fintype α] {q r : ℕ} (hqr : q ≤ r) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : Finset α → F) (hf : DegLE f q) (E D : Finset (Finset α))
    (hE : ∀ e ∈ E, e.card = r) (hDE : D ⊆ E) :
    regLift r q ι f (indF (E \ D)) =
      regLift r q ι f (indF E) - ∑ e ∈ D, encHom (liftA r q) ι (f e) := by
  rw [regLift_indF hqr ι f hf E hE,
    regLift_indF hqr ι f hf (E \ D) (fun e he => hE e (mem_sdiff.mp he).1),
    eq_sub_iff_add_eq, sum_sdiff hDE]
end HypRecov.MEAS

end
section
namespace HypRecov.MEAS
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [DecidableEq α]
def mobL {M : Type*} [AddCommGroup M] (f : List α → M) (B : List α) : M :=
  ((B.sublists').map (fun C => ((-1 : ℤ) ^ (B.length - C.length)) • f C)).sum
def gOddL {𝕜 : Type*} [Field 𝕜] (r q : ℕ) (f : List α → 𝕜) (A : List α) : 𝕜 :=
  ((A.sublists').map (fun B =>
    mobL f B / ((((r - B.length).choose (q - B.length)) : ℕ) : 𝕜))).sum
def gLiftL {F : Type*} [AddCommGroup F] {ℓ : ℕ} (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : List α → F) (A : List α) : Fin ℓ → ZMod (2 ^ (liftA r q + 1)) :=
  ((A.sublists').map (fun B =>
    fun t => wS r q B.length * lft (liftA r q) (ι (mobL f B) t))).sum
def regToNats {ℓ N : ℕ} (w : Fin ℓ → ZMod N) : List ℕ := List.ofFn (fun t => (w t).val)
theorem sum_sublists'_eq {N : Type*} [AddCommMonoid N] (l : List α) (hl : l.Nodup) :
    ∀ (G : List α → N) (G' : Finset α → N), (∀ C ∈ l.sublists', G C = G' C.toFinset) →
      ((l.sublists').map G).sum = ∑ T ∈ l.toFinset.powerset, G' T := by
  induction l with
  | nil =>
    intro G G' hG
    simp only [List.sublists'_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.toFinset_nil, powerset_empty, sum_singleton]
    exact hG [] (by simp)
  | cons a l ih =>
    intro G G' hG
    rw [List.nodup_cons] at hl
    have ha : a ∉ l.toFinset := by simpa using hl.1
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map, List.toFinset_cons,
      sum_powerset_insert ha]
    congr 1
    · exact ih hl.2 G G' fun C hC => hG C (by
        rw [List.mem_sublists'] at hC ⊢; exact hC.cons a)
    · refine ih hl.2 (G ∘ List.cons a) (fun T => G' (insert a T)) fun C hC => ?_
      simp only [Function.comp_apply]
      rw [hG (a :: C) (by rw [List.mem_sublists'] at hC ⊢; exact hC.cons_cons a), List.toFinset_cons]
theorem mobL_eq {M : Type*} [AddCommGroup M] (f : List α → M) (F : Finset α → M) (B : List α)
    (hB : B.Nodup) (hf : ∀ C, C.Sublist B → f C = F C.toFinset) :
    mobL f B = mob F B.toFinset := by
  unfold mobL mob
  refine sum_sublists'_eq B hB _ _ fun C hC => ?_
  rw [List.mem_sublists'] at hC
  have hC' : C.Nodup := hB.sublist hC
  have hsub : C.toFinset ⊆ B.toFinset := fun x hx => by
    rw [List.mem_toFinset] at hx ⊢; exact hC.subset hx
  rw [hf C hC]
  congr 2
  have := card_sdiff_add_card_eq_card hsub
  rw [List.toFinset_card_of_nodup hB, List.toFinset_card_of_nodup hC'] at this
  omega
theorem gOddL_eq {𝕜 : Type*} [Field 𝕜] (r q : ℕ) (f : List α → 𝕜) (F : Finset α → 𝕜)
    (A : List α) (hA : A.Nodup) (hf : ∀ C, C.Sublist A → f C = F C.toFinset) :
    gOddL r q f A = gOdd r q F A.toFinset := by
  unfold gOddL gOdd
  refine sum_sublists'_eq A hA _ _ fun B hB => ?_
  rw [List.mem_sublists'] at hB
  have hB' : B.Nodup := hA.sublist hB
  rw [mobL_eq f F B hB' fun C hC => hf C (hC.trans hB), List.toFinset_card_of_nodup hB']
theorem gLiftL_eq {F : Type*} [AddCommGroup F] {ℓ : ℕ} (r q : ℕ) (ι : F →+ (Fin ℓ → ZMod 2))
    (f : List α → F) (Fn : Finset α → F) (A : List α) (hA : A.Nodup)
    (hf : ∀ C, C.Sublist A → f C = Fn C.toFinset) :
    gLiftL r q ι f A = gLift r q ι Fn A.toFinset := by
  unfold gLiftL gLift
  refine sum_sublists'_eq A hA _ _ fun B hB => ?_
  rw [List.mem_sublists'] at hB
  have hB' : B.Nodup := hA.sublist hB
  rw [mobL_eq f Fn B hB' fun C hC => hf C (hC.trans hB), List.toFinset_card_of_nodup hB']
theorem gOddL_toFinset {𝕜 : Type*} [Field 𝕜] (r q : ℕ) (F : Finset α → 𝕜) (A : List α)
    (hA : A.Nodup) : gOddL r q (fun C => F C.toFinset) A = gOdd r q F A.toFinset :=
  gOddL_eq r q _ F A hA fun _ _ => rfl
theorem gLiftL_toFinset {F : Type*} [AddCommGroup F] {ℓ : ℕ} (r q : ℕ)
    (ι : F →+ (Fin ℓ → ZMod 2)) (Fn : Finset α → F) (A : List α) (hA : A.Nodup) :
    gLiftL r q ι (fun C => Fn C.toFinset) A = gLift r q ι Fn A.toFinset :=
  gLiftL_eq r q ι _ Fn A hA fun _ _ => rfl
theorem regToNats_getD {ℓ N : ℕ} (w : Fin ℓ → ZMod N) (t : Fin ℓ) :
    (regToNats w).getD t 0 = (w t).val := by
  unfold regToNats
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp
theorem length_regToNats {ℓ N : ℕ} (w : Fin ℓ → ZMod N) : (regToNats w).length = ℓ := by
  simp [regToNats]
end HypRecov.MEAS

end
section
namespace HypRecov.MEAS
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [DecidableEq α] {R : Type*} [CommRing R]
def alphaS (γ : α → R) (C : Finset α) : R := ∑ v ∈ C, γ v
def fFC (γ : α → R) (v : α) (j : ℕ) (C : Finset α) : R :=
  if v ∈ C then γ v * alphaS γ C ^ (j + 1) + γ v ^ 2 * alphaS γ C ^ j else 0
variable [CharP R 2]
theorem degLE_fFC (γ : α → R) (v : α) (j : ℕ) :
    DegLE (fFC γ v j) (1 + max (popcount (j + 1)) (popcount j)) := by
  have h1 := ((degLE_alpha_pow (j + 1) γ).smul (γ v)).mono
    (le_max_left (popcount (j + 1)) (popcount j))
  have h2 := ((degLE_alpha_pow j γ).smul (γ v ^ 2)).mono
    (le_max_right (popcount (j + 1)) (popcount j))
  have h3 := (degLE_indicator (R := R) v).mul (h1.add h2)
  have e : fFC γ v j = fun C => (if v ∈ C then (1 : R) else 0) *
      (γ v * (∑ w ∈ C, γ w) ^ (j + 1) + γ v ^ 2 * (∑ w ∈ C, γ w) ^ j) := by
    funext C
    unfold fFC alphaS
    split_ifs <;> simp
  rw [e]
  exact h3
theorem degLE_fFC_clog (γ : α → R) (v : α) (k j : ℕ) (hj : j < 2 * (k - 1)) :
    DegLE (fFC γ v j) (Nat.clog 2 k + 1) := by
  have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have hp : 2 ^ (Nat.clog 2 k + 1) = 2 * 2 ^ Nat.clog 2 k := by ring
  have a1 : popcount (j + 1) ≤ Nat.clog 2 k := popcount_le_of_add_two_le _ _ (by omega)
  have a2 : popcount j ≤ Nat.clog 2 k := popcount_le_of_add_two_le _ _ (by omega)
  exact (degLE_fFC γ v j).mono (by omega)
theorem sum_fFC (γ : α → R) (j : ℕ) (S e : Finset α) :
    ∑ v ∈ S, fFC γ v j e = alphaS γ (e ∩ S) * alphaS γ (e \ S) * alphaS γ e ^ j := by
  unfold fFC
  rw [← sum_filter]
  have hfil : S.filter (· ∈ e) = e ∩ S := by
    ext x; simp only [mem_filter, mem_inter]; tauto
  rw [hfil, sum_add_distrib, ← sum_mul, ← sum_mul]
  have hsq : ∑ v ∈ e ∩ S, γ v ^ 2 = alphaS γ (e ∩ S) ^ 2 := by
    unfold alphaS; rw [sum_sq_char_two]
  have hsplit : alphaS γ e = alphaS γ (e ∩ S) + alphaS γ (e \ S) := by
    unfold alphaS; rw [sum_inter_add_sum_sdiff]
  rw [hsq]
  change alphaS γ (e ∩ S) * _ + _ = _
  rw [hsplit]
  set a := alphaS γ (e ∩ S)
  set b := alphaS γ (e \ S)
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  calc a * (a + b) ^ (j + 1) + a ^ 2 * (a + b) ^ j
      = a * b * (a + b) ^ j + 2 * (a ^ 2 * (a + b) ^ j) := by ring
    _ = a * b * (a + b) ^ j := by rw [h2, zero_mul, add_zero]
end HypRecov.MEAS

end


