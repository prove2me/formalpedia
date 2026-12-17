-- Prove2me | solution 1 for GongMSD.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:11:03.759476+00:00
-- url     : https://prove2.me/submissions/3bcb3508-0daa-40da-855f-f681c0d4339c

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace GongMSDLemA1

lemma card_F4 : Fintype.card (BinField 2) = 4 := by
  rw [Fintype.card_eq_nat_card]; exact GaloisField.card 2 2 (by norm_num)

lemma two_eq_zero_F4 : (2 : BinField 2) = 0 := by
  have := CharTwo.add_self_eq_zero (1 : BinField 2); rw [← this]; norm_num

lemma cube_F4 (x : BinField 2) (hx : x ≠ 0) : x ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one x hx; rwa [card_F4] at h

lemma tr_formula (x : BinField 2) : algebraMap (ZMod 2) (BinField 2) (tr x) = x + x ^ 2 := by
  unfold tr
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 (by norm_num : (2:ℕ) ≠ 0)]
  simp [Finset.sum_range_succ, Nat.card_zmod]

lemma exists_omega : ∃ ω : BinField 2, ω ^ 2 = ω + 1 := by
  have hex : ∃ ω : BinField 2, ω ≠ 0 ∧ ω ≠ 1 := by
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (BinField 2)) ⊆ {0, 1} := by
      intro x _
      by_cases hx : x = 0
      · simp [hx]
      · simp [h x hx]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, card_F4] at h1
    have h2 : ({0, 1} : Finset (BinField 2)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨ω, h0, h1⟩ := hex
  refine ⟨ω, ?_⟩
  have h3 := cube_F4 ω h0
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination h3
  have hne : ω - 1 ≠ 0 := sub_ne_zero.mpr h1
  have h4 := (mul_eq_zero.mp hfac).resolve_left hne
  linear_combination h4 - (ω + 1) * two_eq_zero_F4

/-- The coordinate map `(a, b) ↦ a + b ω`. -/
def fω (ω : BinField 2) (p : ZMod 2 × ZMod 2) : BinField 2 :=
  algebraMap (ZMod 2) (BinField 2) p.1 + algebraMap (ZMod 2) (BinField 2) p.2 * ω

/-- Multiplication table of `GF(4)` in the basis `(1, ω)`, `ω² = ω + 1`. -/
def mulT (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)

lemma fω_add (ω : BinField 2) (p q : ZMod 2 × ZMod 2) : fω ω (p + q) = fω ω p + fω ω q := by
  simp only [fω, Prod.fst_add, Prod.snd_add, map_add]; ring

lemma fω_mul (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (p q : ZMod 2 × ZMod 2) :
    fω ω (mulT p q) = fω ω p * fω ω q := by
  simp only [fω, mulT, map_add, map_mul]
  linear_combination (-(algebraMap (ZMod 2) (BinField 2) p.2 * algebraMap (ZMod 2) (BinField 2) q.2)) * hω

lemma bit_sq (a : ZMod 2) : algebraMap (ZMod 2) (BinField 2) a ^ 2 = algebraMap (ZMod 2) (BinField 2) a := by
  rw [← map_pow]; congr 1; fin_cases a <;> rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma fω_eq_zero (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    fω ω p = 0 ↔ p = 0 := by
  have hω0 : ω ≠ 0 := by
    intro h; rw [h] at hω; simp at hω
  have hω1 : ω ≠ 1 := by
    intro h; rw [h] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero_F4)
  rcases p with ⟨a, b⟩
  constructor
  · intro h
    simp only [fω] at h
    rcases zmod2_cases b with rfl | rfl
    · simp only [map_zero, zero_mul, add_zero] at h
      have : a = 0 := (algebraMap (ZMod 2) (BinField 2)).injective (by rw [h, map_zero])
      rw [this]; rfl
    · exfalso
      simp only [map_one, one_mul] at h
      rcases zmod2_cases a with rfl | rfl
      · simp only [map_zero, zero_add] at h; exact hω0 h
      · simp only [map_one] at h
        apply hω1
        have h' : ω = -1 := by linear_combination h
        rw [h', neg_eq_iff_add_eq_zero]; exact CharTwo.add_self_eq_zero 1
  · intro h; simp only [Prod.mk_eq_zero] at h; rw [h.1, h.2]; simp [fω]

lemma fω_inj (ω : BinField 2) (hω : ω ^ 2 = ω + 1) : Function.Injective (fω ω) := by
  intro p q h
  have h2 : fω ω (p - q) = 0 := by
    have := fω_add ω (p - q) q
    rw [sub_add_cancel, h] at this
    linear_combination -this
  rw [fω_eq_zero ω hω] at h2
  exact sub_eq_zero.mp h2

lemma fω_surj (ω : BinField 2) (hω : ω ^ 2 = ω + 1) : Function.Surjective (fω ω) := by
  have hb : Function.Bijective (fω ω) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fω_inj ω hω, ?_⟩
    rw [card_F4]; simp [Fintype.card_prod, ZMod.card]
  exact hb.2

lemma tr_fω (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) : tr (fω ω p) = p.2 := by
  apply (algebraMap (ZMod 2) (BinField 2)).injective
  rw [tr_formula]
  simp only [fω]
  have hA := bit_sq p.1
  have hB := bit_sq p.2
  set A := algebraMap (ZMod 2) (BinField 2) p.1
  set B := algebraMap (ZMod 2) (BinField 2) p.2
  linear_combination hA + ω ^ 2 * hB + B * hω + (A + B * ω + A * B * ω) * two_eq_zero_F4

lemma toBit_fω (ω : BinField 2) (hω : ω ^ 2 = ω + 1) (p : ZMod 2 × ZMod 2) :
    toBit (fω ω p ^ 3) = if p = 0 then 0 else 1 := by
  unfold toBit
  by_cases hp : p = 0
  · have h0 : fω ω p ^ 3 = 0 := by rw [(fω_eq_zero ω hω p).mpr hp]; ring
    rw [if_pos h0, if_pos hp]
  · have h0 : fω ω p ^ 3 ≠ 0 := pow_ne_zero _ (fun h => hp ((fω_eq_zero ω hω p).mp h))
    rw [if_neg h0, if_neg hp]

/-- The three-variable identity behind the induction step. -/
lemma key3 (S y x : BinField 2) :
    liftBit 4 (toBit ((S + y + x) ^ 3)) - liftBit 4 (toBit ((S + x) ^ 3)) =
      liftBit 4 (toBit ((S + y) ^ 3)) - liftBit 4 (toBit (S ^ 3)) +
      2 * liftBit 4 (toBit (y ^ 3)) * liftBit 4 (toBit (x ^ 3)) +
      liftBit 4 (tr (y ^ 2 * x)) + 2 * liftBit 4 (tr (S * y * x)) := by
  obtain ⟨ω, hω⟩ := exists_omega
  obtain ⟨s, rfl⟩ := fω_surj ω hω S
  obtain ⟨t, rfl⟩ := fω_surj ω hω y
  obtain ⟨u, rfl⟩ := fω_surj ω hω x
  have e1 : fω ω s + fω ω t + fω ω u = fω ω (s + t + u) := by rw [fω_add, fω_add]
  have e2 : fω ω s + fω ω u = fω ω (s + u) := by rw [fω_add]
  have e3 : fω ω s + fω ω t = fω ω (s + t) := by rw [fω_add]
  have e4 : fω ω t ^ 2 * fω ω u = fω ω (mulT (mulT t t) u) := by
    rw [fω_mul ω hω, fω_mul ω hω, sq]
  have e5 : fω ω s * fω ω t * fω ω u = fω ω (mulT (mulT s t) u) := by
    rw [fω_mul ω hω, fω_mul ω hω]
  rw [e1, e2, e3, e4, e5, toBit_fω ω hω, toBit_fω ω hω, toBit_fω ω hω, toBit_fω ω hω,
    toBit_fω ω hω, toBit_fω ω hω, tr_fω ω hω, tr_fω ω hω]
  clear e1 e2 e3 e4 e5
  revert s t u
  decide

lemma two_lift_add (b d : ZMod 2) : 2 * liftBit 4 (b + d) = 2 * liftBit 4 b + 2 * liftBit 4 d := by
  fin_cases b <;> fin_cases d <;> decide

lemma two_lift_sum {ι : Type*} (s : Finset ι) (c : ι → ZMod 2) :
    2 * ∑ i ∈ s, liftBit 4 (c i) = 2 * liftBit 4 (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftBit]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add, ih, two_lift_add]

lemma split2 {R : Type*} [AddCommMonoid R] (m : ℕ) (g : Fin (m + 1) → Fin (m + 1) → R) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i < j then g i j else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (if i < j then g i.castSucc j.castSucc else 0) +
        ∑ i : Fin m, g i.castSucc (Fin.last m) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ j : Fin (m + 1), (if Fin.last m < j then g (Fin.last m) j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    rw [if_neg (not_lt.mpr (Fin.le_last j))]
  rw [hlast, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true]

lemma split3 {R : Type*} [AddCommMonoid R] (m : ℕ) (g : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → R) :
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
        (if i < j ∧ j < l then g i j l else 0) =
      ∑ i : Fin m, ∑ j : Fin m, ∑ l : Fin m,
          (if i < j ∧ j < l then g i.castSucc j.castSucc l.castSucc else 0) +
        ∑ i : Fin m, ∑ j : Fin m, (if i < j then g i.castSucc j.castSucc (Fin.last m) else 0) := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ j : Fin (m + 1), ∑ l : Fin (m + 1),
      (if Fin.last m < j ∧ j < l then g (Fin.last m) j l else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro l _
    rw [if_neg (fun h => (not_lt.mpr (Fin.le_last j)) h.1)]
  rw [hlast, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.sum_univ_castSucc]
  have hlast2 : ∑ l : Fin (m + 1),
      (if i.castSucc < Fin.last m ∧ Fin.last m < l then g i.castSucc (Fin.last m) l else 0) = 0 := by
    apply Finset.sum_eq_zero; intro l _
    rw [if_neg (fun h => (not_lt.mpr (Fin.le_last l)) h.2)]
  rw [hlast2, add_zero, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, and_true]

lemma inner (x : BinField 2) : ∀ (m : ℕ) (a : Fin m → BinField 2),
    liftBit 4 (toBit (((∑ i, a i) + x) ^ 3)) =
      liftBit 4 (toBit ((∑ i, a i) ^ 3)) + liftBit 4 (toBit (x ^ 3)) +
      2 * (∑ i, liftBit 4 (toBit (a i ^ 3))) * liftBit 4 (toBit (x ^ 3)) +
      ∑ i, liftBit 4 (tr (a i ^ 2 * x)) +
      2 * ∑ i, ∑ j, (if i < j then liftBit 4 (tr (a i * a j * x)) else 0) := by
  intro m
  induction m with
  | zero =>
    intro a
    simp [toBit, liftBit]
  | succ m ih =>
    intro a
    have IH := ih (fun i => a i.castSucc)
    have hspl := split2 m (fun i j => liftBit 4 (tr (a i * a j * x)))
    rw [Fin.sum_univ_castSucc (f := a), Fin.sum_univ_castSucc (f := fun i => liftBit 4 (toBit (a i ^ 3))),
      Fin.sum_univ_castSucc (f := fun i => liftBit 4 (tr (a i ^ 2 * x))), hspl]
    have hk := key3 (∑ i : Fin m, a i.castSucc) (a (Fin.last m)) x
    have hlin : 2 * ∑ i : Fin m, liftBit 4 (tr (a i.castSucc * a (Fin.last m) * x)) =
        2 * liftBit 4 (tr ((∑ i : Fin m, a i.castSucc) * a (Fin.last m) * x)) := by
      rw [two_lift_sum]
      congr 2
      unfold tr
      rw [Finset.sum_mul, Finset.sum_mul, map_sum]
    linear_combination hk + IH - hlin

end GongMSDLemA1

open GongMSDLemA1 in
/-- **Lemma A.1** (arXiv:2608.09727v1, p. 57). For `a_1, …, a_m ∈ GF(4)`, with cubes and traces
(elements of `{0, 1}`) read as integers,
`(a_1 + ⋯ + a_m)³ ≡ Σ_i a_i³ + 2 Σ_{i<j} a_i³a_j³ + Σ_{i<j} tr(a_i²a_j) + 2 Σ_{i<j<l} tr(a_ia_ja_l) (mod 4)`. -/
theorem solution (m : ℕ) (a : Fin m → BinField 2) :
    liftBit 4 (toBit ((∑ i, a i) ^ 3)) =
      ∑ i, liftBit 4 (toBit (a i ^ 3)) +
        2 * ∑ i, ∑ j, (if i < j then liftBit 4 (toBit (a i ^ 3)) * liftBit 4 (toBit (a j ^ 3)) else 0) +
        ∑ i, ∑ j, (if i < j then liftBit 4 (tr (a i ^ 2 * a j)) else 0) +
        2 * ∑ i, ∑ j, ∑ l, (if i < j ∧ j < l then liftBit 4 (tr (a i * a j * a l)) else 0) := by
  induction m with
  | zero => simp [toBit, liftBit]
  | succ m ih =>
    have IH := ih (fun i => a i.castSucc)
    have hin := inner (a (Fin.last m)) m (fun i => a i.castSucc)
    have h2 := split2 m (fun i j => liftBit 4 (toBit (a i ^ 3)) * liftBit 4 (toBit (a j ^ 3)))
    have h3 := split2 m (fun i j => liftBit 4 (tr (a i ^ 2 * a j)))
    have h4 := split3 m (fun i j l => liftBit 4 (tr (a i * a j * a l)))
    rw [Fin.sum_univ_castSucc (f := a), Fin.sum_univ_castSucc (f := fun i => liftBit 4 (toBit (a i ^ 3))),
      h2, h3, h4, ← Finset.sum_mul]
    linear_combination hin + IH
