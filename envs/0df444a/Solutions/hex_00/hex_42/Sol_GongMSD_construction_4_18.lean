-- Prove2me | solution 1 for GongMSD.construction_4_18
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:24:44.345679+00:00
-- url     : https://prove2.me/submissions/6b97a5f8-319b-4c3c-816f-0a81c79b6fa9

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C418

abbrev F4 := BinField 2

theorem two_eq_zero : (2 : F4) = 0 := by
  have h11 : (1 : F4) + 1 = 0 := CharTwo.add_self_eq_zero 1
  rw [← h11]; norm_num

theorem card_F4 : Fintype.card F4 = 4 := by
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by norm_num)]; norm_num

/-! ### A computable model of `F_4`: `k ↦ (k mod 2) + (k div 2) ω` -/

def madd (a b : Fin 4) : Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] a b

def mmul (a b : Fin 4) : Fin 4 :=
  ![![0, 0, 0, 0], ![0, 1, 2, 3], ![0, 2, 3, 1], ![0, 3, 1, 2]] a b

def emb (ω : F4) : Fin 4 → F4 := ![0, 1, ω, ω + 1]

theorem emb_add (ω : F4) (a b : Fin 4) : emb ω (madd a b) = emb ω a + emb ω b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [madd, emb] <;> grind

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_mul (a b : Fin 4) : emb ω (mmul a b) = emb ω a * emb ω b := by
  have h2 := two_eq_zero
  fin_cases a <;> fin_cases b <;> simp [mmul, emb] <;> grind

theorem emb_inj : Function.Injective (emb ω) := by
  have h2 := two_eq_zero
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [emb] at h ⊢ <;> grind

theorem emb_bij : Function.Bijective (emb ω) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_inj ω hω, by simp [card_F4]⟩

end

def mp2 (a : Fin 4) : Fin 4 := mmul a a
def mpow3 (a : Fin 4) : Fin 4 := mmul a (mmul a a)

def msum (f : Fin 12 → Fin 4) : Fin 4 := (List.finRange 12).foldr (fun i acc => madd (f i) acc) 0

theorem emb_foldr (ω : F4) (f : Fin 12 → Fin 4) (l : List (Fin 12)) :
    emb ω (l.foldr (fun i acc => madd (f i) acc) 0) = (l.map fun i => emb ω (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msum (ω : F4) (f : Fin 12 → Fin 4) : emb ω (msum f) = ∑ i, emb ω (f i) := by
  rw [msum, emb_foldr, Fin.sum_univ_def]

/-- the matrix (71) in the model (`2` is `ω`, `3` is `ω²`) -/
def tbl : Fin 4 → Fin 12 → Fin 4 :=
  ![![0, 0, 1, 0, 0, 1, 0, 3, 1, 2, 3, 2],
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, 2, 3, 0, 0, 0, 1, 1, 1],
    ![1, 1, 2, 3, 0, 0, 1, 2, 3, 1, 2, 3]]

theorem tbl_eq (ω : F4) (hω : ω ^ 2 = ω + 1) (a : Fin 4) (c : Fin 12) :
    mat418 ω a c = emb ω (tbl a c) := by
  fin_cases a <;> fin_cases c <;> simp [mat418, tbl, emb, hω]

theorem threeOrth_model : ∀ a b c : Fin 4,
    msum (fun i => mmul (mmul (tbl a i) (tbl b i)) (tbl c i)) =
      if a = b ∧ b = c ∧ a.val < 1 then 1 else 0 := by
  decide

theorem threeOrth (ω : F4) (hω : ω ^ 2 = ω + 1) : ThreeOrth (mat418 ω) 1 := by
  intro a b c
  simp only [tbl_eq ω hω, ← emb_mul ω hω]
  rw [← emb_msum, threeOrth_model]
  split_ifs <;> rfl

theorem omega_facts (ω : F4) (hω : ω ^ 2 = ω + 1) : ω ≠ 0 ∧ ω + 1 ≠ 0 := by
  constructor
  · intro h; rw [h] at hω; simp at hω
  · intro h
    have h' : ω = 1 := by
      have := eq_neg_of_add_eq_zero_left h; rwa [CharTwo.neg_eq] at this
    rw [h'] at hω; norm_num at hω
    exact one_ne_zero (hω.trans two_eq_zero)

theorem xgen (ω : F4) (hω : ω ^ 2 = ω + 1) : IsXGenerator (mat418 ω) 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ c : Fin 12, ∑ a, g a * emb ω (tbl a c) = 0 := by
    intro c
    have := congrFun hg c
    simpa [Finset.sum_apply, tbl_eq ω hω] using this
  have e0 := ev 0
  have e1 := ev 1
  have e4 := ev 4
  have e2 := ev 2
  simp [Fin.sum_univ_four, tbl, emb] at e0 e1 e4 e2
  have h2 := two_eq_zero
  obtain ⟨hω0, hω1⟩ := omega_facts ω hω
  intro i
  fin_cases i <;> simp <;> grind

/-! ### The columns as projective points -/

theorem col_model : ∀ c : Fin 12, ¬ (tbl 3 c = 0 ∧ tbl 2 c = 0 ∧ tbl 1 c = 0) ∧
    madd (mmul (mp2 (tbl 2 c)) (tbl 1 c)) (mmul (tbl 2 c) (mp2 (tbl 1 c))) ≠ mpow3 (tbl 3 c) := by
  decide

theorem cols (ω : F4) (hω : ω ^ 2 = ω + 1) : ∀ c : Fin 12,
    ![mat418 ω 3 c, mat418 ω 2 c, mat418 ω 1 c] ≠ 0 ∧
      mat418 ω 2 c ^ 2 * mat418 ω 1 c + mat418 ω 2 c * mat418 ω 1 c ^ 2 ≠ mat418 ω 3 c ^ 3 := by
  intro c
  obtain ⟨h1, h2⟩ := col_model c
  simp only [tbl_eq ω hω]
  constructor
  · intro h
    apply h1
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp at e0 e1 e2
    exact ⟨emb_inj ω hω (e0.trans rfl), emb_inj ω hω (e1.trans rfl), emb_inj ω hω (e2.trans rfl)⟩
  · intro h
    apply h2
    apply emb_inj ω hω
    simp only [emb_add ω, emb_mul ω hω, mp2, mpow3]
    linear_combination h

theorem prop_model : ∀ c c' : Fin 12, ∀ l : Fin 4, l ≠ 0 →
    tbl 3 c = mmul l (tbl 3 c') → tbl 2 c = mmul l (tbl 2 c') → tbl 1 c = mmul l (tbl 1 c') →
    c = c' := by
  decide

theorem nonprop (ω : F4) (hω : ω ^ 2 = ω + 1) : ∀ c c' : Fin 12, (∃ l : F4, l ≠ 0 ∧
    ![mat418 ω 3 c, mat418 ω 2 c, mat418 ω 1 c] = l • ![mat418 ω 3 c', mat418 ω 2 c', mat418 ω 1 c']) →
    c = c' := by
  rintro c c' ⟨l, hl, h⟩
  obtain ⟨m, rfl⟩ := (emb_bij ω hω).2 l
  have hm : m ≠ 0 := by rintro rfl; exact hl rfl
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  have e2 := congrFun h 2
  simp only [tbl_eq ω hω] at e0 e1 e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.smul_apply,
    smul_eq_mul, Matrix.head_cons, Matrix.tail_cons, ← emb_mul ω hω] at e0 e1 e2
  exact prop_model c c' m hm (emb_inj ω hω e0) (emb_inj ω hω e1) (emb_inj ω hω e2)


/-! ### Linear algebra in the model -/

def msumN (n : ℕ) (f : Fin n → Fin 4) : Fin 4 := (List.finRange n).foldr (fun i acc => madd (f i) acc) 0

theorem emb_foldrN (ω : F4) {n : ℕ} (f : Fin n → Fin 4) (l : List (Fin n)) :
    emb ω (l.foldr (fun i acc => madd (f i) acc) 0) = (l.map fun i => emb ω (f i)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [List.foldr_cons, emb_add, ih]

theorem emb_msumN (ω : F4) {n : ℕ} (f : Fin n → Fin 4) : emb ω (msumN n f) = ∑ i, emb ω (f i) := by
  rw [msumN, emb_foldrN, Fin.sum_univ_def]

theorem zero_of_linv {m : ℕ} (w : Fin 12 → F4) (P : Fin m → Fin 12 → F4) (B : Fin 12 → Fin m → F4)
    (free : Finset (Fin 12)) (hw0 : ∀ c ∈ free, w c = 0) (hP : ∀ k, ∑ c, w c * P k c = 0)
    (hB : ∀ j ∉ free, ∀ c ∉ free, (if c = j then (1 : F4) else 0) = ∑ k, B j k * P k c) :
    w = 0 := by
  funext j
  by_cases hj : j ∈ free
  · exact hw0 j hj
  · have e : w j = ∑ c, w c * (if c = j then 1 else 0) := by simp
    rw [e]
    have h2 : ∀ c, w c * (if c = j then (1 : F4) else 0) = ∑ k, B j k * (w c * P k c) := by
      intro c
      by_cases hc : c ∈ free
      · rw [hw0 c hc, zero_mul]; simp
      · rw [hB j hj c hc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum, hP k, mul_zero]

def U6m : Fin 6 → Fin 12 → Fin 4 :=
  ![![2, 2, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 1, 0, 2, 1, 2, 1, 0, 0, 0, 0],
    ![2, 1, 3, 0, 1, 3, 3, 0, 1, 0, 0, 0],
    ![3, 2, 2, 0, 1, 1, 1, 0, 0, 1, 0, 0],
    ![1, 1, 2, 0, 3, 0, 2, 0, 0, 0, 1, 0],
    ![0, 0, 2, 0, 0, 2, 3, 0, 0, 0, 0, 1]]

def U3m : Fin 3 → Fin 12 → Fin 4 :=
  ![![0, 1, 1, 1, 3, 2, 1, 1, 1, 0, 0, 0],
    ![1, 1, 2, 3, 3, 3, 2, 1, 0, 2, 1, 0],
    ![1, 0, 3, 2, 1, 0, 2, 1, 0, 3, 0, 1]]

def B6m : Fin 12 → Fin 6 → Fin 4 :=
  ![![2, 2, 3, 2, 3, 1],
    ![3, 3, 3, 3, 2, 0],
    ![2, 2, 2, 2, 2, 0],
    ![0, 0, 0, 0, 0, 0],
    ![3, 1, 3, 0, 0, 0],
    ![2, 1, 2, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0]]

def B10m : Fin 12 → Fin 10 → Fin 4 :=
  ![![1, 3, 2, 0, 2, 0, 3, 3, 2, 1],
    ![2, 2, 1, 0, 3, 1, 3, 2, 3, 0],
    ![0, 2, 1, 0, 2, 1, 2, 0, 0, 0],
    ![0, 2, 2, 0, 2, 0, 2, 3, 3, 0],
    ![3, 1, 3, 0, 3, 1, 3, 0, 0, 0],
    ![1, 3, 1, 0, 0, 0, 0, 0, 0, 0],
    ![3, 1, 3, 0, 0, 0, 1, 0, 0, 0],
    ![3, 3, 3, 0, 3, 2, 3, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![2, 0, 2, 0, 1, 3, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- the six stabilizer products and the ten products of all rows -/
def pa6 : Fin 6 → Fin 4 := ![1, 1, 1, 2, 2, 3]
def pb6 : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]
def pa10 : Fin 10 → Fin 4 := ![0, 0, 0, 0, 1, 1, 1, 2, 2, 3]
def pb10 : Fin 10 → Fin 4 := ![0, 1, 2, 3, 1, 2, 3, 2, 3, 3]

def free6 : Fin 6 → Fin 12 := ![3, 7, 8, 9, 10, 11]
def free3 : Fin 3 → Fin 12 := ![8, 10, 11]

set_option maxRecDepth 100000 in
theorem U6_orth_model : ∀ (i : Fin 6) (a b : Fin 4), 1 ≤ a.val → 1 ≤ b.val →
    msumN 12 (fun c => mmul (U6m i c) (mmul (tbl a c) (tbl b c))) = 0 := by
  decide +kernel

theorem U6_free_model : ∀ i k : Fin 6, U6m i (free6 k) = if i = k then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem B6_model : ∀ j : Fin 12, (∀ k, free6 k ≠ j) → ∀ c : Fin 12, (∀ k, free6 k ≠ c) →
    (if c = j then (1 : Fin 4) else 0) =
      msumN 6 (fun k => mmul (B6m j k) (mmul (tbl (pa6 k) c) (tbl (pb6 k) c))) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem U3_orth_model : ∀ (i : Fin 3) (k : Fin 10),
    msumN 12 (fun c => mmul (U3m i c) (mmul (tbl (pa10 k) c) (tbl (pb10 k) c))) = 0 := by
  decide +kernel

theorem U3_free_model : ∀ i k : Fin 3, U3m i (free3 k) = if i = k then 1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem B10_model : ∀ j : Fin 12, (∀ k, free3 k ≠ j) → ∀ c : Fin 12, (∀ k, free3 k ≠ c) →
    (if c = j then (1 : Fin 4) else 0) =
      msumN 10 (fun k => mmul (B10m j k) (mmul (tbl (pa10 k) c) (tbl (pb10 k) c))) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cube_model : ∀ d : Fin 3 → Fin 4,
    msumN 12 (fun c => mpow3 (madd (madd (mmul (d 0) (U3m 0 c)) (mmul (d 1) (U3m 1 c)))
      (mmul (d 2) (U3m 2 c)))) = 0 := by
  decide +kernel


/-! ### Z-distance -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zdist_eq {F : Type*} [Field F] [DecidableEq F] {ι : Type*} [Fintype ι]
    (L S : Submodule F (ι → F)) (d : ℕ)
    (hlow : ∀ v : ι → F, IsOrthTo v S → ¬ IsOrthTo v L → d ≤ hammingNorm v)
    (v : ι → F) (h1 : IsOrthTo v S) (h2 : ¬ IsOrthTo v L) (h3 : hammingNorm v ≤ d) :
    zDistanceOf L S = d := by
  apply le_antisymm
  · exact iInf_le_of_le v (iInf_le_of_le h1 (iInf_le_of_le h2 (by exact_mod_cast h3)))
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast hlow w a b

theorem two_supp {ι F : Type*} [Fintype ι] [Field F] [DecidableEq F] (i0 : ι) (v : ι → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : ι, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  classical
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨i0, i0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

set_option maxRecDepth 100000 in
theorem indep_model : ∀ c c' : Fin 12, c ≠ c' → ∀ a b : Fin 4,
    madd (mmul a (tbl 1 c)) (mmul b (tbl 1 c')) = 0 →
    madd (mmul a (tbl 2 c)) (mmul b (tbl 2 c')) = 0 →
    madd (mmul a (tbl 3 c)) (mmul b (tbl 3 c')) = 0 → a = 0 ∧ b = 0 := by
  decide +kernel

theorem single_model : ∀ c : Fin 12, ∀ a : Fin 4, mmul a (tbl 1 c) = 0 → mmul a (tbl 2 c) = 0 →
    mmul a (tbl 3 c) = 0 → a = 0 := by
  decide

def wm : Fin 12 → Fin 4 := ![1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem witness_model : ∀ a : Fin 4, msumN 12 (fun c => mmul (wm c) (tbl a c)) = ![2, 0, 0, 0] a := by
  decide

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem low (v : Fin 12 → F4) (hS : IsOrthTo v (stabSpace (mat418 ω) 1))
    (hL : ¬ IsOrthTo v (rowSpace (mat418 ω))) : 3 ≤ hammingNorm v := by
  have hr : ∀ a : Fin 4, 1 ≤ a.val → ∑ c, v c * emb ω (tbl a c) = 0 := by
    intro a ha
    have := hS (mat418 ω a) (Submodule.subset_span ⟨a, ha, rfl⟩)
    simpa [dotProduct, tbl_eq ω hω] using this
  have h1 := hr 1 (by decide)
  have h2 := hr 2 (by decide)
  have h3 := hr 3 (by decide)
  by_contra hlt
  push Not at hlt
  obtain ⟨p, q, hpq⟩ := two_supp 0 v (by omega)
  obtain ⟨a, ha⟩ := (emb_bij ω hω).2 (v p)
  obtain ⟨b, hb⟩ := (emb_bij ω hω).2 (v q)
  have hv0 : v = 0 := by
    by_cases hpq' : p = q
    · subst hpq'
      have red : ∀ j : Fin 4, ∑ c, v c * emb ω (tbl j c) = emb ω (mmul a (tbl j p)) := by
        intro j
        rw [Fintype.sum_eq_single p (fun u hu => by rw [hpq u hu hu, zero_mul]), ← ha,
          emb_mul ω hω]
      have z1 : mmul a (tbl 1 p) = 0 := emb_inj ω hω (((red 1).symm.trans h1 : _ = emb ω 0))
      have z2 : mmul a (tbl 2 p) = 0 := emb_inj ω hω (((red 2).symm.trans h2 : _ = emb ω 0))
      have z3 : mmul a (tbl 3 p) = 0 := emb_inj ω hω (((red 3).symm.trans h3 : _ = emb ω 0))
      have := single_model p a z1 z2 z3
      funext u
      by_cases hu : u = p
      · rw [hu, ← ha, this]; rfl
      · exact hpq u hu hu
    · have red : ∀ j : Fin 4, ∑ c, v c * emb ω (tbl j c) =
          emb ω (madd (mmul a (tbl j p)) (mmul b (tbl j q))) := by
        intro j
        rw [Fintype.sum_eq_add p q hpq' (fun u hu => by rw [hpq u hu.1 hu.2, zero_mul]), ← ha, ← hb,
          emb_add ω, emb_mul ω hω, emb_mul ω hω]
      have z1 := emb_inj ω hω (((red 1).symm.trans h1 : _ = emb ω 0))
      have z2 := emb_inj ω hω (((red 2).symm.trans h2 : _ = emb ω 0))
      have z3 := emb_inj ω hω (((red 3).symm.trans h3 : _ = emb ω 0))
      obtain ⟨h1', h2'⟩ := indep_model p q hpq' a b z1 z2 z3
      funext u
      by_cases hu : u = p
      · rw [hu, ← ha, h1']; rfl
      · by_cases hu' : u = q
        · rw [hu', ← hb, h2']; rfl
        · exact hpq u hu hu'
  apply hL
  rw [hv0]; intro w _; simp

theorem zdist : zDistance (mat418 ω) 1 = 3 := by
  unfold zDistance
  have hdot : ∀ a : Fin 4, (fun c => emb ω (wm c)) ⬝ᵥ mat418 ω a = emb ω (![2, 0, 0, 0] a) := by
    intro a
    unfold dotProduct
    simp only [tbl_eq ω hω, ← emb_mul ω hω]
    rw [← emb_msumN, witness_model]
  refine zdist_eq _ _ 3 (low ω hω) (fun c => emb ω (wm c)) ?_ ?_ ?_
  · unfold stabSpace; rw [orth_span]; rintro _ ⟨a, ha, rfl⟩
    rw [hdot]
    fin_cases a <;> simp at ha ⊢ <;> rfl
  · intro h
    have := h (mat418 ω 0) (Submodule.subset_span ⟨0, rfl⟩)
    rw [hdot] at this
    exact (omega_facts ω hω).1 this
  · unfold hammingNorm
    have hsub : (Finset.univ.filter fun c => emb ω (wm c) ≠ 0) ⊆ ({0, 1, 2} : Finset (Fin 12)) := by
      intro c hc
      have hc' : emb ω (wm c) ≠ 0 := by simpa using hc
      by_contra hn
      apply hc'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have : wm c = 0 := by
        fin_cases c <;> simp_all <;> rfl
      rw [this]; rfl
    exact (Finset.card_le_card hsub).trans (by decide)

end


/-! ### The dimension 6 and maximality -/

section
variable (ω : F4) (hω : ω ^ 2 = ω + 1)
include hω

theorem emb_ite (P : Prop) [Decidable P] : emb ω (if P then 1 else 0) = if P then (1 : F4) else 0 := by
  split_ifs <;> rfl

theorem finrank6 : Module.finrank F4 (orthSpace (Submodule.span F4
    {u | ∃ a b : Fin 4, 1 ≤ a.val ∧ 1 ≤ b.val ∧ u = mat418 ω a * mat418 ω b})) = 6 := by
  set W := Submodule.span F4 {u | ∃ a b : Fin 4, 1 ≤ a.val ∧ 1 ≤ b.val ∧ u = mat418 ω a * mat418 ω b}
    with hW
  let u : Fin 6 → (Fin 12 → F4) := fun i c => emb ω (U6m i c)
  have hu_mem : ∀ i, u i ∈ orthSpace W := by
    intro i
    show IsOrthTo (u i) W
    rw [hW, orth_span]
    rintro _ ⟨a, b, ha, hb, rfl⟩
    unfold dotProduct
    simp only [Pi.mul_apply, tbl_eq ω hω, u, ← emb_mul ω hω]
    rw [← emb_msumN, U6_orth_model i a b ha hb]; rfl
  have hfree : ∀ i k, u i (free6 k) = if i = k then 1 else 0 := by
    intro i k
    simp only [u, U6_free_model, emb_ite ω hω]
  have hli : LinearIndependent F4 u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have := congrFun hg (free6 k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfree, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    exact this
  have heq : orthSpace W = Submodule.span F4 (Set.range u) := by
    apply le_antisymm
    · intro v hv
      set w := v - ∑ i, v (free6 i) • u i with hwdef
      have hw_orth : w ∈ orthSpace W := Submodule.sub_mem _ hv
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu_mem i))
      have hw0 : ∀ c ∈ Finset.univ.image free6, w c = 0 := by
        intro c hc
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
        simp only [hwdef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfree,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      have hP : ∀ k : Fin 6, ∑ c, w c * emb ω (mmul (tbl (pa6 k) c) (tbl (pb6 k) c)) = 0 := by
        intro k
        have hk : mat418 ω (pa6 k) * mat418 ω (pb6 k) ∈ W :=
          Submodule.subset_span ⟨pa6 k, pb6 k, by fin_cases k <;> decide,
            by fin_cases k <;> decide, rfl⟩
        have := hw_orth _ hk
        unfold dotProduct at this
        simpa [Pi.mul_apply, tbl_eq ω hω, emb_mul ω hω] using this
      have hB : ∀ j ∉ Finset.univ.image free6, ∀ c ∉ Finset.univ.image free6,
          (if c = j then (1 : F4) else 0) =
            ∑ k, emb ω (B6m j k) * emb ω (mmul (tbl (pa6 k) c) (tbl (pb6 k) c)) := by
        intro j hj c hc
        have hj' : ∀ k, free6 k ≠ j := fun k h => hj (Finset.mem_image.mpr ⟨k, by simp, h⟩)
        have hc' : ∀ k, free6 k ≠ c := fun k h => hc (Finset.mem_image.mpr ⟨k, by simp, h⟩)
        rw [← emb_ite ω hω, B6_model j hj' c hc', emb_msumN]
        simp only [emb_mul ω hω]
      have hw := zero_of_linv w _ _ _ hw0 hP hB
      have hv' : v = ∑ i, v (free6 i) • u i := by rw [← sub_eq_zero]; exact hw
      rw [hv']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hu_mem i
  rw [heq, finrank_span_eq_card hli, Fintype.card_fin]

def ea10 : Fin 10 → Fin 5 := ![0, 0, 0, 0, 2, 2, 2, 3, 3, 4]
def eb10 : Fin 10 → Fin 5 := ![0, 2, 3, 4, 2, 3, 4, 3, 4, 4]

theorem maximal (v : Fin 12 → F4) : ¬ ThreeOrth (mat418ext ω v) 2 := by
  intro h
  have hea : ∀ k, mat418ext ω v (ea10 k) = mat418 ω (pa10 k) := by
    intro k; fin_cases k <;> rfl
  have heb : ∀ k, mat418ext ω v (eb10 k) = mat418 ω (pb10 k) := by
    intro k; fin_cases k <;> rfl
  have hne : ∀ k, eb10 k ≠ 1 := by decide
  have hP : ∀ k : Fin 10, ∑ c, v c * emb ω (mmul (tbl (pa10 k) c) (tbl (pb10 k) c)) = 0 := by
    intro k
    have e := h (ea10 k) (eb10 k) 1
    rw [if_neg (fun hh => hne k hh.2.1), hea, heb] at e
    rw [← e]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [tbl_eq ω hω, emb_mul ω hω]
    show v c * _ = _ * _ * v c
    ring
  have hv3 : ∑ c, v c * v c * v c = 1 := by
    have e := h 1 1 1
    rw [if_pos ⟨rfl, rfl, by decide⟩] at e
    exact e
  let u : Fin 3 → (Fin 12 → F4) := fun i c => emb ω (U3m i c)
  have hfree : ∀ i k, u i (free3 k) = if i = k then 1 else 0 := by
    intro i k
    simp only [u, U3_free_model, emb_ite ω hω]
  have hu_orth : ∀ i k, ∑ c, u i c * emb ω (mmul (tbl (pa10 k) c) (tbl (pb10 k) c)) = 0 := by
    intro i k
    simp only [u, ← emb_mul ω hω]
    rw [← emb_msumN, U3_orth_model i k]; rfl
  set w := v - ∑ i, v (free3 i) • u i with hwdef
  have hw0 : ∀ c ∈ Finset.univ.image free3, w c = 0 := by
    intro c hc
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hc
    simp only [hwdef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfree,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have hwP : ∀ k : Fin 10, ∑ c, w c * emb ω (mmul (tbl (pa10 k) c) (tbl (pb10 k) c)) = 0 := by
    intro k
    simp only [hwdef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hP k, Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hu_orth, mul_zero, Finset.sum_const_zero, sub_zero]
  have hB : ∀ j ∉ Finset.univ.image free3, ∀ c ∉ Finset.univ.image free3,
      (if c = j then (1 : F4) else 0) =
        ∑ k, emb ω (B10m j k) * emb ω (mmul (tbl (pa10 k) c) (tbl (pb10 k) c)) := by
    intro j hj c hc
    have hj' : ∀ k, free3 k ≠ j := fun k h => hj (Finset.mem_image.mpr ⟨k, by simp, h⟩)
    have hc' : ∀ k, free3 k ≠ c := fun k h => hc (Finset.mem_image.mpr ⟨k, by simp, h⟩)
    rw [← emb_ite ω hω, B10_model j hj' c hc', emb_msumN]
    simp only [emb_mul ω hω]
  have hw := zero_of_linv w _ _ _ hw0 hwP hB
  have hv' : ∀ c, v c = ∑ i, v (free3 i) * u i c := by
    intro c
    have := congrFun hw c
    simp only [hwdef, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, sub_eq_zero] at this
    exact this
  obtain ⟨d0, hd0⟩ := (emb_bij ω hω).2 (v (free3 0))
  obtain ⟨d1, hd1⟩ := (emb_bij ω hω).2 (v (free3 1))
  obtain ⟨d2, hd2⟩ := (emb_bij ω hω).2 (v (free3 2))
  have hvc : ∀ c, v c = emb ω (madd (madd (mmul d0 (U3m 0 c)) (mmul d1 (U3m 1 c))) (mmul d2 (U3m 2 c))) := by
    intro c
    rw [hv' c, Fin.sum_univ_three, ← hd0, ← hd1, ← hd2]
    simp only [u, emb_add ω, emb_mul ω hω]
  have hzero : ∑ c, v c * v c * v c = 0 := by
    have := cube_model ![d0, d1, d2]
    have e2 : ∑ c, v c * v c * v c = emb ω (msumN 12 (fun c => mpow3 (madd (madd (mmul d0 (U3m 0 c))
        (mmul d1 (U3m 1 c))) (mmul d2 (U3m 2 c))))) := by
      rw [emb_msumN]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hvc c, mpow3, emb_mul ω hω, emb_mul ω hω]; ring
    rw [e2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [this]; rfl
  rw [hzero] at hv3
  exact zero_ne_one hv3

end

end A19C418

open A19C418 in
theorem solution (ω : BinField 2) (hω : ω ^ 2 = ω + 1) :
    IsXGenerator (mat418 ω) 1 ∧ ThreeOrth (mat418 ω) 1 ∧ zDistance (mat418 ω) 1 = 3 ∧
      (∀ c : Fin 12, ![mat418 ω 3 c, mat418 ω 2 c, mat418 ω 1 c] ≠ 0 ∧
        mat418 ω 2 c ^ 2 * mat418 ω 1 c + mat418 ω 2 c * mat418 ω 1 c ^ 2 ≠ mat418 ω 3 c ^ 3) ∧
      (∀ c c' : Fin 12, (∃ l : BinField 2, l ≠ 0 ∧
          ![mat418 ω 3 c, mat418 ω 2 c, mat418 ω 1 c] = l • ![mat418 ω 3 c', mat418 ω 2 c', mat418 ω 1 c']) →
        c = c') ∧
      Module.finrank (BinField 2)
          (orthSpace (Submodule.span (BinField 2)
            {u | ∃ a b : Fin 4, 1 ≤ a.val ∧ 1 ≤ b.val ∧ u = mat418 ω a * mat418 ω b})) = 6 ∧
      ∀ v : Fin 12 → BinField 2, ¬ ThreeOrth (mat418ext ω v) 2 :=
  ⟨xgen ω hω, threeOrth ω hω, zdist ω hω, cols ω hω, nonprop ω hω, finrank6 ω hω, maximal ω hω⟩
