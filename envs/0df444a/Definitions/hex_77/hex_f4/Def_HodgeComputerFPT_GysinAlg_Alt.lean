-- Prove2me | Definitions.hex_77.hex_f4.Def_HodgeComputerFPT_GysinAlg_Alt
-- name    : HodgeComputerFPT_GysinAlg_Alt
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:17:01.581393+00:00
-- url     : https://prove2.me/theorems/77f449bb-6c5b-5d0d-93f2-aaa66fc42dee
-- title:
--   HodgeComputer definitions: GysinAlg Alt
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GysinAlg_Alt` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGysinAlg.lean

import Definitions.hex_a2.hex_76.Def_HodgeComputerFPT_GysinAlg_Core

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace FptCech

open HodgeComputer.CechDeRham

universe u v

section AlternatingBubbleSort

/-- Inversion count of a 3-tuple in `Fin 5`. -/
def inv3 (a b c : Fin 5) : ℕ :=
  (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if c < b then 1 else 0)

/-- Inversion count of a 4-tuple in `Fin 5`. -/
def inv4 (a b c d : Fin 5) : ℕ :=
  (if b < a then 1 else 0) + (if c < a then 1 else 0) + (if d < a then 1 else 0) +
  (if c < b then 1 else 0) + (if d < b then 1 else 0) + (if d < c then 1 else 0)

/-- Alternating bubble-sort reduction for a 3-variable Čech coboundary `δF(a,b,c,d)`:
if `F` is alternating and `δF = 0` on strictly increasing 4-tuples satisfying a predicate `P`
on each index, then `δF = 0` on ALL 4-tuples satisfying `P`! -/
lemma alt3_cech_eq_zero {M : Type*} [AddCommGroup M]
    (P : Fin 5 → Prop)
    (F : Fin 5 → Fin 5 → Fin 5 → M)
    (h01 : ∀ a b c, F a b c = -F b a c)
    (h12 : ∀ a b c, F a b c = -F a c b)
    (hdiag : ∀ a c, F a a c = 0)
    (hord : ∀ a b c d : Fin 5, P a → P b → P c → P d →
      a < b → b < c → c < d → F b c d - F a c d + F a b d - F a b c = 0)
    {a b c d : Fin 5} (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    F b c d - F a c d + F a b d - F a b c = 0 := by
  let δ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → M := fun w x y z =>
    F x y z - F w y z + F w x z - F w x y
  have hδ01 : ∀ w x y z, δ x w y z = -δ w x y z := fun w x y z => by
    dsimp only [δ]
    rw [h01 x w z, h01 x w y]; abel
  have hδ12 : ∀ w x y z, δ w y x z = -δ w x y z := fun w x y z => by
    dsimp only [δ]
    rw [h01 y x z, h12 w y x]; abel
  have hδ23 : ∀ w x y z, δ w x z y = -δ w x y z := fun w x y z => by
    dsimp only [δ]
    rw [h12 x z y, h12 w z y]; abel
  have hδdiag01 : ∀ w y z, δ w w y z = 0 := fun w y z => by
    dsimp only [δ]
    rw [hdiag w z, hdiag w y]; abel
  have hrec : ∀ (n : ℕ) (w x y z : Fin 5), P w → P x → P y → P z → inv4 w x y z ≤ n →
      δ w x y z = 0 := by
    intro n
    induction n with
    | zero =>
      intro w x y z hw hx hy hz hinv
      have hwx : ¬ x < w := by simp only [inv4] at hinv; split_ifs at hinv <;> omega
      have hxy : ¬ y < x := by simp only [inv4] at hinv; split_ifs at hinv <;> omega
      have hyz : ¬ z < y := by simp only [inv4] at hinv; split_ifs at hinv <;> omega
      rcases eq_or_lt_of_le (not_lt.mp hwx) with rfl | hlt1
      · exact hδdiag01 w y z
      · rcases eq_or_lt_of_le (not_lt.mp hxy) with rfl | hlt2
        · have h12' : F w x x = 0 := by
            have h0 : F x x w = 0 := hdiag x w
            have h1 : F w x x = -F x w x := h01 w x x
            have h2 : F x w x = -F x x w := h12 x w x
            rw [h1, h2, h0, neg_zero, neg_zero]
          dsimp only [δ]
          rw [hdiag x z, h12']; abel
        · rcases eq_or_lt_of_le (not_lt.mp hyz) with rfl | hlt3
          · have h23' : ∀ u, F u y y = 0 := fun u => by
              rw [h01 u y y, h12 y u y, hdiag y u, neg_zero, neg_zero]
            dsimp only [δ]
            rw [h23' x, h23' w]; abel
          · exact hord w x y z hw hx hy hz hlt1 hlt2 hlt3
    | succ k ih =>
      intro w x y z hw hx hy hz hinv
      by_cases h1 : x < w
      · rw [← neg_eq_zero, ← hδ01]
        apply ih x w y z hx hw hy hz
        simp only [inv4] at hinv ⊢
        have h1' : ¬ w < x := not_lt.mpr (le_of_lt h1)
        simp only [h1, h1', ↓reduceIte] at hinv ⊢
        omega
      · by_cases h2 : y < x
        · rw [← neg_eq_zero, ← hδ12]
          apply ih w y x z hw hy hx hz
          simp only [inv4] at hinv ⊢
          have h2' : ¬ x < y := not_lt.mpr (le_of_lt h2)
          simp only [h2, h2', ↓reduceIte] at hinv ⊢
          omega
        · by_cases h3 : z < y
          · rw [← neg_eq_zero, ← hδ23]
            apply ih w x z y hw hx hz hy
            simp only [inv4] at hinv ⊢
            have h3' : ¬ y < z := not_lt.mpr (le_of_lt h3)
            simp only [h3, h3', ↓reduceIte] at hinv ⊢
            omega
          · apply ih w x y z hw hx hy hz
            have hinv0 : inv4 w x y z = 0 := by
              have hle1 : w ≤ x := not_lt.mp h1
              have hle2 : x ≤ y := not_lt.mp h2
              have hle3 : y ≤ z := not_lt.mp h3
              simp only [inv4]
              have : ¬ y < w := not_lt.mpr (hle1.trans hle2)
              have : ¬ z < w := not_lt.mpr ((hle1.trans hle2).trans hle3)
              have : ¬ z < x := not_lt.mpr (hle2.trans hle3)
              simp [*]
            omega
  exact hrec (inv4 a b c d) a b c d ha hb hc hd (le_refl _)

/-- Alternating bubble-sort reduction for `δG(a,b,c) = D(a,b,c)` on 3-tuples. -/
lemma alt2_cech_eq {M : Type*} [AddCommGroup M]
    (P : Fin 5 → Prop)
    (G : Fin 5 → Fin 5 → M)
    (D : Fin 5 → Fin 5 → Fin 5 → M)
    (hGswap : ∀ a b, G a b = -G b a)
    (hGdiag : ∀ a, G a a = 0)
    (hD01 : ∀ a b c, D a b c = -D b a c)
    (hD12 : ∀ a b c, D a b c = -D a c b)
    (hDdiag : ∀ a c, D a a c = 0)
    (hord : ∀ a b c : Fin 5, P a → P b → P c → a < b → b < c →
      G b c - G a c + G a b = D a b c)
    {a b c : Fin 5} (ha : P a) (hb : P b) (hc : P c) :
    G b c - G a c + G a b = D a b c := by
  let E : Fin 5 → Fin 5 → Fin 5 → M := fun w x y => (G x y - G w y + G w x) - D w x y
  have hE01 : ∀ w x y, E x w y = -E w x y := fun w x y => by
    dsimp only [E]; rw [hGswap x w, hD01 x w y]; abel
  have hE12 : ∀ w x y, E w y x = -E w x y := fun w x y => by
    dsimp only [E]; rw [hGswap y x, hD12 w y x]; abel
  have hEdiag01 : ∀ w y, E w w y = 0 := fun w y => by
    dsimp only [E]; rw [hGdiag w, hDdiag w y]; abel
  have hEdiag12 : ∀ w x, E w x x = 0 := fun w x => by
    dsimp only [E]
    have hD : D w x x = 0 := by rw [hD01 w x x, hD12 x w x, hDdiag x w, neg_zero, neg_zero]
    rw [hGdiag x, hD]; abel
  have hrec : ∀ (n : ℕ) (w x y : Fin 5), P w → P x → P y → inv3 w x y ≤ n → E w x y = 0 := by
    intro n
    induction n with
    | zero =>
      intro w x y hw hx hy hinv
      have hwx : ¬ x < w := by simp only [inv3] at hinv; split_ifs at hinv <;> omega
      have hxy : ¬ y < x := by simp only [inv3] at hinv; split_ifs at hinv <;> omega
      rcases eq_or_lt_of_le (not_lt.mp hwx) with rfl | hlt1
      · exact hEdiag01 w y
      · rcases eq_or_lt_of_le (not_lt.mp hxy) with rfl | hlt2
        · exact hEdiag12 w x
        · exact sub_eq_zero.mpr (hord w x y hw hx hy hlt1 hlt2)
    | succ k ih =>
      intro w x y hw hx hy hinv
      by_cases h1 : x < w
      · rw [← neg_eq_zero, ← hE01]
        apply ih x w y hx hw hy
        simp only [inv3] at hinv ⊢
        have h1' : ¬ w < x := not_lt.mpr (le_of_lt h1)
        simp only [h1, h1', ↓reduceIte] at hinv ⊢
        omega
      · by_cases h2 : y < x
        · rw [← neg_eq_zero, ← hE12]
          apply ih w y x hw hy hx
          simp only [inv3] at hinv ⊢
          have h2' : ¬ x < y := not_lt.mpr (le_of_lt h2)
          simp only [h2, h2', ↓reduceIte] at hinv ⊢
          omega
        · apply ih w x y hw hx hy
          have hinv0 : inv3 w x y = 0 := by
            have hle1 : w ≤ x := not_lt.mp h1
            have hle2 : x ≤ y := not_lt.mp h2
            simp only [inv3]
            have : ¬ y < w := not_lt.mpr (hle1.trans hle2)
            simp [*]
          omega
  exact sub_eq_zero.mp (hrec (inv3 a b c) a b c ha hb hc (le_refl _))

end AlternatingBubbleSort

section AlternatingGysinForms

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

/-- Ordered 2-form `a_{ijk} ∈ Ω²_{A/K}` (`0` unless `(i,j,k)` is one of the 9 nonzero ordered triples). -/
def gysinAOrd (f : Fin 6 → A) (i j k : Fin 5) : deRhamModule K A 2 :=
  match i.1, j.1, k.1 with
  | 0, 1, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3) then
      ⟨rawA013 f h.1 h.2.1 h.2.2, rawA013_mem _ _ _ _⟩ else 0
  | 0, 2, 3 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      ⟨rawA023 f h.1 h.2.1 h.2.2, rawA023_mem _ _ _ _⟩ else 0
  | 1, 2, 3 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) then
      ⟨rawA123 f h.1 h.2.1 h.2.2, rawA123_mem _ _ _ _⟩ else 0
  | 1, 2, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      ⟨rawA124 f h.1 h.2.1 h.2.2, rawA124_mem _ _ _ _⟩ else 0
  | 0, 1, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) then
      ⟨rawA014 f h.1 h.2.1 h.2.2, rawA014_mem _ _ _ _⟩ else 0
  | 0, 2, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) then
      ⟨rawA024 f h.1 h.2.1 h.2.2, rawA024_mem _ _ _ _⟩ else 0
  | 1, 3, 4 => if h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      ⟨rawA134 f h.1 h.2.1 h.2.2, rawA134_mem _ _ _ _⟩ else 0
  | 0, 3, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      ⟨rawA034 f h.1 h.2.1 h.2.2, rawA034_mem _ _ _ _⟩ else 0
  | 2, 3, 4 => if h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) then
      ⟨rawA234 f h.1 h.2.1 h.2.2, rawA234_mem _ _ _ _⟩ else 0
  | _, _, _ => 0

/-- Fully alternating 2-form `a_{ijk} ∈ Ω²_{A/K}` defined for all `i j k : Fin 5`. -/
def gysinA (f : Fin 6 → A) (i j k : Fin 5) : deRhamModule K A 2 :=
  if i < j ∧ j < k then gysinAOrd f i j k
  else if i < k ∧ k < j then -gysinAOrd f i k j
  else if j < i ∧ i < k then -gysinAOrd f j i k
  else if j < k ∧ k < i then gysinAOrd f j k i
  else if k < i ∧ i < j then gysinAOrd f k i j
  else if k < j ∧ j < i then -gysinAOrd f k j i
  else 0

/-- Fully alternating 3-form `b_{ij} ∈ Ω³_{A/K}` defined for all `i j : Fin 5`. -/
def gysinB (f : Fin 6 → A) (i j : Fin 5) : deRhamModule K A 3 :=
  match i.1, j.1 with
  | 2, 3 => if h : IsUnit (f 2) ∧ IsUnit (f 3) then ⟨rawB23 f h.1 h.2, rawB23_mem _ _ _⟩ else 0
  | 3, 2 => if h : IsUnit (f 2) ∧ IsUnit (f 3) then -⟨rawB23 f h.1 h.2, rawB23_mem _ _ _⟩ else 0
  | 0, 4 => if h : IsUnit (f 0) ∧ IsUnit (f 4) then ⟨rawB04 f h.1 h.2, rawB04_mem _ _ _⟩ else 0
  | 4, 0 => if h : IsUnit (f 0) ∧ IsUnit (f 4) then -⟨rawB04 f h.1 h.2, rawB04_mem _ _ _⟩ else 0
  | _, _ => 0

omit [CharZero K] in
lemma gysinA_swap01 (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) f i j k = -gysinA (K := K) f j i k := by
  unfold gysinA
  split_ifs <;> first | (simp; done) | omega

omit [CharZero K] in
lemma gysinA_swap12 (f : Fin 6 → A) (i j k : Fin 5) :
    gysinA (K := K) f i j k = -gysinA (K := K) f i k j := by
  unfold gysinA
  split_ifs <;> first | (simp; done) | omega

omit [CharZero K] in
lemma gysinA_diag01 (f : Fin 6 → A) (i k : Fin 5) :
    gysinA (K := K) f i i k = 0 := by
  unfold gysinA
  split_ifs <;> first | rfl | omega

omit [CharZero K] in
lemma gysinB_swap (f : Fin 6 → A) (i j : Fin 5) :
    gysinB (K := K) f i j = -gysinB (K := K) f j i := by
  unfold gysinB
  fin_cases i <;> fin_cases j <;> dsimp <;> split_ifs <;> simp

omit [CharZero K] in
lemma gysinB_diag (f : Fin 6 → A) (i : Fin 5) :
    gysinB (K := K) f i i = 0 := by
  unfold gysinB
  fin_cases i <;> rfl

omit [CharZero K] in
lemma gysinA_lt_three (f : Fin 6 → A) {i j k : Fin 5}
    (hi : i.1 < 3) (hj : j.1 < 3) (hk : k.1 < 3) :
    gysinA (K := K) f i j k = 0 := by
  have hord : ∀ a b c : Fin 5, a.1 < 3 → b.1 < 3 → c.1 < 3 → gysinAOrd (K := K) f a b c = 0 := by
    intro a b c ha hb hc
    unfold gysinAOrd
    split <;> first | omega | rfl
  unfold gysinA
  split_ifs <;> simp [hord, hi, hj, hk]

omit [CharZero K] in
lemma gysinB_lt_three (f : Fin 6 → A) {i j : Fin 5} (hi : i.1 < 3) (hj : j.1 < 3) :
    gysinB (K := K) f i j = 0 := by
  unfold gysinB
  split <;> first | omega | rfl

omit [CharZero K] in
lemma gysinA_map {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (f : Fin 6 → A) {i j k : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc)) (uk : IsUnit (f k.castSucc)) :
    deRhamMap φ 2 (gysinA (K := K) f i j k) = gysinA (K := K) (φ ∘ f) i j k := by
  have hord : ∀ (a b c : Fin 5),
      IsUnit (f a.castSucc) → IsUnit (f b.castSucc) → IsUnit (f c.castSucc) →
      deRhamMap φ 2 (gysinAOrd (K := K) f a b c) = gysinAOrd (K := K) (φ ∘ f) a b c := by
    intro a b c ua ub uc
    apply Subtype.ext
    change deRhamAlgMap φ (gysinAOrd (K := K) f a b c).1 = (gysinAOrd (K := K) (φ ∘ f) a b c).1
    unfold gysinAOrd
    split
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 1 := Fin.ext h2; have hc : c = 3 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 3) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA013_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 3 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA023_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 1 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 3 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA123_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 1 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA124_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 1 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA014_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 2 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA024_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 1 := Fin.ext h1; have hb : b = 3 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 1) ∧ IsUnit ((φ ∘ f) 3) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA134_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 0 := Fin.ext h1; have hb : b = 3 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 3) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA034_map φ f ua ub uc
    · next h1 h2 h3 =>
      have ha : a = 2 := Fin.ext h1; have hb : b = 3 := Fin.ext h2; have hc : c = 4 := Fin.ext h3
      subst ha hb hc
      rw [dif_pos (show IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4) from ⟨ua, ub, uc⟩),
          dif_pos (show IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) ∧ IsUnit ((φ ∘ f) 4) from
            ⟨ua.map φ.toRingHom, ub.map φ.toRingHom, uc.map φ.toRingHom⟩)]
      exact rawA234_map φ f ua ub uc
    · exact map_zero _
  unfold gysinA
  split_ifs <;> simp only [map_neg, map_zero, hord, ui, uj, uk]

omit [CharZero K] in
lemma gysinB_map {B : Type v} [CommRing B] [Algebra K B] (φ : A →ₐ[K] B)
    (f : Fin 6 → A) {i j : Fin 5}
    (ui : IsUnit (f i.castSucc)) (uj : IsUnit (f j.castSucc)) :
    deRhamMap φ 3 (gysinB (K := K) f i j) = gysinB (K := K) (φ ∘ f) i j := by
  apply Subtype.ext
  change deRhamAlgMap φ (gysinB (K := K) f i j).1 = (gysinB (K := K) (φ ∘ f) i j).1
  unfold gysinB
  split
  · next h1 h2 =>
    have hi : i = 2 := Fin.ext h1; have hj : j = 3 := Fin.ext h2; subst hi hj
    rw [dif_pos (show IsUnit (f 2) ∧ IsUnit (f 3) from ⟨ui, uj⟩),
        dif_pos (show IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from ⟨ui.map φ.toRingHom, uj.map φ.toRingHom⟩)]
    exact rawB23_map φ f ui uj
  · next h1 h2 =>
    have hi : i = 3 := Fin.ext h1; have hj : j = 2 := Fin.ext h2; subst hi hj
    rw [dif_pos (show IsUnit (f 2) ∧ IsUnit (f 3) from ⟨uj, ui⟩),
        dif_pos (show IsUnit ((φ ∘ f) 2) ∧ IsUnit ((φ ∘ f) 3) from ⟨uj.map φ.toRingHom, ui.map φ.toRingHom⟩)]
    simpa only [Submodule.coe_neg, map_neg] using congrArg Neg.neg (rawB23_map φ f uj ui)
  · next h1 h2 =>
    have hi : i = 0 := Fin.ext h1; have hj : j = 4 := Fin.ext h2; subst hi hj
    rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 4) from ⟨ui, uj⟩),
        dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 4) from ⟨ui.map φ.toRingHom, uj.map φ.toRingHom⟩)]
    exact rawB04_map φ f ui uj
  · next h1 h2 =>
    have hi : i = 4 := Fin.ext h1; have hj : j = 0 := Fin.ext h2; subst hi hj
    rw [dif_pos (show IsUnit (f 0) ∧ IsUnit (f 4) from ⟨uj, ui⟩),
        dif_pos (show IsUnit ((φ ∘ f) 0) ∧ IsUnit ((φ ∘ f) 4) from ⟨uj.map φ.toRingHom, ui.map φ.toRingHom⟩)]
    simpa only [Submodule.coe_neg, map_neg] using congrArg Neg.neg (rawB04_map φ f uj ui)
  · exact map_zero _

end AlternatingGysinForms

/-- Bundled scaling invariance and Čech 2-cocycle identities for `gysinA` and `gysinB`. -/
structure GysinAlgScaleCechBundle : Prop where
  gysinA_scale :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      (L : Aˣ) (f : Fin 6 → A) (i j k : Fin 5),
      gysinA (K := K) (scaleF L f) i j k = gysinA (K := K) f i j k
  gysinB_scale :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      (L : Aˣ) (f : Fin 6 → A) (i j : Fin 5),
      gysinB (K := K) (scaleF L f) i j = gysinB (K := K) f i j
  gysinA_cech :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {f : Fin 6 → A}, f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0 →
      ∀ {i₀ i₁ i₂ i₃ : Fin 5},
        IsUnit (f i₀.castSucc) → IsUnit (f i₁.castSucc) →
        IsUnit (f i₂.castSucc) → IsUnit (f i₃.castSucc) →
        gysinA (K := K) f i₁ i₂ i₃ - gysinA f i₀ i₂ i₃ + gysinA f i₀ i₁ i₃ - gysinA f i₀ i₁ i₂ = 0

/-- Bundled exterior derivative identities (`δ b = d a` and `d b = 0`) for `gysinA` and `gysinB`. -/
structure GysinAlgDiffBundle : Prop where
  gysinB_cech_eq_diff :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {f : Fin 6 → A}, f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0 →
      ∀ {i₀ i₁ i₂ : Fin 5},
        IsUnit (f i₀.castSucc) → IsUnit (f i₁.castSucc) → IsUnit (f i₂.castSucc) →
        gysinB (K := K) f i₁ i₂ - gysinB f i₀ i₂ + gysinB f i₀ i₁ =
          deRhamDiff K A 2 (gysinA (K := K) f i₀ i₁ i₂)
  gysinB_diff_eq_zero :
    ∀ {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
      {f : Fin 6 → A}, f 2 * f 3 + f 0 * f 4 + f 1 * f 5 = 0 →
      ∀ (i₀ i₁ : Fin 5),
        deRhamDiff K A 3 (gysinB (K := K) f i₀ i₁) = 0

end FptCech


