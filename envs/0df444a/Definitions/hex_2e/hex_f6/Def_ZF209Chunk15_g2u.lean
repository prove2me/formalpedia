-- Prove2me | Definitions.hex_2e.hex_f6.Def_ZF209Chunk15_g2u
-- name    : ZF209Chunk15_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:02:16.759013+00:00
-- url     : https://prove2.me/theorems/2ef6d15e-bdcc-5357-8e7e-923118d5cfdf
-- title:
--   ZF209Chunk15_g2u
-- statement:
--   ZF209Chunk15_g2u is a chunk in the ZF209 development, following the published ZF209Chunk14b_g2u chunk. It continues the model replay argument, importing only that published predecessor chunk (plus Mathlib).

module

public import Definitions.hex_3d.hex_a7.Def_ZF209Chunk14b_g2u
public import Mathlib.Algebra.Order.Ring.Basic

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
@[expose] public section

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential.Pow2 (from Vendor/Foundation/FirstOrder/Arithmetic/Exponential/Pow2.lean) -/


section
/-!
# On $\mathrm{Pow2}(x)$ and $\mathrm{BitLen}(x, y)$

$\mathrm{Pow2}(n)$ is a property that holds iff $n = 2^i$ for some $i$.
-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

section IOpen

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻]

def Pow2 (a : V) : Prop := 0 < a ∧ ∀ r ≤ a, 1 < r → r ∣ a → 2 ∣ r

def _root_.FFL.FirstOrder.Arithmetic.pow2Def : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 0)]) (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 1), (Semiterm.bvar 0)]) (@HArrow.hArrow _ _ _ Arrow.instHArrow (dvd.val ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (dvd.val ⇜ ((Semiterm.numeral 2) :> ((Semiterm.bvar 0) :> (![]))))))))

instance pow2_defined : 𝚺ᴬ₀-Predicate (Pow2 : V → Prop) via pow2Def := .mk fun v ↦ by
  simp [Semiformula.eval_substs, Pow2, pow2Def, le_iff_lt_succ]

instance pow2_definable : 𝚺ᴬ₀-Predicate (Pow2 : V → Prop) := pow2_defined.to_definable

lemma Pow2.pos {a : V} (h : Pow2 a) : 0 < a := h.1

lemma Pow2.dvd {a : V} (h : Pow2 a) {r} (hr : r ≤ a) : 1 < r → r ∣ a → 2 ∣ r := h.2 r hr

@[simp] lemma pow2_one : Pow2 (1 : V) := ⟨by simp, by
  intro r hr hhr hd
  rcases show r = 0 ∨ r = 1 from le_one_iff_eq_zero_or_one.mp hr with (rfl | rfl)
  · simp
  · simp at hhr⟩

@[simp] lemma not_pow2_zero : ¬Pow2 (0 : V) := by
  intro h; have := h.pos; simp at this

lemma Pow2.two_dvd {a : V} (h : Pow2 a) (lt : 1 < a) : 2 ∣ a := h.dvd (le_refl _) lt (by simp)

lemma Pow2.two_dvd' {a : V} (h : Pow2 a) (lt : a ≠ 1) : 2 ∣ a :=
  h.dvd (le_refl _) (by
    by_contra A
    rcases show a = 0 ∨ a = 1 by simpa [le_one_iff_eq_zero_or_one] using A
      with (rfl | rfl) <;> simp at h lt)
    (by simp)

lemma Pow2.of_dvd {a b : V} (h : b ∣ a) : Pow2 a → Pow2 b := by
  intro ha
  have : 0 < b := by
    by_contra e
    have : a = 0 := by simpa [show b = 0 from by simpa using e] using h
    rcases this with rfl
    simpa using ha.pos
  exact ⟨this, fun r hr ltr hb ↦
    ha.dvd (show r ≤ a from le_trans hr (le_of_dvd ha.pos h)) ltr (dvd_trans hb h)⟩

lemma pow2_mul_two {a : V} : Pow2 (2 * a) ↔ Pow2 a :=
  ⟨by intro H
      have : ∀ r ≤ a, 1 < r → r ∣ a → 2 ∣ r := by
        intro r hr ltr dvd
        exact H.dvd (show r ≤ 2 * a from le_trans hr (le_mul_of_one_le_left (by simp) one_le_two))
          ltr (Dvd.dvd.mul_left dvd 2)
      exact ⟨by simpa using H.pos, this⟩,
   by intro H
      exact ⟨by simpa using H.pos, by
        intro r _ hr hd
        rcases two_prime.left_dvd_or_dvd_right_of_dvd_mul hd with (hd | hd)
        · exact hd
        · exact H.dvd (show r ≤ a from le_of_dvd H.pos hd) hr hd⟩⟩

lemma pow2_mul_four {a : V} : Pow2 (4 * a) ↔ Pow2 a := by
  simp [←two_mul_two_eq_four, mul_assoc, pow2_mul_two]

lemma Pow2.elim {p : V} : Pow2 p ↔ p = 1 ∨ ∃ q, p = 2 * q ∧ Pow2 q :=
  ⟨by intro H
      by_cases hp : 1 < p
      · have : 2 ∣ p := H.two_dvd hp
        rcases this with ⟨q, rfl⟩
        right; exact ⟨q, rfl, pow2_mul_two.mp H⟩
      · have : p = 1 := le_antisymm (by simpa using hp) (pos_iff_one_le.mp H.pos)
        left; exact this,
   by rintro (rfl | ⟨q, rfl, hq⟩) <;> simp [pow2_one, pow2_mul_two, *]⟩

@[simp] lemma pow2_two : Pow2 (2 : V) := Pow2.elim.mpr (Or.inr ⟨1, by simp⟩)

lemma Pow2.div_two {p : V} (h : Pow2 p) (ne : p ≠ 1) : Pow2 (p / 2) := by
  rcases Pow2.elim.mp h with (rfl | ⟨q, rfl, pq⟩)
  · simp at ne
  simpa

lemma Pow2.two_mul_div_two {p : V} (h : Pow2 p) (ne : p ≠ 1) : 2 * (p / 2) = p := by
  rcases Pow2.elim.mp h with (rfl | ⟨q, rfl, _⟩)
  · simp at ne
  simp

lemma Pow2.div_two_mul_two {p : V} (h : Pow2 p) (ne : p ≠ 1) : (p / 2) * 2 = p := by
  simp [mul_comm, h.two_mul_div_two ne]

lemma Pow2.elim' {p : V} : Pow2 p ↔ p = 1 ∨ 1 < p ∧ ∃ q, p = 2 * q ∧ Pow2 q := by
  by_cases hp : 1 < p
  · simpa [hp] using Pow2.elim
  · have : p = 0 ∨ p = 1 := le_one_iff_eq_zero_or_one.mp (show p ≤ 1 from by simpa using hp)
    rcases this with (rfl | rfl) <;> simp

section LenBit

/-- $\mathrm{LenBit} (2^i, a) \iff \text{$i$th-bit of $a$ is $1$}$. -/
def LenBit (i a : V) : Prop := ¬2 ∣ (a / i)

def _root_.FFL.FirstOrder.Arithmetic.lenbitDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (divDef.val ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![]))))) (@HTilde.hTilde _ _ Tilde.instHTilde (dvd.val ⇜ ((Semiterm.numeral 2) :> ((Semiterm.bvar 0) :> (![])))))))

instance lenbit_defined : 𝚺ᴬ₀-Relation (LenBit : V → V → Prop) via lenbitDef := .mk fun v ↦ by
  simp [lenbitDef, LenBit]

instance lenbit_definable : 𝚺ᴬ₀-Relation (LenBit : V → V → Prop) := lenbit_defined.to_definable

lemma LenBit.le {i a : V} (h : LenBit i a) : i ≤ a := by
  by_contra A; simp [LenBit, show a < i from by simpa using A] at h

lemma not_lenbit_of_lt {i a : V} (h : a < i) : ¬LenBit i a := by
  intro A; exact not_le.mpr h A.le

@[simp] lemma LenBit.zero (a : V) : ¬LenBit 0 a := by simp [LenBit]

@[simp] lemma LenBit.on_zero (a : V) : ¬LenBit a 0 := by simp [LenBit]

lemma LenBit.one (a : V) : LenBit 1 a ↔ ¬2 ∣ a := by simp [LenBit]

lemma LenBit.iff_rem {i a : V} : LenBit i a ↔ (a / i) % 2 = 1 := by
  simp only [LenBit]
  rcases mod_two (a / i) with (h | h) <;> simp [h, ←mod_eq_zero_iff_dvd]

lemma not_lenbit_iff_rem {i a : V} : ¬LenBit i a ↔ (a / i) % 2 = 0 := by
  simp [LenBit, ←mod_eq_zero_iff_dvd]

@[simp] lemma LenBit.self {a : V} (pos : 0 < a) : LenBit a a := by simp [LenBit.iff_rem, pos]

lemma LenBit.mod {i a k : V} (h : 2 * i ∣ k) : LenBit i (a % k) ↔ LenBit i a := by
  have : 0 ≤ i := Arithmetic.zero_le i
  rcases (eq_or_lt_of_le this) with (rfl | pos)
  · simp
  rcases h with ⟨k', hk'⟩
  calc
    LenBit i (a % k) ↔ ((a % k) / i) % 2 = 1                          := LenBit.iff_rem
    _                ↔ ((2 * k') * (a / k) + a % k / i) % 2 = 1       := by simp [mul_assoc]
    _                ↔ (((2 * k') * (a / k) * i + a % k) / i) % 2 = 1 := by
      simp [div_mul_add_self, pos]
    _                ↔ ((k * (a / k) + a % k) / i) % 2 = 1            := iff_of_eq (by
      congr 3
      simp [mul_right_comm _ (a / k), mul_right_comm 2 k' i, ←hk'])
    _                ↔ LenBit i a                                     := by
      simp [div_add_mod a k, LenBit.iff_rem]

@[simp] lemma LenBit.mod_two_mul_self {a i : V} : LenBit i (a % (2 * i)) ↔ LenBit i a :=
  LenBit.mod (by simp)

lemma LenBit.add {i a b : V} (h : 2 * i ∣ b) : LenBit i (a + b) ↔ LenBit i a := by
  have : 0 ≤ i := Arithmetic.zero_le i
  rcases (eq_or_lt_of_le this) with (rfl | pos)
  · simp
  rcases h with ⟨b', hb'⟩
  have hb' : b = 2 * b' * i := by simp [hb', mul_right_comm]
  calc
    LenBit i (a + b) ↔ ((a + b) / i) % 2 = 1    := LenBit.iff_rem
    _                ↔ (a / i + 2 * b') % 2 = 1 := by rw [hb', div_add_mul_self _ _ pos]
    _                ↔ LenBit i a               := by simp [LenBit.iff_rem]

lemma LenBit.add_self {i a : V} (h : a < i) : LenBit i (a + i) := by
  have pos : 0 < i := by exact pos_of_gt h
  simp [LenBit.iff_rem, div_add_self_right _ pos, h]

lemma LenBit.add_self_of_not_lenbit {a i : V} (pos : 0 < i) (h : ¬LenBit i a) :
    LenBit i (a + i) := by
  have : a / i % 2 = 0 := by simpa [LenBit.iff_rem] using h
  simp only [iff_rem, pos, div_add_self_right]
  rw [mod_add] <;> simp [this]

lemma LenBit.add_self_of_lenbit {a i : V} (pos : 0 < i) (h : LenBit i a) : ¬LenBit i (a + i) := by
  have : a / i % 2 = 1 := by simpa [LenBit.iff_rem] using h
  simp only [iff_rem, pos, div_add_self_right, mod_two_not_one_iff]
  rw [mod_add] <;> simp [this, one_add_one_eq_two]

lemma LenBit.sub_self_of_lenbit {a i : V} (pos : 0 < i) (h : LenBit i a) : ¬LenBit i (a - i) := by
  intro h'
  have : ¬LenBit i a := by simpa [sub_add_self_of_le h.le] using LenBit.add_self_of_lenbit pos h'
  contradiction

end LenBit

end IOpen

section ISigma0

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

namespace Pow2

lemma mul {a b : V} (ha : Pow2 a) (hb : Pow2 b) : Pow2 (a * b) := by
  wlog hab : a ≤ b
  · simpa [mul_comm] using this hb ha (LT.lt.le (by simpa using hab))
  suffices ∀ b : V, ∀ a ≤ b, Pow2 a → Pow2 b → Pow2 (a * b) by
    exact this b a hab ha hb
  intro b
  induction b using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind IH a b IH =>
    intro a hab ha hb
    have : a = 1 ∨ 1 < a ∧ ∃ a', a = 2 * a' ∧ Pow2 a' := Pow2.elim'.mp ha
    rcases this with (rfl | ⟨lta, a, rfl, ha⟩)
    · simpa using hb
    · have : b = 1 ∨ 1 < b ∧ ∃ b', b = 2 * b' ∧ Pow2 b' := Pow2.elim'.mp hb
      rcases this with (rfl | ⟨ltb, b, rfl, hb⟩)
      · simpa using ha
      · have ltb : b < 2 * b := lt_two_mul_self (pos_iff_ne_zero.mpr <| by rintro rfl; simp at ltb)
        have hab : a ≤ b := le_of_mul_le_mul_left hab (by simp)
        have : Pow2 (a * b) := IH b ltb a hab (by assumption) (by assumption)
        suffices Pow2 (4 * a * b) by
          have : (2 * a) * (2 * b) = 4 * a * b := by
            simp [mul_assoc, mul_left_comm a 2 b, ←two_mul_two_eq_four]
          simpa [this]
        simpa [mul_assoc, pow2_mul_four] using this

@[simp] lemma mul_iff {a b : V} : Pow2 (a * b) ↔ Pow2 a ∧ Pow2 b :=
  ⟨fun h ↦ ⟨h.of_dvd (by simp), h.of_dvd (by simp)⟩, by rintro ⟨ha, hb⟩; exact ha.mul hb⟩

@[simp] lemma sq_iff {a : V} : Pow2 (a^2) ↔ Pow2 a := by
  simp [_root_.sq]

lemma sq {a : V} : Pow2 a → Pow2 (a^2) := by
  simp [_root_.sq]

lemma dvd_of_le {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a ≤ b → a ∣ b := by
  suffices  ∀ b : V, ∀ a ≤ b, Pow2 a → Pow2 b → a ∣ b by
    intro hab; exact this b a hab ha hb
  intro b; induction b using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind b IH =>
    intro a hab ha hb
    have : b = 1 ∨ 1 < b ∧ ∃ b', b = 2 * b' ∧ Pow2 b' := Pow2.elim'.mp hb
    rcases this with (rfl | ⟨ltb, b, rfl, hb⟩)
    · rcases le_one_iff_eq_zero_or_one.mp hab with (rfl | rfl) <;> simp
      · simp at ha
    · have : a = 1 ∨ 1 < a ∧ ∃ a', a = 2 * a' ∧ Pow2 a' := Pow2.elim'.mp ha
      rcases this with (rfl | ⟨lta, a, rfl, ha⟩)
      · simp
      · have ltb : b < 2 * b := lt_two_mul_self (pos_iff_ne_zero.mpr <| by rintro rfl; simp at ltb)
        have hab : a ≤ b := le_of_mul_le_mul_left hab (by simp)
        exact mul_dvd_mul_left 2 <| IH b ltb a hab (by assumption) (by assumption)

lemma le_iff_dvd {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a ≤ b ↔ a ∣ b :=
  ⟨Pow2.dvd_of_le ha hb, le_of_dvd hb.pos⟩

lemma two_le {a : V} (pa : Pow2 a) (ne1 : a ≠ 1) : 2 ≤ a :=
  le_of_dvd pa.pos (pa.two_dvd' ne1)

lemma le_iff_lt_two {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a ≤ b ↔ a < 2 * b := by
  constructor
  · intro h; exact lt_of_le_of_lt h (lt_two_mul_self hb.pos)
  · intro h
    by_cases ea : a = 1
    · rcases ea with rfl
      simpa [←pos_iff_one_le] using hb.pos
    · suffices a ∣ b from le_of_dvd hb.pos this
      have : a / 2 ∣ b := by
        have : 2 * (a / 2) ∣ 2 * b := by
          simpa [ha.two_mul_div_two ea] using dvd_of_le ha (by simpa using hb) (LT.lt.le h)
        exact (mul_dvd_mul_iff_left (by simp)).mp this
      rcases this with ⟨b', rfl⟩
      have hb' : Pow2 b' := (show Pow2 (a / 2) ∧ Pow2 b' by simpa using hb).2
      have : 2 ∣ b' := hb'.two_dvd' (by rintro rfl; simp [ha.two_mul_div_two ea] at h)
      rcases this with ⟨b'', rfl⟩
      simp [←mul_assoc, ha.div_two_mul_two ea]

lemma lt_iff_two_mul_le {a b : V} (ha : Pow2 a) (hb : Pow2 b) : a < b ↔ 2 * a ≤ b := by
  by_cases eb : b = 1
  · simp [eb, ←lt_two_iff_le_one]
  · rw [←hb.two_mul_div_two eb]; simp [le_iff_lt_two ha (hb.div_two eb)]

lemma sq_or_dsq {a : V} (pa : Pow2 a) : ∃ b, a = b^2 ∨ a = 2 * b^2 := by
  suffices ∃ b ≤ a, a = b^2 ∨ a = 2 * b^2 by
    rcases this with ⟨b, _, h⟩
    exact ⟨b, h⟩
  induction a using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind a IH =>
    rcases Pow2.elim'.mp pa with (rfl | ⟨ha, a, rfl, pa'⟩)
    · exact ⟨1, by simp⟩
    · have : 0 < a := by simpa [←pos_iff_one_le] using one_lt_iff_two_le.mp ha
      rcases IH a (lt_mul_of_one_lt_left this one_lt_two) pa' with ⟨b, _, (rfl | rfl)⟩
      · exact ⟨b, le_trans (by simp) le_two_mul_left, by right; rfl⟩
      · exact ⟨2 * b, by simpa using le_trans (by simp) le_two_mul_left,
        by left; simp [_root_.sq, mul_assoc, mul_left_comm]⟩

lemma sqrt {a : V} (h : Pow2 a) (hsq : (√a) ^ 2 = a) : Pow2 (√a) := by
  rw [←hsq] at h; simpa using h

@[simp] lemma not_three : ¬Pow2 (3 : V) := by
  intro h
  have : (2 : V) ∣ 3 := h.two_dvd (by simp [←two_add_one_eq_three])
  simp [←two_add_one_eq_three, ←mod_eq_zero_iff_dvd] at this

lemma four_le {i : V} (hi : Pow2 i) (lt : 2 < i) : 4 ≤ i := by
  by_contra A
  have : i ≤ 3 := by simpa [←three_add_one_eq_four, ←le_iff_lt_succ] using A
  rcases le_three_iff_eq_zero_or_one_or_two_or_three.mp this with (rfl | rfl | rfl | rfl) <;>
    simp at lt hi

lemma mul_add_lt_of_mul_lt_of_pos {a b p q : V} (hp : Pow2 p) (hq : Pow2 q)
    (h : a * p < q) (hb : b < p) (hbq : b < q) : a * p + b < q := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp [hbq]
  have : p ∣ q :=
    dvd_of_le hp hq (le_of_lt <| lt_of_le_of_lt (le_mul_of_pos_left pos) h)
  rcases this with ⟨q, rfl⟩
  have : a < q := lt_of_mul_lt_mul_right (a := p) (by simpa [mul_comm] using h)
  calc
    a * p + b < (a + 1) * p := by simp [add_mul, hb]
    _         ≤ p * q       := by
      simpa [mul_comm p q] using mul_le_mul_right (lt_iff_succ_le.mp this)

end Pow2

lemma LenBit.mod_pow2 {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : i < j) :
    LenBit i (a % j) ↔ LenBit i a :=
  LenBit.mod (by rw [←Pow2.le_iff_dvd] <;> simp [pi, pj, ←Pow2.lt_iff_two_mul_le, h])

lemma LenBit.add_pow2 {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : i < j) :
    LenBit i (a + j) ↔ LenBit i a :=
  LenBit.add (by rw [←Pow2.le_iff_dvd] <;> simp [pi, pj, ←Pow2.lt_iff_two_mul_le, h])

lemma LenBit.add_pow2_iff_of_lt {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : a < j) :
    LenBit i (a + j) ↔ i = j ∨ LenBit i a := by
  rcases show i < j ∨ i = j ∨ i > j from lt_trichotomy i j with (hij | rfl | hij)
  · simp [LenBit.add_pow2 pi pj hij, hij.ne]
  · simp [LenBit.add_self h]
  · have : a + j < i := calc
      a + j < 2 * j  := by simp [two_mul, h]
      _     ≤ i      := (pj.lt_iff_two_mul_le pi).mp hij
    simp [not_lenbit_of_lt this, not_lenbit_of_lt (show a < i from lt_trans h hij), hij.ne.symm]

lemma lenbit_iff_add_mul {i a : V} (hi : Pow2 i) :
    LenBit i a ↔ ∃ k, ∃ r < i, a = k * (2 * i) + i + r := by
  constructor
  · intro h
    have : 2 * ((a / i) / 2) + 1 = a / i := by
      simpa [LenBit.iff_rem.mp h] using div_add_mod (a / i) 2
    have : a = ((a / i) / 2) * (2 * i) + i + (a % i) := calc
      a = i * (a / i) + (a % i)                  := Eq.symm <| div_add_mod a i
      _ = i * (2 * ((a / i) / 2) + 1) + (a % i) := by simp [this]
      _ = ((a / i) / 2) * (2 * i) + i + (a % i) := by
        simp [mul_add, ←mul_assoc, mul_comm i 2, mul_comm (2 * i)]
    exact ⟨(a / i) / 2, a % i, by simp [hi.pos], this⟩
  · rintro ⟨k, r, h, rfl⟩
    simp [LenBit.iff_rem, ←mul_assoc, add_assoc, div_mul_add_self, hi.pos, h]

lemma not_lenbit_iff_add_mul {i a : V} (hi : Pow2 i) :
    ¬LenBit i a ↔ ∃ k, ∃ r < i, a = k * (2 * i) + r := by
  constructor
  · intro h
    have : 2 * ((a / i) / 2) = a / i := by
      simpa [not_lenbit_iff_rem.mp h] using div_add_mod (a / i) 2
    have : a = ((a / i) / 2) * (2 * i) + (a % i) := calc
      a = i * (a / i) + (a % i)              := Eq.symm <| div_add_mod a i
      _ = i * (2 * ((a / i) / 2)) + (a % i) := by simp [this]
      _ = ((a / i) / 2) * (2 * i) + (a % i) := by simp [←mul_assoc, mul_comm i 2, mul_comm (2 * i)]
    exact ⟨(a / i) / 2, a % i, by simp [hi.pos], this⟩
  · rintro ⟨k, r, h, rfl⟩
    simp [not_lenbit_iff_rem, ←mul_assoc, div_mul_add_self, hi.pos, h]

lemma lenbit_mul_add {i j a r : V} (pi : Pow2 i) (pj : Pow2 j) (hr : r < j) :
    LenBit (i * j) (a * j + r) ↔ LenBit i a := by
  by_cases h : LenBit i a
  · suffices LenBit (i * j) (a * j + r) by simpa [h]
    rcases (lenbit_iff_add_mul pi).mp h with ⟨a, b, hb, rfl⟩
    have : b * j + r < i * j :=
      pj.mul_add_lt_of_mul_lt_of_pos
        (by simp [pi, pj]) ((mul_lt_mul_iff_left₀ pj.pos).mpr hb)
        hr (lt_of_lt_of_le hr <| le_mul_of_pos_left <| pi.pos)
    exact
      (lenbit_iff_add_mul (by simp [pi, pj])).mpr
        ⟨a, b * j + r, this, by simp [add_mul, add_assoc, mul_assoc]⟩
  · suffices ¬LenBit (i * j) (a * j + r) by simpa [h]
    rcases (not_lenbit_iff_add_mul pi).mp h with ⟨a, b, hb, rfl⟩
    have : b * j + r < i * j :=
      pj.mul_add_lt_of_mul_lt_of_pos
        (by simp [pi, pj]) ((mul_lt_mul_iff_left₀ pj.pos).mpr hb)
        hr (lt_of_lt_of_le hr <| le_mul_of_pos_left <| pi.pos)
    exact
      (not_lenbit_iff_add_mul (by simp [pi, pj])).mpr
        ⟨a, b * j + r, this, by simp [add_mul, add_assoc, mul_assoc]⟩

lemma lenbit_add_pow2_iff_of_not_lenbit {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : ¬LenBit j a) :
    LenBit i (a + j) ↔ i = j ∨ LenBit i a := by
  rcases show i < j ∨ i = j ∨ i > j from lt_trichotomy i j with (hij | rfl | hij)
  · simp [LenBit.add_pow2 pi pj hij, hij.ne]
  · simp [LenBit.add_self_of_not_lenbit pi.pos, h]
  · suffices LenBit i (a + j) ↔ LenBit i a by simpa [ne_of_gt hij]
    have : 2 * j ∣ i := Pow2.dvd_of_le (by simp [pj]) pi <| (pj.lt_iff_two_mul_le pi).mp hij
    rcases this with ⟨i, rfl⟩
    rcases (not_lenbit_iff_add_mul pj).mp h with ⟨a, r, hr, rfl⟩
    have pi' : Pow2 i := And.right (by simpa using pi)
    have pj' : Pow2 j := And.left (by simpa using pi)
    calc
      LenBit (2 * j * i) (a * (2 * j) + r + j) ↔ LenBit (i * (2 * j)) (a * (2 * j) + (r + j)) := by
        simp [mul_comm (2 * j), add_assoc]
      _                                        ↔ LenBit i a                                   :=
        lenbit_mul_add pi' (by simpa using pj') (by simp [two_mul, hr])
      _                                        ↔ LenBit (i * (2 * j)) (a * (2 * j) + r)       :=
        Iff.symm <| lenbit_mul_add pi' (by simpa using pj') (lt_of_lt_of_le hr <| by simp)
      _                                        ↔ LenBit (2 * j * i) (a * (2 * j) + r)         := by
        simp [mul_comm]

lemma lenbit_sub_pow2_iff_of_lenbit {a i j : V} (pi : Pow2 i) (pj : Pow2 j) (h : LenBit j a) :
    LenBit i (a - j) ↔ i ≠ j ∧ LenBit i a := by
  generalize ha' : a - j = a'
  have h' : ¬LenBit j a' := by simpa [←ha'] using LenBit.sub_self_of_lenbit pj.pos h
  have : a = a' + j := by simp [←ha', sub_add_self_of_le h.le]
  rcases this with rfl
  have e : LenBit i (a' + j) ↔ i = j ∨ LenBit i a' := lenbit_add_pow2_iff_of_not_lenbit pi pj h'
  suffices LenBit i a' → ¬i = j by simpa [e, and_or_left]
  rintro _ rfl; contradiction

end ISigma0

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential.PPow2 (from Vendor/Foundation/FirstOrder/Arithmetic/Exponential/PPow2.lean) -/


section
/-!
# On $\mathrm{PPow2}(x)$

$\mathrm{PPow2}(n)$ is a property that holds iff $n = 2^{2^i}$ for some $i$.
-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def SPPow2 (m : V) : Prop :=
  ¬LenBit 1 m ∧ LenBit 2 m ∧ ∀ i ≤ m, Pow2 i → 2 < i → (LenBit i m ↔ (√i) ^ 2 = i ∧ LenBit (√i) m)

def _root_.FFL.FirstOrder.Arithmetic.sppow2Def : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (lenbitDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.bvar 0) :> (![]))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lenbitDef ⇜ ((Semiterm.numeral 2) :> ((Semiterm.bvar 0) :> (![])))) (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (pow2Def ⇜ ((Semiterm.bvar 0) :> (![]))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) ((lenbitDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) 🡘 (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sqrtDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.bvar 0), (Semiterm.bvar 0)]), (Semiterm.bvar 1)]) (lenbitDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))))))))

instance sppow2_defined : 𝚺ᴬ₀-Predicate[V] SPPow2 via sppow2Def := .mk fun v ↦ by
  simp [SPPow2, sppow2Def, sq]

def PPow2 (i : V) : Prop := Pow2 i ∧ ∃ m < 2 * i, SPPow2 m ∧ LenBit i m

def _root_.FFL.FirstOrder.Arithmetic.ppow2Def : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (pow2Def ⇜ ((Semiterm.bvar 0) :> (![]))) (Semiformula.bexsLT (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (sppow2Def ⇜ ((Semiterm.bvar 0) :> (![]))) (lenbitDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))

instance ppow2_defined : 𝚺ᴬ₀-Predicate (PPow2 : V → Prop) via ppow2Def := .mk fun v ↦ by
  simp [PPow2, ppow2Def]

instance ppow2_definable : 𝚺ᴬ₀-Predicate (PPow2 : V → Prop) := ppow2_defined.to_definable

namespace SPPow2

variable {m : V}

lemma not_lenbit_one (hm : SPPow2 m) : ¬LenBit 1 m := hm.1

lemma lenbit_two (hm : SPPow2 m) : LenBit 2 m := hm.2.1

lemma lenbit_iff (hm : SPPow2 m) {i : V} (hi : i ≤ m) (pi : Pow2 i) (lt2 : 2 < i) :
    LenBit i m ↔ (√i)^2 = i ∧ LenBit (√i) m := hm.2.2 i hi pi lt2

lemma one_lt (hm : SPPow2 m) {i : V} (hi : LenBit i m) : 1 < i := by
  by_contra A
  rcases (le_one_iff_eq_zero_or_one.mp (show i ≤ 1 from by simpa using A)) with (rfl | rfl)
  · simp at hi
  · exact hm.1 hi

lemma two_lt (hm : SPPow2 m) {i : V} (hi : LenBit i m) (ne2 : i ≠ 2) : 2 < i :=
  lt_of_le_of_ne (one_lt_iff_two_le.mp <| hm.one_lt hi) (Ne.symm ne2)

lemma sqrt (hm : SPPow2 m) {i : V} (hi : LenBit i m) (pi : Pow2 i) (ne2 : i ≠ 2) :
    LenBit (√i) m := ((hm.lenbit_iff hi.le pi (hm.two_lt hi ne2)).mp hi).2

lemma sq_sqrt_eq (hm : SPPow2 m) {i : V} (hi : LenBit i m) (pi : Pow2 i) (ne2 : i ≠ 2) :
    (√i)^2 = i := ((hm.lenbit_iff hi.le pi (hm.two_lt hi ne2)).mp hi).1

lemma of_sqrt (hm : SPPow2 m) {i : V} (pi : Pow2 i) (him : i ≤ m) (hsqi : (√i) ^ 2 = i)
    (hi : LenBit (√i) m) : LenBit i m := by
  by_cases ne1 : i = 1
  · rcases ne1; simpa using hi
  · have ne2 : i ≠ 2 := by
      rintro rfl; simp [sqrt_two] at hsqi
    have : 2 < i := lt_of_le_of_ne
      (one_lt_iff_two_le.mp <| lt_of_le_of_ne (pos_iff_one_le.mp pi.pos) <| Ne.symm ne1)
      (Ne.symm ne2)
    exact (hm.lenbit_iff him pi this).mpr ⟨hsqi, hi⟩

@[simp] lemma two : SPPow2 (2 : V) :=
  ⟨by simp [LenBit.one], by simp, by
    intro i hi pi
    rcases le_two_iff_eq_zero_or_one_or_two.mp hi with (rfl | rfl | rfl) <;> simp⟩

@[simp] lemma not_zero : ¬SPPow2 (0 : V) := by
  rintro ⟨_, h, _⟩; simp at h

@[simp] lemma not_one : ¬SPPow2 (1 : V) := by
  rintro ⟨_, h, _⟩; simp [LenBit.iff_rem] at h

lemma sq_le_of_lt (hm : SPPow2 m) {i j : V} (pi : Pow2 i) (pj : Pow2 j) (hi : LenBit i m)
    (hj : LenBit j m) : i < j → i^2 ≤ j := by
  intro hij
  suffices ∀ i < j, Pow2 i → Pow2 j → LenBit i m → LenBit j m → i^2 ≤ j from this i hij pi pj hi hj
  clear i pi hi hij pj hj
  induction j using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind j IH =>
    intro i hij pi pj  hi hj
    by_cases jne2 : j = 2
    · rcases jne2 with rfl
      have : 2 ≤ i := one_lt_iff_two_le.mp (hm.one_lt hi)
      exact False.elim ((not_lt.mpr this) hij)
    · by_cases ine2 : i = 2
      · rcases ine2 with rfl
        simpa [sq, two_mul_two_eq_four] using pj.four_le hij
      · have : √i < √j := by
          by_contra A
          have : j ≤ i := by
            simpa [hm.sq_sqrt_eq hi pi ine2, hm.sq_sqrt_eq hj pj jne2] using
              sq_le_sq.mpr (show √j ≤ √i from by simpa using A)
          exact False.elim ((not_lt.mpr this) (by simpa using hij))
        have : i ≤ √j := by
          simpa [hm.sq_sqrt_eq hi pi ine2] using
            IH (√j) (sqrt_lt_self_of_one_lt (hm.one_lt hj)) (√i) this
              (pi.sqrt (hm.sq_sqrt_eq hi pi ine2)) (pj.sqrt (hm.sq_sqrt_eq hj pj jne2))
              (hm.sqrt hi pi ine2) (hm.sqrt hj pj jne2)
        simpa [hm.sq_sqrt_eq hj pj jne2] using sq_le_sq.mpr this

lemma last_uniq (hm : SPPow2 m) {i j : V} (pi : Pow2 i) (pj : Pow2 j) (hi : LenBit i m)
    (hj : LenBit j m) (hsqi : m < i ^ 2) (hsqj : m < j ^ 2) : i = j := by
  by_contra ne
  wlog hij : i < j
  · exact this hm pj pi hj hi hsqj hsqi (Ne.symm ne)
      (lt_of_le_of_ne (by simpa using hij) (Ne.symm ne))
  have : i^2 ≤ m := le_trans (hm.sq_le_of_lt pi pj hi hj hij) hj.le
  have ltsqi : 2 < i^2 :=
    lt_of_le_of_ne (one_lt_iff_two_le.mp <| by simpa using hm.one_lt hi) (by simp)
  have : LenBit (i^2) m ↔ LenBit i m := by simpa using hm.lenbit_iff this pi.sq ltsqi
  have : LenBit (i^2) m := this.mpr hi
  have : ¬m < i^2 := by simpa using this.le
  contradiction

end SPPow2

namespace PPow2

lemma pow2 {i : V} (h : PPow2 i) : Pow2 i := h.1

lemma pos {i : V} (ppi : PPow2 i) : 0 < i := ppi.pow2.pos

lemma one_lt {i : V} (ppi : PPow2 i) : 1 < i := by
  rcases ppi with ⟨_, m, _, sppm, lb⟩; exact sppm.one_lt lb

lemma sq_sqrt_eq {i : V} (ppi : PPow2 i) (ne2 : i ≠ 2) : (√i) ^ 2 = i := by
  rcases ppi with ⟨pi, m, _, sppm, lb⟩
  exact ((sppm.lenbit_iff lb.le pi
    (lt_of_le_of_ne (one_lt_iff_two_le.mp <| sppm.one_lt lb) (Ne.symm ne2))).mp lb).1

lemma sqrt {i : V} (ppi : PPow2 i) (ne2 : i ≠ 2) : PPow2 (√i) := by
  rcases ppi with ⟨pi, m, _, sppm, him⟩
  have : LenBit i m ↔ (√i) ^ 2 = i ∧ LenBit (√i) m :=
    sppm.lenbit_iff him.le pi
      (lt_of_le_of_ne (one_lt_iff_two_le.mp <| sppm.one_lt him) (Ne.symm ne2))
  rcases this.mp him with ⟨e, H⟩
  have psqi : Pow2 (√i) := Pow2.sq_iff.mp (by simp [e, pi])
  have one_lt_sqi : 1 < √i := one_lt_sq_iff.mp (by simpa [e] using sppm.one_lt him)
  have : SPPow2 (m % (2 * √i)) :=
    ⟨ by simpa [LenBit.mod] using sppm.not_lenbit_one,
      (LenBit.mod_pow2 (by simp) (by simp [psqi]) (by simp [one_lt_sqi])).mpr sppm.lenbit_two,
      by
        intro j hj pj lt2
        have hjsi : j < 2 * √i := lt_of_le_of_lt hj <| mod_lt _ <| by simp [psqi.pos]
        have hjm : LenBit j m ↔ (√j) ^ 2 = j ∧ LenBit (√j) m :=
          sppm.lenbit_iff (le_trans hj (by simp)) pj lt2
        have : LenBit j (m % (2 * √i)) ↔ LenBit j m :=
          LenBit.mod_pow2 pj (by simp [psqi]) (by simp [hjsi])
        calc
          LenBit j (m % (2 * √i)) ↔ LenBit j m :=
            LenBit.mod_pow2 pj (by simp [psqi]) (by simp [hjsi])
          _ ↔ (√j) ^ 2 = j ∧ LenBit (√j) m := sppm.lenbit_iff (le_trans hj (by simp)) pj lt2
          _ ↔ (√j) ^ 2 = j ∧ LenBit (√j) (m % (2 * √i)) :=
            and_congr_right <| fun hsqj ↦ Iff.symm <| LenBit.mod_pow2 (pj.sqrt hsqj)
              (by simp [psqi]) (lt_of_le_of_lt (by simp) hjsi) ⟩
  exact ⟨psqi, m % (2 * √i), mod_lt _ (by simp [psqi.pos]), this, by simp [H]⟩

lemma exists_spp {i : V} (h : PPow2 i) : ∃ m < 2 * i, SPPow2 m ∧ LenBit i m := h.2

protected lemma sq {i : V} (ppi : PPow2 i) : PPow2 (i^2) := by
  rcases ppi.exists_spp with ⟨m, hm, sppm, hi⟩
  have sppm' : SPPow2 (m + i^2) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [LenBit.add_pow2] <;> simp [ppi.pow2, sppm.not_lenbit_one, sppm.one_lt hi]
    · have : i ≠ 1 := by rintro rfl; exact sppm.not_lenbit_one hi
      have : 2 < i^2 := lt_of_le_of_ne (ppi.pow2.sq.two_le <| by simp [this]) (by simp)
      rw [LenBit.add_pow2] <;> simp [ppi.pow2, sppm.lenbit_two, this]
    · intro j hj pj lt2
      have hsqi : i < i^2 := lt_square_of_lt ppi.one_lt
      have hmi : m < i^2 :=
        lt_of_lt_of_le hm <| two_mul_le_sq <| one_lt_iff_two_le.mp <| sppm.one_lt hi
      calc
        LenBit j (m + i^2) ↔ j = i^2 ∨ LenBit j m :=
          LenBit.add_pow2_iff_of_lt pj (by simpa using ppi.pow2) hmi
        _ ↔ (√j) ^ 2 = j ∧ LenBit (√j) (m + i ^ 2) := ⟨?_, ?_⟩
      · rintro (rfl | hj)
        · simp only [sqrt_sq, true_and]; rw [LenBit.add_pow2] <;> simp [hi, ppi.pow2, hsqi]
        · have : (√j)^2 = j := sppm.sq_sqrt_eq hj pj (ne_of_gt lt2)
          rw [LenBit.add_pow2_iff_of_lt] <;> try simp [ppi.pow2, pj.sqrt this, hmi]
          simp [sppm.sqrt hj pj (ne_of_gt lt2), this]
      · rintro ⟨ej, lb⟩
        have hsqj : √j < i^2 := lt_of_mul_lt_mul_left (a := 2) (by calc
          2 * √j ≤ (√j)^2  := two_mul_le_sq
                                  (one_lt_iff_two_le.mp <| one_lt_sq_iff.mp <| by
                                    rw [ej]; exact lt_trans one_lt_two lt2)
          _      ≤ j       := by simp
          _      ≤ m + i^2 := hj
          _      < 2 * i^2 := by simp [two_mul, hmi])
        have hsqj : LenBit (√j) m := (LenBit.add_pow2 (pj.sqrt ej) ppi.pow2.sq hsqj).mp lb
        by_cases hjm : j ≤ m
        · exact Or.inr <| sppm.of_sqrt pj hjm ej hsqj
        · have : i = √j :=
            sppm.last_uniq ppi.pow2 (pj.sqrt ej) hi hsqj hmi (by simpa [ej] using hjm)
          left; simp [this, ej]
  by_cases ne1 : i = 1
  · rcases ne1; simpa using ppi
  have : m < i^2 :=
    lt_of_lt_of_le hm
      (two_mul_le_sq <| one_lt_iff_two_le.mp <|
        lt_of_le_of_ne (pos_iff_one_le.mp <| ppi.pos) (Ne.symm ne1))
  exact ⟨ppi.pow2.sq, m + i^2,
    by simp [two_mul, this],
    sppm', LenBit.add_self this⟩

@[simp] lemma two : PPow2 (2 : V) := ⟨by simp, 2, by simp⟩

@[simp] lemma not_zero : ¬PPow2 (0 : V) := by intro h; simpa using h.pow2

@[simp] lemma not_one : ¬PPow2 (1 : V) := by
  rintro ⟨_, m, hm, H, _⟩
  have : m ≤ 1 := lt_two_iff_le_one.mp (by simpa using hm)
  rcases le_one_iff_eq_zero_or_one.mp this with (rfl | rfl) <;> simp at H

lemma elim {i : V} : PPow2 i ↔ i = 2 ∨ ∃ b, i = b^2 ∧ PPow2 b := by
  by_cases ei : i = 2
  · rcases ei with rfl; simp
  · simp only [ei, false_or]
    constructor
    · rintro ppi
      exact ⟨√i, Eq.symm <| ppi.sq_sqrt_eq ei, ppi.sqrt ei⟩
    · rintro ⟨j, rfl, ppj⟩
      exact ppj.sq

lemma elim' {i : V} : PPow2 i ↔ i = 2 ∨ 2 < i ∧ ∃ j, i = j^2 ∧ PPow2 j := by
  by_cases ha : 2 < i
  · simp [ha, ←elim]
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by simpa [le_two_iff_eq_zero_or_one_or_two] using ha
    rcases this with (rfl | rfl | rfl) <;> simp

@[simp] lemma four : PPow2 (4 : V) := elim.mpr (Or.inr <| ⟨2, by simp [two_pow_two_eq_four]⟩)

lemma two_le {i : V} (hi : PPow2 i) : 2 ≤ i := by
  simp [←one_add_one_eq_two, ←lt_iff_succ_le, hi.one_lt]

lemma not_three : ¬PPow2 (3 : V) := by
  intro h; simpa [sqrt_three] using h.sqrt (by simp)

lemma two_lt {i : V} (hi : PPow2 i) (ne : i ≠ 2) : 2 < i := by
  by_contra A
  rcases show i = 0 ∨ i = 1 by
    simpa [ne, le_iff_lt_or_eq, lt_two_iff_le_one] using A with (rfl | rfl) <;> simp at hi

lemma four_le {i : V} (hi : PPow2 i) (ne : i ≠ 2) : 4 ≤ i := by
  by_contra A
  have : i ≤ 3 := by simpa [←three_add_one_eq_four, ←le_iff_lt_succ] using A
  rcases le_three_iff_eq_zero_or_one_or_two_or_three.mp this with (rfl | rfl | rfl | rfl) <;>
    simp at ne hi
  · have : PPow2 (1 : V) := by simpa [sqrt_three] using hi.sqrt (by simp)
    simp at this

lemma four_lt {i : V} (hi : PPow2 i) (ne2 : i ≠ 2) (ne4 : i ≠ 4) : 4 < i :=
  Ne.lt_of_le (Ne.symm ne4) (hi.four_le ne2)

lemma sq_ne_two {i : V} (hi : PPow2 i) : i^2 ≠ 2 := by
  intro e; have : i < 2 := by simpa [←e] using lt_square_of_lt hi.one_lt
  exact not_le.mpr this hi.two_le

lemma sqrt_ne_two {i : V} (hi : PPow2 i) (ne2 : i ≠ 2) (ne4 : i ≠ 4) : √i ≠ 2 := by
  intro e
  have : i = 4 := by simpa [e, two_pow_two_eq_four] using Eq.symm <| hi.sq_sqrt_eq ne2
  contradiction

lemma sq_ne_four {i : V} (hi : PPow2 i) (ne2 : i ≠ 2) : i^2 ≠ 4 := by
  simpa [two_pow_two_eq_four] using ne_of_gt (sq_lt_sq.mpr (hi.two_lt ne2))

lemma sq_le_of_lt {i j : V} (hi : PPow2 i) (hj : PPow2 j) : i < j → i^2 ≤ j := by
  intro hij
  suffices ∀ i < j, PPow2 i → PPow2 j → i^2 ≤ j from this i hij hi hj
  clear hi hij hj
  induction j using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind j IH =>
    intro i hij hi hj
    by_cases ej : j = 2
    · have : 2 ≤ i := by simpa [one_add_one_eq_two] using lt_iff_succ_le.mp hi.one_lt
      exact False.elim ((not_lt.mpr this) (by simpa [ej] using hij))
    · by_cases ei : i = 2
      · rcases ei with rfl
        simpa [sq, two_mul_two_eq_four] using hj.four_le ej
      · have : √i < √j := by
          by_contra A
          have : j ≤ i := by
            simpa [hi.sq_sqrt_eq ei, hj.sq_sqrt_eq ej] using
              sq_le_sq.mpr (show √j ≤ √i from by simpa using A)
          exact False.elim ((not_lt.mpr this) (by simpa using hij))
        have : i ≤ √j := by
          simpa [hi.sq_sqrt_eq ei] using
            IH (√j) (sqrt_lt_self_of_one_lt hj.one_lt) (√i) this (hi.sqrt ei) (hj.sqrt ej)
        simpa [hj.sq_sqrt_eq ej] using sq_le_sq.mpr this

lemma sq_uniq {y i j : V} (py : Pow2 y) (ppi : PPow2 i) (ppj : PPow2 j)
    (hi : y < i ∧ i ≤ y ^ 2) (hj : y < j ∧ j ≤ y ^ 2) : i = j := by
  by_contra ne
  wlog hij : i < j
  · exact this py ppj ppi hj hi (Ne.symm ne) (Ne.lt_of_le' ne (by simpa using hij))
  have : y^2 < y^2 := calc
    y^2 < i^2 := sq_lt_sq.mpr hi.1
    _   ≤ j   := sq_le_of_lt ppi ppj hij
    _   ≤ y^2 := hj.2
  simp_all

lemma two_mul_sq_uniq {y i j : V} (py : Pow2 y) (ppi : PPow2 i) (ppj : PPow2 j)
    (hi : y < i ∧ i ≤ 2 * y ^ 2) (hj : y < j ∧ j ≤ 2 * y ^ 2) : i = j := by
  by_contra ne
  wlog hij : i < j
  · exact this py ppj ppi hj hi (Ne.symm ne) (Ne.lt_of_le' ne (by simpa using hij))
  have : i^2 < (2 * y)^2 := calc
    i^2 ≤ j                 := sq_le_of_lt ppi ppj hij
    _   ≤ 2 * y^2           := hj.2
    _   = 2 * (y * y)       := by simp [sq]
    _   < 2 * (2 * (y * y)) :=
      lt_mul_of_pos_of_one_lt_left (by simpa using pos_iff_ne_zero.mp py.pos) (by simp)
    _   = (2 * y)^2         := by simp [sq, mul_assoc, mul_left_comm]
  have : i < 2 * y := sq_lt_sq.mp this
  have : y < y := lt_of_lt_of_le hi.1 ((ppi.pow2.le_iff_lt_two py).mpr this)
  simp_all

end PPow2

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential.Exp (from Vendor/Foundation/FirstOrder/Arithmetic/Exponential/Exp.lean) -/


section
set_option autoImplicit true
/-!
# Exponential function

This file provides a proof of the theorem states that
the graph of exponential function is definable by $\Sigma_0$-formula and
it's inductive property is provable in $\mathsf{I}\Sigma_0$.

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

section ISigma0

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

noncomputable def ext (u z : V) : V := z / u % u

lemma ext_graph (a b c : V) : a = ext b c ↔ ∃ x ≤ c, x = c / b ∧ a = x % b := by
  simp [ext]

def _root_.FFL.FirstOrder.Arithmetic.extDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (divDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 2) :> (![]))))) (remDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))))))

instance ext_defined : 𝚺ᴬ₀-Function₂[V] ext via extDef := .mk fun v ↦ by
  simp [extDef, ext_graph, Semiformula.eval_substs, le_iff_lt_succ]

instance ext_definable : 𝚺ᴬ₀-Function₂[V] ext := ext_defined.to_definable

@[simp] lemma ext_le_add (u z : V) : ext u z ≤ z :=
  le_trans (mod_le (z / u) u) (by simp)

instance : Bounded₂ (ext : V → V → V) := ⟨#1, by intro v; simp⟩

@[simp] lemma ext_lt {u} (z : V) (pos : 0 < u) : ext u z < u := by simp [ext, pos]

lemma ext_add_of_dvd_sq_right {u z₁ z₂ : V} (pos : 0 < u) (h : u ^ 2 ∣ z₂) :
    ext u (z₁ + z₂) = ext u z₁ := by
  have : ∃ z', z₂ = z' * u * u := by
    rcases h with ⟨u', rfl⟩; exact ⟨u', by simp [mul_comm _ u', mul_assoc]; simp [sq]⟩
  rcases this with ⟨z₂, rfl⟩
  simp [ext, div_add_mul_self, pos]

lemma ext_add_of_dvd_sq_left {u z₁ z₂ : V} (pos : 0 < u) (h : u ^ 2 ∣ z₁) :
    ext u (z₁ + z₂) = ext u z₂ := by
  rw [add_comm]; exact ext_add_of_dvd_sq_right pos h

lemma ext_rem {i j z : V} (ppi : PPow2 i) (ppj : PPow2 j) (hij : i < j) :
    ext i (z % j) = ext i z := by
  have := div_add_mod z j
  have : i ^ 2 ∣ j := ppi.pow2.sq.dvd_of_le ppj.pow2 (PPow2.sq_le_of_lt ppi ppj hij)
  calc
    ext i (z % j) = ext i (j * (z / j) + (z % j)) := by
      symm; exact ext_add_of_dvd_sq_left ppi.pos (Dvd.dvd.mul_right this (z / j))
    _               = ext i z                          := by simp [div_add_mod]

def Exponential.Seq₀ (X Y : V) : Prop := ext 4 X = 1 ∧ ext 4 Y = 2

def Exponential.Seqₛ.Even (X Y u : V) : Prop :=
  ext (u ^ 2) X = 2 * ext u X ∧ ext (u ^ 2) Y = (ext u Y) ^ 2

def Exponential.Seqₛ.Odd (X Y u : V) : Prop :=
  ext (u ^ 2) X = 2 * ext u X + 1 ∧ ext (u ^ 2) Y = 2 * (ext u Y) ^ 2

def Exponential.Seqₛ (y X Y : V) : Prop :=
  ∀ u ≤ y, u ≠ 2 → PPow2 u → Seqₛ.Even X Y u ∨ Seqₛ.Odd X Y u

def Exponential.Seqₘ (x y X Y : V) : Prop :=
  ∃ u ≤ y ^ 2, u ≠ 2 ∧ PPow2 u ∧ ext u X = x ∧ ext u Y = y

/-- The graph of the exponential function, `y = 2^x`. -/
def Exponential (x y : V) : Prop :=
  (x = 0 ∧ y = 1) ∨
  ∃ X ≤ y ^ 4, ∃ Y ≤ y ^ 4, Exponential.Seq₀ X Y ∧ Exponential.Seqₛ y X Y ∧ Exponential.Seqₘ x y X Y

lemma Exponential.Seqₛ.iff (y X Y : V) :
  Exponential.Seqₛ y X Y ↔
  ∀ u ≤ y, u ≠ 2 → PPow2 u →
    ((∃ ext_u_X ≤ X, ext_u_X = ext u X ∧ 2 * ext_u_X = ext (u ^ 2) X) ∧
      (∃ ext_u_Y ≤ Y, ext_u_Y = ext u Y ∧ ext_u_Y ^ 2 = ext (u ^ 2) Y)) ∨
    ((∃ ext_u_X ≤ X, ext_u_X = ext u X ∧ 2 * ext_u_X + 1 = ext (u ^ 2) X) ∧
      (∃ ext_u_Y ≤ Y, ext_u_Y = ext u Y ∧ 2 * ext_u_Y ^ 2 = ext (u ^ 2) Y)) :=
  ⟨by intro H u hu ne2 ppu
      rcases H u hu ne2 ppu with (H | H)
      · exact Or.inl ⟨⟨ext u X, by simp [H.1]⟩, ⟨ext u Y, by simp [H.2]⟩⟩
      · exact Or.inr ⟨⟨ext u X, by simp [H.1]⟩, ⟨ext u Y, by simp [H.2]⟩⟩,
   by intro H u hu ne2 ppu
      rcases H u hu ne2 ppu with
        (⟨⟨_, _, rfl, hx⟩, ⟨_, _, rfl, hy⟩⟩ | ⟨⟨_, _, rfl, hx⟩, ⟨_, _, rfl, hy⟩⟩)
      · exact Or.inl ⟨by simp [hx], by simp [hy]⟩
      · exact Or.inr ⟨by simp [hx], by simp [hy]⟩⟩

def Exponential.Seqₛ.def : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (ppow2Def ⇜ ((Semiterm.bvar 0) :> (![]))) (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (extDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![]))))) (extDef ⇜ ((Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) :> (((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 1)]) :> ((Semiterm.bvar 3) :> (![]))))))) (Semiformula.bexsLTSucc (Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (extDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![]))))) (extDef ⇜ (((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 0)]) :> (((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 1)]) :> ((Semiterm.bvar 4) :> (![])))))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (extDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 3) :> (![]))))) (extDef ⇜ ((Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]), (Semiterm.numeral 1)]) :> (((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 1)]) :> ((Semiterm.bvar 3) :> (![]))))))) (Semiformula.bexsLTSucc (Semiterm.bvar 3) (@HWedge.hWedge _ _ _ Wedge.instHWedge (extDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![]))))) (extDef ⇜ ((Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 0)])]) :> (((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 1)]) :> ((Semiterm.bvar 4) :> (![]))))))))))))

instance Exponential.Seqₛ.defined :
    𝚺ᴬ₀-Relation₃[V] Exponential.Seqₛ via Exponential.Seqₛ.def := .mk fun v ↦ by
  simp [Exponential.Seqₛ.iff, Exponential.Seqₛ.def, sq]

lemma Exponential.graph_iff (x y : V) :
    Exponential x y ↔
    (x = 0 ∧ y = 1) ∨ ∃ X ≤ y ^ 4, ∃ Y ≤ y ^ 4,
      (1 = ext 4 X ∧ 2 = ext 4 Y) ∧
      Exponential.Seqₛ y X Y ∧
      (∃ u ≤ y ^ 2, u ≠ 2 ∧ PPow2 u ∧ x = ext u X ∧ y = ext u Y) :=
  ⟨by rintro (H | ⟨X, bX, Y, bY, H₀, Hₛ, ⟨u, hu, ne2, ppu, hX, hY⟩⟩)
      · exact Or.inl H
      · exact Or.inr
          ⟨X, bX, Y, bY, ⟨H₀.1.symm, H₀.2.symm⟩, Hₛ, ⟨u, hu, ne2, ppu, hX.symm, hY.symm⟩⟩,
   by rintro (H | ⟨X, bX, Y, bY, H₀, Hₛ, ⟨u, hu, ne2, ppu, hX, hY⟩⟩)
      · exact Or.inl H
      · exact Or.inr
          ⟨X, bX, Y, bY, ⟨H₀.1.symm, H₀.2.symm⟩, Hₛ, ⟨u, hu, ne2, ppu, hX.symm, hY.symm⟩⟩⟩

/-- The definition of the relation `y = 2^x`. -/
def _root_.FFL.FirstOrder.Arithmetic.exponentialDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 1)])) (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 4).operator ![(Semiterm.bvar 1)]) (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 4).operator ![(Semiterm.bvar 2)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HWedge.hWedge _ _ _ Wedge.instHWedge (extDef ⇜ ((Semiterm.numeral 1) :> ((Semiterm.numeral 4) :> ((Semiterm.bvar 1) :> (![]))))) (extDef ⇜ ((Semiterm.numeral 2) :> ((Semiterm.numeral 4) :> ((Semiterm.bvar 0) :> (![])))))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Exponential.Seqₛ.def ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))) (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.bvar 3)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (ppow2Def ⇜ ((Semiterm.bvar 0) :> (![]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (extDef ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![]))))) (extDef ⇜ ((Semiterm.bvar 4) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))))))))))

/-- The graph of the exponential function can be defined by a $\Delta_0$-formula. -/
instance Exponential.defined : 𝚺ᴬ₀-Relation[V] Exponential via exponentialDef := .mk fun v ↦ by
  simp [Exponential.graph_iff, exponentialDef, pow_four, sq]

/-- The graph of the exponential function can be defined by a $\Delta_0$-formula. -/
instance exponential_definable : 𝚺ᴬ₀-Relation (Exponential : V → V → Prop) :=
  Exponential.defined.to_definable

@[simp] instance exponential_definable' (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Relation (Exponential : V → V → Prop) :=
  exponential_definable.of_zero

namespace Exponential

def seqX₀ : V := 4

def seqY₀ : V := 2 * 4

lemma one_lt_four : (1 : V) < 4 := by
  rw [←three_add_one_eq_four]
  exact lt_add_of_pos_left 1 three_pos

lemma two_lt_three : (2 : V) < 3 := by rw [←two_add_one_eq_three]; exact lt_add_one 2

lemma three_lt_four : (3 : V) < 4 := by rw [←three_add_one_eq_four]; exact lt_add_one 3

lemma two_lt_four : (2 : V) < 4 := lt_trans two_lt_three three_lt_four

lemma seq₀_zero_two : Seq₀ (seqX₀ : V) (seqY₀ : V) := by simp [seqX₀, seqY₀, Seq₀, ext, two_lt_four]

lemma Seq₀.rem {X Y i : V} (h : Seq₀ X Y) (ppi : PPow2 i) (hi : 4 < i) :
    Seq₀ (X % i) (Y % i) := by
  rw [Seq₀, ext_rem, ext_rem] <;> try simp [ppi, hi]
  exact h

lemma Seqₛ.rem {y y' X Y i : V} (h : Seqₛ y X Y) (ppi : PPow2 i) (hi : y' ^ 2 < i) (hy : y' ≤ y) :
    Seqₛ y' (X % i) (Y % i) := by
  intro j hj ne2 ppj
  have : j ^ 2 < i := lt_of_le_of_lt (sq_le_sq.mpr hj) hi
  have : j < i := lt_of_le_of_lt (le_trans hj <| by simp) hi
  rcases h j (le_trans hj hy) ne2 ppj with (H | H)
  · left; simpa [Seqₛ.Even, ext_rem, ppj, ppj.sq, ppi, *] using H
  · right; simpa [Seqₛ.Odd, ext_rem, ppj, ppj.sq, ppi, *] using H

lemma seqₛ_one_zero_two : Seqₛ (1 : V) (seqX₀ : V) (seqY₀ : V) := by
  intro u leu; rcases le_one_iff_eq_zero_or_one.mp leu with (rfl | rfl) <;> simp

noncomputable def append (i X z : V) : V := X % i + z * i

lemma append_lt (i X : V) {z} (hz : z < i) : append i X z < i ^ 2 := calc
  append i X z = (X % i) + z * i := rfl
  _            < (1 + z) * i       := by simpa [add_mul] using mod_lt _ (pos_of_gt hz)
  _            ≤ i ^ 2               := by
    simpa [sq, add_comm] using mul_le_mul_of_nonneg_right (lt_iff_succ_le.mp hz) (by simp)

lemma ext_append_last (i X : V) {z} (hz : z < i) :
    ext i (append i X z) = z := by
  simp [ext, append, div_add_mul_self, show 0 < i from pos_of_gt hz, hz]

lemma ext_append_of_lt {i j : V} (hi : PPow2 i) (hj : PPow2 j) (hij : i < j) (X z : V) :
    ext i (append j X z) = ext i X := by
  have : i ^ 2 ∣ j := Pow2.dvd_of_le hi.pow2.sq hj.pow2 (PPow2.sq_le_of_lt hi hj hij)
  calc
    ext i (append j X z) = ext i ((X % j) + z * j)       := rfl
    _                    = ext i (X % j)                 :=
      ext_add_of_dvd_sq_right hi.pos (Dvd.dvd.mul_left this z)
    _                    = ext i (j * (X / j) + (X % j)) := by
      rw [add_comm]; refine Eq.symm <| ext_add_of_dvd_sq_right hi.pos (Dvd.dvd.mul_right this _)
    _                    = ext i X                         := by simp [div_add_mod]

lemma Seq₀.append {X Y i x y : V} (H : Seq₀ X Y) (ppi : PPow2 i) (hi : 4 < i) :
    Seq₀ (append i X x) (append i Y y) := by
  rw [Seq₀, ext_append_of_lt, ext_append_of_lt] <;> try simp [ppi, hi]
  exact H

lemma Seqₛ.append {z x y X Y i : V} (h : Seqₛ z X Y) (ppi : PPow2 i) (hz : z < i) :
    Seqₛ z (append (i ^ 2) X x) (append (i ^ 2) Y y) := by
  intro j hj ne2 ppj
  have : j < i ^ 2 := lt_of_lt_of_le (lt_of_le_of_lt hj hz) (by simp)
  have : j ^ 2 < i ^ 2 := sq_lt_sq.mpr (lt_of_le_of_lt hj hz)
  rcases h j hj ne2 ppj with (H | H)
  · simp only [Even, Odd]
    left; rw [ext_append_of_lt, ext_append_of_lt, ext_append_of_lt, ext_append_of_lt] <;>
      try simp [ppi.sq, ppj.sq, *]
    exact H
  · simp only [Even, Odd]
    right; rw [ext_append_of_lt, ext_append_of_lt, ext_append_of_lt, ext_append_of_lt] <;>
      try simp [ppi.sq, ppj.sq, *]
    exact H

@[simp] lemma exponential_zero_one : Exponential (0 : V) 1 := Or.inl (by simp)

@[simp] lemma exponential_one_two : Exponential (1 : V) 2 :=
  Or.inr ⟨
    4, by simp [pow_four_eq_sq_sq, two_pow_two_eq_four],
    2 * 4, by simpa [pow_four_eq_sq_sq, two_pow_two_eq_four, sq (4 : V)] using le_of_lt two_lt_four,
    by simp [Seq₀, ext, two_lt_four],
    by simpa [Seqₛ] using fun i hi ne2 ppi ↦ False.elim <| not_le.mpr (ppi.two_lt ne2) hi,
    ⟨4, by simp [two_pow_two_eq_four], by simp, by simp [ext, two_lt_four]⟩⟩

lemma pow2_ext_of_seq₀_of_seqₛ {y X Y : V} (h₀ : Exponential.Seq₀ X Y) (hₛ : Exponential.Seqₛ y X Y)
    {i} (ne2 : i ≠ 2) (hi : i ≤ y ^ 2) (ppi : PPow2 i) : Pow2 (ext i Y) := by
  induction i using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind i IH =>
    by_cases ei : i = 4
    · rcases ei with rfl; simp [h₀.2]
    · have ppsq : Pow2 (ext (√i) Y) :=
        IH (√i) (sqrt_lt_self_of_one_lt ppi.one_lt) (ppi.sqrt_ne_two ne2 ei)
          (le_trans (by simp) hi) (ppi.sqrt ne2)
      rcases show Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) from
        hₛ (√i) (sqrt_le_of_le_sq <| hi) (ppi.sqrt_ne_two ne2 ei) (ppi.sqrt ne2) with (heven | hodd)
      · have : ext i Y = (ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2] using heven.2
        simp [this, ppsq]
      · have : ext i Y = 2*(ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2] using hodd.2
        simp [this, ppsq]

lemma range_pow2 {x y : V} (h : Exponential x y) : Pow2 y := by
  rcases h with (⟨rfl, rfl⟩ | ⟨X, bX, Y, bY, H₀, Hₛ, ⟨u, hu, ne2, ppu, rfl, rfl⟩⟩)
  · simp
  · exact pow2_ext_of_seq₀_of_seqₛ H₀ Hₛ ne2 hu ppu

lemma le_sq_ext_of_seq₀_of_seqₛ {y X Y : V}
    (h₀ : Exponential.Seq₀ X Y) (hₛ : Exponential.Seqₛ y X Y)
    {i} (ne2 : i ≠ 2) (hi : i ≤ y ^ 2) (ppi : PPow2 i) : i ≤ (ext i Y) ^ 2 := by
  induction i using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind i IH =>
    by_cases ei : i = 4
    · rcases ei with rfl; simp [h₀.2, two_pow_two_eq_four]
    · have IH : √i ≤ (ext (√i) Y) ^ 2 :=
        IH (√i) (sqrt_lt_self_of_one_lt ppi.one_lt) (ppi.sqrt_ne_two ne2 ei)
          (le_trans (by simp) hi) (ppi.sqrt ne2)
      rcases show Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) from
        hₛ (√i) (sqrt_le_of_le_sq <| hi) (ppi.sqrt_ne_two ne2 ei) (ppi.sqrt ne2) with (heven | hodd)
      · have : ext i Y = (ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2] using heven.2
        have : √i ≤ ext i Y := by simpa [this] using IH
        simpa [ppi.sq_sqrt_eq ne2] using sq_le_sq.mpr this
      · have : ext i Y = 2*(ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2] using hodd.2
        have : 2 * √i ≤ ext i Y := by simpa [this] using mul_le_mul_left (a := 2) IH
        have : √i ≤ ext i Y := le_trans (le_mul_of_pos_left <| by simp) this
        simpa [ppi.sq_sqrt_eq ne2] using sq_le_sq.mpr this

example {a b c : ℕ} : a * (b * c) = b * (a * c) := by exact Nat.mul_left_comm a b c

lemma two_mul_ext_le_of_seq₀_of_seqₛ {y X Y : V}
    (h₀ : Exponential.Seq₀ X Y) (hₛ : Exponential.Seqₛ y X Y)
    {i} (ne2 : i ≠ 2) (hi : i ≤ y ^ 2) (ppi : PPow2 i) : 2 * ext i Y ≤ i := by
  induction i using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind i IH =>
    by_cases ei : i = 4
    · rcases ei with rfl; simp [h₀.2, two_mul_two_eq_four]
    · have IH : 2 * ext (√i) Y ≤ √i :=
        IH (√i) (sqrt_lt_self_of_one_lt ppi.one_lt) (ppi.sqrt_ne_two ne2 ei)
          (le_trans (by simp) hi) (ppi.sqrt ne2)
      rcases show Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) from
        hₛ (√i) (sqrt_le_of_le_sq <| hi) (ppi.sqrt_ne_two ne2 ei) (ppi.sqrt ne2) with (heven | hodd)
      · have : ext i Y = (ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2] using heven.2
        calc
          2 * ext i Y ≤ 2 * (2 * ext i Y)  := le_mul_of_pos_left (by simp)
          _           = (2 * ext (√i) Y) ^ 2 := by simp [this, sq, mul_left_comm, mul_assoc]
          _           ≤ (√i) ^ 2             := sq_le_sq.mpr IH
          _           = i                  := ppi.sq_sqrt_eq ne2
      · have : ext i Y = 2*(ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2] using hodd.2
        calc
          2 * ext i Y = (2 * ext (√i) Y) ^ 2 := by simp [this, sq, mul_left_comm, mul_assoc]
          _           ≤ (√i) ^ 2             := sq_le_sq.mpr IH
          _           = i                  := ppi.sq_sqrt_eq ne2

lemma exponential_exists_sq_of_exponential_even {x y : V} :
    Exponential (2 * x) y → ∃ y', y = y' ^ 2 ∧ Exponential x y' := by
  rintro (⟨hx, rfl⟩ | ⟨X, _, Y, _, hseq₀, hseqₛ, i, hi, ne2, ppi, hXx, hYy⟩)
  · exact ⟨1, by simp [show x = 0 from by simpa using hx]⟩
  by_cases ne4 : i = 4
  · rcases ne4 with rfl
    have ex : 1 = 2 * x := by simpa [hseq₀.1] using hXx
    have : (2 : V) ∣ 1 := by rw [ex]; simp
    have : ¬(2 : V) ∣ 1 := not_dvd_of_lt (by simp) one_lt_two
    contradiction
  have : Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) :=
    hseqₛ (√i) (sqrt_le_of_le_sq hi) (ppi.sqrt_ne_two ne2 ne4) (ppi.sqrt ne2)
  rcases this with (⟨hXi, hYi⟩ | ⟨hXi, _⟩)
  · have hXx : x = ext (√i) X := by simpa [ppi.sq_sqrt_eq ne2, hXx] using hXi
    have hYy : y = (ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2, hYy] using hYi
    let X' := X % i
    let Y' := Y % i
    have bX' : X' ≤ (ext (√i) Y) ^ 4 := by
      simpa [pow_four_eq_sq_sq, ←hYy] using le_trans (le_of_lt <| by simp [X', ppi.pos]) hi
    have bY' : Y' ≤ (ext (√i) Y) ^ 4 := by
      simpa [pow_four_eq_sq_sq, ←hYy] using le_trans (le_of_lt <| by simp [Y', ppi.pos]) hi
    have hseqₛ' : Seqₛ (ext (√i) Y) X' Y' :=
      hseqₛ.rem ppi (sq_lt_of_lt_sqrt <| ext_lt Y (ppi.sqrt ne2).pos) (by simp [hYy])
    have hseqₘ' : Seqₘ x (ext (√i) Y) X' Y' :=
      ⟨√i, sqrt_le_of_le_sq <| by simp [←hYy, hi], ppi.sqrt_ne_two ne2 ne4, ppi.sqrt ne2,
       by have : √i < i := sqrt_lt_self_of_one_lt ppi.one_lt
          simp [X', Y', this, ext_rem, ppi, ppi.sqrt ne2, hXx]⟩
    have : Exponential x (ext (√i) Y) :=
      Or.inr ⟨X', bX', Y', bY', hseq₀.rem ppi (ppi.four_lt ne2 ne4), hseqₛ', hseqₘ'⟩
    exact ⟨ext (√i) Y, hYy, this⟩
  · have : 2 ∣ ext i X := by simp [hXx]
    have : ¬2 ∣ ext i X := by
      simp [show ext i X = 2 * ext (√i) X + 1 from by simpa [ppi.sq_sqrt_eq ne2] using hXi,
        ←mod_eq_zero_iff_dvd]
    contradiction

lemma bit_zero {x y : V} : Exponential x y → Exponential (2 * x) (y ^ 2) := by
  rintro (⟨hx, rfl⟩ | ⟨X, _, Y, _, hseq₀, hseqₛ, i, hi, ne2, ppi, hXx, hYy⟩)
  · rcases hx with rfl; simp
  have hxsqi : 2 * x < i ^ 2 := lt_of_lt_of_le (by simp [←hXx, ppi.pos]) (two_mul_le_sq ppi.two_le)
  have hysqi : y ^ 2 < i ^ 2 := sq_lt_sq.mpr <| by simp [←hYy, ppi.pos]
  have hiisq : i < i ^ 2 := lt_square_of_lt ppi.one_lt
  let X' := append (i ^ 2) X (2 * x)
  let Y' := append (i ^ 2) Y (y ^ 2)
  have bX' : X' ≤ (y ^ 2) ^ 4 := by
    have : X' < i ^ 4 := by simpa [pow_four_eq_sq_sq] using append_lt (i ^ 2) X hxsqi
    exact le_trans (le_of_lt this) (pow_le_pow_left' hi 4)
  have bY' : Y' ≤ (y ^ 2) ^ 4 := by
    have : Y' < i ^ 4 := by simpa [pow_four_eq_sq_sq] using append_lt (i ^ 2) Y hysqi
    exact le_trans (le_of_lt this) (pow_le_pow_left' hi 4)
  have hseq₀' : Seq₀ X' Y' :=
    hseq₀.append ppi.sq (ppi.sq.four_lt ppi.sq_ne_two (ppi.sq_ne_four ne2))
  have hseqₛ' : Seqₛ (y ^ 2) X' Y' := by
    intro j hj jne2 ppj
    by_cases hjy : j ≤ y
    · have : Seqₛ y X' Y' := hseqₛ.append ppi (by simp [←hYy, ppi.pos])
      exact this j hjy jne2 ppj
    · have : i = j := by
        have : Pow2 y := by simpa [hYy] using pow2_ext_of_seq₀_of_seqₛ hseq₀ hseqₛ ne2 hi ppi
        exact PPow2.sq_uniq this ppi ppj
          ⟨by simp [←hYy, ppi.pos], hi⟩ ⟨by simpa using hjy, hj⟩
      rcases this with rfl
      left
      suffices ext (i ^ 2) X' = 2 * ext i X' ∧ ext (i ^ 2) Y' = ext i Y' ^ 2 by simpa [Seqₛ.Even]
      constructor
      · calc
          ext (i ^ 2) X' = 2 * x        := ext_append_last _ _ hxsqi
          _              = 2 * ext i X  := by simp [hXx]
          _              = 2 * ext i X' := by rw [ext_append_of_lt ppi ppi.sq hiisq]
      · calc
          ext (i ^ 2) Y' = y ^ 2          := ext_append_last _ _ hysqi
          _              = ext i Y ^ 2  := by simp [hYy]
          _              = ext i Y' ^ 2 := by rw [ext_append_of_lt ppi ppi.sq hiisq]
  have hseqₘ' : Seqₘ (2 * x) (y ^ 2) X' Y' :=
    ⟨i ^ 2, sq_le_sq.mpr hi, ppi.sq_ne_two, ppi.sq,
     by rw [ext_append_last, ext_append_last] <;> simp [hxsqi, hysqi]⟩
  exact Or.inr <| ⟨X', bX', Y', bY', hseq₀', hseqₛ', hseqₘ'⟩

lemma exponential_even {x y : V} : Exponential (2 * x) y ↔ ∃ y', y = y' ^ 2 ∧ Exponential x y' :=
  ⟨exponential_exists_sq_of_exponential_even, by rintro ⟨y, rfl, h⟩; exact bit_zero h⟩

lemma exponential_even_sq {x y : V} : Exponential (2 * x) (y ^ 2) ↔ Exponential x y :=
  ⟨by intro h
      rcases exponential_exists_sq_of_exponential_even h with ⟨y', e, h⟩
      simpa [show y = y' from by simpa using e] using h,
   bit_zero⟩

lemma exponential_exists_sq_of_exponential_odd {x y : V} :
    Exponential (2 * x + 1) y → ∃ y', y = 2 * y' ^ 2 ∧ Exponential x y' := by
  rintro (⟨hx, rfl⟩ | ⟨X, _, Y, _, hseq₀, hseqₛ, i, hi, ne2, ppi, hXx, hYy⟩)
  · simp at hx
  by_cases ne4 : i = 4
  · rcases ne4 with rfl
    have ex : x = 0 := by simpa [hseq₀.1] using hXx
    have ey : y = 2 := by simpa [hseq₀.2] using Eq.symm hYy
    exact ⟨1, by simp [ex, ey]⟩
  have : Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) :=
    hseqₛ (√i) (sqrt_le_of_le_sq hi) (ppi.sqrt_ne_two ne2 ne4) (ppi.sqrt ne2)
  rcases this with (⟨hXi, _⟩ | ⟨hXi, hYi⟩)
  · have hXx : 2 * x + 1 = 2 * ext (√i) X := by simpa [ppi.sq_sqrt_eq ne2, hXx] using hXi
    have : 2 ∣ 2 * x + 1 := by rw [hXx]; simp
    have : ¬2 ∣ 2 * x + 1 := by simp [←mod_eq_zero_iff_dvd]
    contradiction
  · have hXx : x = ext (√i) X := by simpa [ppi.sq_sqrt_eq ne2, hXx] using hXi
    have hYy : y = 2 * (ext (√i) Y) ^ 2 := by simpa [ppi.sq_sqrt_eq ne2, hYy] using hYi
    let X' := X % i
    let Y' := Y % i
    have bsqi : √i ≤ (ext (√i) Y) ^ 2 :=
      le_sq_ext_of_seq₀_of_seqₛ hseq₀ hseqₛ (ppi.sqrt_ne_two ne2 ne4) (le_trans (by simp) hi)
        (ppi.sqrt ne2)
    have bi : i ≤ ext (√i) Y ^ 4 := by
      simpa [pow_four_eq_sq_sq, ppi.sq_sqrt_eq ne2] using sq_le_sq.mpr bsqi
    have bX' : X' ≤ (ext (√i) Y) ^ 4 := le_trans (le_of_lt <| by simp [X', ppi.pos]) bi
    have bY' : Y' ≤ (ext (√i) Y) ^ 4 := le_trans (le_of_lt <| by simp [Y', ppi.pos]) bi
    have hseqₛ' : Seqₛ (ext (√i) Y) X' Y' :=
      hseqₛ.rem ppi (sq_lt_of_lt_sqrt <| ext_lt Y (ppi.sqrt ne2).pos) (le_trans (le_sq _)
        (by simp [hYy]))
    have hseqₘ' : Seqₘ x (ext (√i) Y) X' Y' :=
      ⟨√i, bsqi, ppi.sqrt_ne_two ne2 ne4, ppi.sqrt ne2,
       by have : √i < i := sqrt_lt_self_of_one_lt ppi.one_lt
          simp [X', Y', this, ext_rem, ppi, ppi.sqrt ne2, hXx]⟩
    have : Exponential x (ext (√i) Y) :=
      Or.inr ⟨X', bX', Y', bY', hseq₀.rem ppi (ppi.four_lt ne2 ne4), hseqₛ', hseqₘ'⟩
    exact ⟨ext (√i) Y, hYy, this⟩

lemma bit_one {x y : V} : Exponential x y → Exponential (2 * x + 1) (2 * y ^ 2) := by
  rintro (⟨hx, rfl⟩ | ⟨X, _, Y, _, hseq₀, hseqₛ, i, hi, ne2, ppi, hXx, hYy⟩)
  · rcases hx with rfl; simp
  have hxsqi : 2 * x + 1 < i ^ 2 := calc
    2 * x + 1 < 2 * i + 1 := by simp [←hXx, ppi.pos]
    _         ≤ i ^ 2     := lt_iff_succ_le.mp (two_mul_lt_sq <| ppi.two_lt ne2)
  have hysqi : 2 * y ^ 2 < i ^ 2 := by
    have : 2 * ext i Y ≤ i := two_mul_ext_le_of_seq₀_of_seqₛ hseq₀ hseqₛ ne2 hi ppi
    suffices 2 * (2 * y ^ 2) < 2 * i ^ 2 from lt_of_mul_lt_mul_left this
    calc
      2 * (2 * y ^ 2) = (2 * y) ^ 2 := by simp [sq, mul_assoc, mul_left_comm y 2]
      _               ≤ i ^ 2       := sq_le_sq.mpr (by simpa [hYy] using this)
      _               < 2 * i ^ 2   := lt_mul_of_one_lt_left ppi.sq.pos one_lt_two
  have hiisq : i < i ^ 2 := lt_square_of_lt ppi.one_lt
  let X' := append (i ^ 2) X (2 * x + 1)
  let Y' := append (i ^ 2) Y (2 * (y ^ 2))
  have bX' : X' ≤ (2 * y ^ 2) ^ 4 := by
    have : X' < i ^ 4 := by simpa [pow_four_eq_sq_sq] using append_lt (i ^ 2) X hxsqi
    exact le_trans (le_of_lt this) (pow_le_pow_left' (le_trans hi <| by simp) 4)
  have bY' : Y' ≤ (2 * y ^ 2) ^ 4 := by
    have : Y' < i ^ 4 := by simpa [pow_four_eq_sq_sq] using append_lt (i ^ 2) Y hysqi
    exact le_trans (le_of_lt this) (pow_le_pow_left' (le_trans hi <| by simp) 4)
  have hseq₀' : Seq₀ X' Y' :=
    hseq₀.append ppi.sq (ppi.sq.four_lt ppi.sq_ne_two (ppi.sq_ne_four ne2))
  have hseqₛ' : Seqₛ (2 * y ^ 2) X' Y' := by
    intro j hj jne2 ppj
    by_cases hjy : j ≤ y
    · have : Seqₛ y X' Y' := hseqₛ.append ppi (by simp [←hYy, ppi.pos])
      exact this j hjy jne2 ppj
    · have : i = j := by
        have : Pow2 y := by simpa [hYy] using pow2_ext_of_seq₀_of_seqₛ hseq₀ hseqₛ ne2 hi ppi
        exact PPow2.two_mul_sq_uniq this ppi ppj
          ⟨by simp [←hYy, ppi.pos], le_trans hi (by simp)⟩ ⟨by simpa using hjy, hj⟩
      rcases this with rfl
      right
      suffices ext (i ^ 2) X' = 2 * ext i X' + 1 ∧ ext (i ^ 2) Y' = 2 * ext i Y' ^ 2 by
        simpa [Seqₛ.Odd]
      constructor
      · calc
          ext (i ^ 2) X' = 2 * x + 1        := ext_append_last _ _ hxsqi
          _              = 2 * ext i X + 1  := by simp [hXx]
          _              = 2 * ext i X' + 1 := by rw [ext_append_of_lt ppi ppi.sq hiisq]
      · calc
          ext (i ^ 2) Y' = 2 * y ^ 2          := ext_append_last _ _ hysqi
          _              = 2 * ext i Y ^ 2  := by simp [hYy]
          _              = 2 * ext i Y' ^ 2 := by rw [ext_append_of_lt ppi ppi.sq hiisq]
  have hseqₘ' : Seqₘ (2 * x + 1) (2 * y ^ 2) X' Y' :=
    ⟨i ^ 2, sq_le_sq.mpr (le_trans hi <| by simp), ppi.sq_ne_two, ppi.sq,
     by rw [ext_append_last, ext_append_last] <;> try simp [hxsqi, hysqi]⟩
  exact Or.inr <| ⟨X', bX', Y', bY', hseq₀', hseqₛ', hseqₘ'⟩

lemma exponential_odd {x y : V} :
    Exponential (2 * x + 1) y ↔ ∃ y', y = 2 * y' ^ 2 ∧ Exponential x y' :=
  ⟨exponential_exists_sq_of_exponential_odd, by rintro ⟨y, rfl, h⟩; exact bit_one h⟩

lemma exponential_odd_two_mul_sq {x y : V} :
    Exponential (2 * x + 1) (2 * y ^ 2) ↔ Exponential x y :=
  ⟨by intro h
      rcases exponential_exists_sq_of_exponential_odd h with ⟨y', e, h⟩
      simpa [show y = y' from by simpa using e] using h,
   bit_one⟩

lemma two_le_ext_of_seq₀_of_seqₛ {y X Y : V}
    (h₀ : Exponential.Seq₀ X Y) (hₛ : Exponential.Seqₛ y X Y)
    {i} (ne2 : i ≠ 2) (hi : i ≤ y ^ 2) (ppi : PPow2 i) : 2 ≤ ext i Y := by
  induction i using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind i IH =>
    by_cases ei : i = 4
    · rcases ei with rfl; simp [h₀.2]
    · have IH : 2 ≤ ext (√i) Y :=
        IH (√i) (sqrt_lt_self_of_one_lt ppi.one_lt) (ppi.sqrt_ne_two ne2 ei)
          (le_trans (by simp) hi) (ppi.sqrt ne2)
      rcases show Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) from
        hₛ (√i) (sqrt_le_of_le_sq <| hi) (ppi.sqrt_ne_two ne2 ei) (ppi.sqrt ne2) with (heven | hodd)
      · calc
          2 ≤ ext (√i) Y     := IH
          _ ≤ (ext (√i) Y) ^ 2 := by simp
          _ = ext i Y        := by simpa [ppi.sq_sqrt_eq ne2] using Eq.symm heven.2
      · calc
          2 ≤ ext (√i) Y         := IH
          _ ≤ (ext (√i) Y) ^ 2     := by simp
          _ ≤ 2 * (ext (√i) Y) ^ 2 := by simp
          _ = ext i Y            := by simpa [ppi.sq_sqrt_eq ne2] using Eq.symm hodd.2

lemma ext_le_ext_of_seq₀_of_seqₛ {y X Y : V}
    (h₀ : Exponential.Seq₀ X Y) (hₛ : Exponential.Seqₛ y X Y)
    {i} (ne2 : i ≠ 2) (hi : i ≤ y ^ 2) (ppi : PPow2 i) : ext i X < ext i Y := by
  induction i using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind i IH =>
    by_cases ne4 : i = 4
    · rcases ne4 with rfl; simp [h₀.1, h₀.2]
    · have IH : ext (√i) X < ext (√i) Y :=
        IH (√i) (sqrt_lt_self_of_one_lt ppi.one_lt) (ppi.sqrt_ne_two ne2 ne4)
          (le_trans (by simp) hi) (ppi.sqrt ne2)
      have twole : 2 ≤ ext (√i) Y :=
        two_le_ext_of_seq₀_of_seqₛ h₀ hₛ (ppi.sqrt_ne_two ne2 ne4) (le_trans (by simp) hi)
          (ppi.sqrt ne2)
      rcases show Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) from
        hₛ (√i) (sqrt_le_of_le_sq <| hi) (ppi.sqrt_ne_two ne2 ne4) (ppi.sqrt ne2)
          with (heven | hodd)
      · calc
          ext i X = 2 * ext (√i) X := by simpa [ppi.sq_sqrt_eq ne2] using heven.1
          _       < 2 * ext (√i) Y := by simpa using IH
          _       ≤ ext (√i) Y ^ 2   := two_mul_le_sq twole
          _       = ext i Y        := by simpa [ppi.sq_sqrt_eq ne2] using Eq.symm heven.2
      · calc
          ext i X = 2 * ext (√i) X + 1 := by simpa [ppi.sq_sqrt_eq ne2] using hodd.1
          _       < 2 * ext (√i) Y + 1 := by simpa using IH
          _       ≤ 2 * ext (√i) Y ^ 2   :=
            lt_iff_succ_le.mp <| (mul_lt_mul_iff_right₀ <| by simp).mpr
              <| lt_self_pow₀ (one_lt_iff_two_le.mpr twole) (by simp)
          _       = ext i Y            := by simpa [ppi.sq_sqrt_eq ne2] using Eq.symm hodd.2

lemma range_pos {x y : V} (h : Exponential x y) : 0 < y := by
  rcases h with (⟨rfl, rfl⟩ | ⟨X, bX, Y, bY, H₀, Hₛ, ⟨u, hu, ne2, ppu, rfl, rfl⟩⟩)
  · simp
  · have : 2 ≤ ext u Y := two_le_ext_of_seq₀_of_seqₛ H₀ Hₛ ne2 hu ppu
    exact lt_of_lt_of_le (by simp) this

lemma lt {x y : V} (h : Exponential x y) : x < y := by
  rcases h with (⟨rfl, rfl⟩ | ⟨X, bX, Y, bY, H₀, Hₛ, ⟨u, hu, ne2, ppu, rfl, rfl⟩⟩)
  · simp
  · exact ext_le_ext_of_seq₀_of_seqₛ H₀ Hₛ ne2 hu ppu

lemma not_exponential_of_le {x y : V} (h : x ≤ y) : ¬Exponential y x := by
  intro hxy; exact not_le.mpr (lt hxy) h

@[simp] lemma one_not_even (a : V) : 1 ≠ 2 * a := by
  intro h
  have : (2 : V) ∣ 1 := by rw [h]; simp
  have : ¬(2 : V) ∣ 1 := not_dvd_of_lt (by simp) one_lt_two
  contradiction

@[simp] lemma exponential_two_four : Exponential (2 : V) 4 := by
  simpa [two_pow_two_eq_four] using (show Exponential (1 : V) 2 from by simp).bit_zero

lemma exponential_succ {x y : V} : Exponential (x + 1) y ↔ ∃ z, y = 2 * z ∧ Exponential x z := by
  suffices x < y → (Exponential (x + 1) y ↔ ∃ z ≤ y, y = 2 * z ∧ Exponential x z) by
    by_cases hxy : x < y
    · simp only [this hxy]
      exact ⟨by rintro ⟨z, _, rfl, hz⟩; exact ⟨z, rfl, hz⟩,
             by rintro ⟨z, rfl, hz⟩; exact ⟨z, by simpa using hz⟩⟩
    · suffices ∀ z, y = 2 * z → ¬Exponential x z by
        simpa [not_exponential_of_le (show y ≤ x + 1 from le_add_right (by simpa using hxy))]
      rintro z rfl
      exact not_exponential_of_le (le_trans le_two_mul_left <| by simpa using hxy)
  · revert x
    induction y using ISigma0.order_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    case ind y IH =>
      intro x hxy
      rcases even_or_odd x with ⟨x, (rfl | rfl)⟩
      · constructor
        · intro H
          rcases exponential_odd.mp H with ⟨y, rfl, H'⟩
          exact ⟨y ^ 2, by simp, rfl, H'.bit_zero⟩
        · rintro ⟨y, hy, rfl, H⟩
          rcases exponential_even.mp H with ⟨y, rfl, H'⟩
          exact H'.bit_one
      · constructor
        · intro H
          have : Exponential (2 * (x + 1)) y := by
            simpa [mul_add, add_assoc, one_add_one_eq_two] using H
          rcases exponential_even.mp this with ⟨y, rfl, H'⟩
          have : 1 < y := by
            simpa using (show 1 < y ^ 2 from lt_of_le_of_lt (by simp) hxy)
          have : Exponential (x + 1) y ↔ ∃ z ≤ y, y = 2 * z ∧ Exponential x z :=
            IH y (lt_square_of_lt <| this) (lt_trans (by simp) H'.lt)
          rcases this.mp H' with ⟨y, _, rfl, H''⟩
          exact ⟨2 * y ^ 2, by simp [sq, mul_assoc, mul_left_comm y 2],
            by simp [sq, mul_assoc, mul_left_comm y 2], H''.bit_one⟩
        · rintro ⟨y, _, rfl, H⟩
          rcases exponential_odd.mp H with ⟨y, rfl, H'⟩
          by_cases ne1 : y = 1
          · rcases ne1 with rfl
            rcases (show x = 0 from by simpa using H'.lt)
            simp [one_add_one_eq_two, two_mul_two_eq_four]
          have : y < y ^ 2 := lt_square_of_lt <| one_lt_iff_two_le.mpr <| H'.range_pow2.two_le ne1
          have : Exponential (x + 1) (2 * y) ↔ ∃ z ≤ 2 * y, 2 * y = 2 * z ∧ Exponential x z :=
            IH (2 * y) (by simpa using lt_of_lt_of_le this le_two_mul_left)
              (lt_of_lt_of_le H'.lt <| by simp)
          have : Exponential (x + 1) (2 * y) := this.mpr ⟨y, by simp, rfl, H'⟩
          simpa [sq, mul_add, add_assoc, mul_assoc, one_add_one_eq_two, mul_left_comm y 2]
            using this.bit_zero

lemma exponential_succ_mul_two {x y : V} : Exponential (x + 1) (2 * y) ↔ Exponential x y :=
  ⟨by intro h; rcases exponential_succ.mp h with ⟨y', e, h⟩;
      simpa [show y = y' from by simpa using e] using h,
   by intro h; exact exponential_succ.mpr ⟨y, rfl, h⟩⟩

alias ⟨of_succ_two_mul, succ⟩ := exponential_succ_mul_two

lemma one_le_ext_of_seq₀_of_seqₛ {y X Y : V}
    (h₀ : Exponential.Seq₀ X Y) (hₛ : Exponential.Seqₛ y X Y)
    {i} (ne2 : i ≠ 2) (hi : i ≤ y ^ 2) (ppi : PPow2 i) : 1 ≤ ext i X := by
  induction i using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind i IH =>
    by_cases ne4 : i = 4
    · rcases ne4 with rfl; simp [h₀.1]
    · have IH : 1 ≤ ext (√i) X :=
      IH (√i) (sqrt_lt_self_of_one_lt ppi.one_lt) (ppi.sqrt_ne_two ne2 ne4)
        (le_trans (by simp) hi) (ppi.sqrt ne2)
      rcases show Seqₛ.Even X Y (√i) ∨ Seqₛ.Odd X Y (√i) from
        hₛ (√i) (sqrt_le_of_le_sq <| hi) (ppi.sqrt_ne_two ne2 ne4) (ppi.sqrt ne2)
          with (heven | hodd)
      · have : ext i X = 2 * ext (√i) X := by simpa [ppi.sq_sqrt_eq ne2] using heven.1
        exact le_trans IH (by simp [this])
      · have : ext i X = 2 * ext (√i) X + 1 := by simpa [ppi.sq_sqrt_eq ne2] using hodd.1
        simp [this]

lemma zero_uniq {y : V} (h : Exponential 0 y) : y = 1 := by
  rcases h with (⟨_, rfl⟩ | ⟨X, _, Y, _, H₀, Hₛ, ⟨u, hu, ne2, ppu, hX, _⟩⟩)
  · rfl
  · have : 1 ≤ ext u X  := one_le_ext_of_seq₀_of_seqₛ H₀ Hₛ ne2 hu ppu
    simp [hX] at this

@[simp] lemma zero_uniq_iff {y : V} : Exponential 0 y ↔ y = 1 :=
  ⟨zero_uniq, by rintro rfl; simp⟩

lemma succ_lt_s {y : V} (h : Exponential (x + 1) y) : 2 ≤ y := by
  rcases h with (⟨h, rfl⟩ | ⟨X, _, Y, _, H₀, Hₛ, ⟨u, hu, ne2, ppu, _, hY⟩⟩)
  · simp at h
  · simpa [hY] using two_le_ext_of_seq₀_of_seqₛ H₀ Hₛ ne2 hu ppu

protected lemma uniq {x y₁ y₂ : V} : Exponential x y₁ → Exponential x y₂ → y₁ = y₂ := by
  intro h₁ h₂
  wlog h : y₁ ≤ y₂
  · exact Eq.symm <| this h₂ h₁ (show y₂ ≤ y₁ from le_of_not_ge h)
  revert x h y₁
  suffices ∀ x < y₂, ∀ y₁ ≤ y₂, Exponential x y₁ → Exponential x y₂ → y₁ = y₂ by
    intro x y₁ h₁ h₂ hy; exact this x h₂.lt y₁ hy h₁ h₂
  induction y₂ using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind y₂ IH =>
    intro x _ y₁ h h₁ h₂
    rcases zero_or_succ x with (rfl | ⟨x, rfl⟩)
    · simp [h₁.zero_uniq, h₂.zero_uniq]
    · rcases exponential_succ.mp h₁ with ⟨y₁, rfl, h₁'⟩
      rcases exponential_succ.mp h₂ with ⟨y₂, rfl, h₂'⟩
      have : y₁ = y₂ := IH y₂ (lt_mul_of_pos_of_one_lt_left h₂'.range_pos one_lt_two)
        x h₂'.lt y₁ (by simpa using h) h₁' h₂'
      simp [this]

protected lemma inj {x₁ x₂ y : V} : Exponential x₁ y → Exponential x₂ y → x₁ = x₂ := by
  intro h₁ h₂
  revert x₁ x₂ h₁ h₂
  suffices ∀ x₁ < y, ∀ x₂ < y, Exponential x₁ y → Exponential x₂ y → x₁ = x₂ by
    intro x₁ x₂ h₁ h₂; exact this x₁ h₁.lt x₂ h₂.lt h₁ h₂
  induction y using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind y IH =>
    intro x₁ _ x₂ _ h₁ h₂
    rcases zero_or_succ x₁ with (rfl | ⟨x₁, rfl⟩) <;> rcases zero_or_succ x₂ with (rfl | ⟨x₂, rfl⟩)
    · rfl
    · rcases h₁.zero_uniq
      rcases exponential_succ.mp h₂ with ⟨z, hz⟩
      simp at hz
    · rcases h₂.zero_uniq
      rcases exponential_succ.mp h₁ with ⟨z, hz⟩
      simp at hz
    · rcases exponential_succ.mp h₁ with ⟨y, rfl, hy₁⟩
      have hy₂ : Exponential x₂ y := h₂.of_succ_two_mul
      have : x₁ = x₂ :=
        IH y (lt_mul_of_pos_of_one_lt_left hy₁.range_pos one_lt_two)
          x₁ hy₁.lt x₂ hy₂.lt hy₁ hy₂
      simp [this]

lemma exponential_elim {x y : V} :
    Exponential x y ↔ (x = 0 ∧ y = 1) ∨ ∃ x', ∃ y', x = x' + 1 ∧ y = 2 * y' ∧ Exponential x' y' :=
  ⟨by intro h
      rcases zero_or_succ x with (rfl | ⟨x', rfl⟩)
      · simp [h.zero_uniq]
      · right; rcases exponential_succ.mp h with ⟨y', rfl, H⟩
        exact ⟨x', y', rfl, rfl, H⟩,
   by rintro (⟨rfl, rfl⟩ | ⟨x, y, rfl, rfl, h⟩)
      · simp
      · exact h.succ⟩

lemma monotone {x₁ x₂ y₁ y₂ : V} : Exponential x₁ y₁ → Exponential x₂ y₂ → x₁ < x₂ → y₁ < y₂ := by
  suffices ∀ x₁ < y₁, ∀ y₂ ≤ y₁, ∀ x₂ < y₂, Exponential x₁ y₁ → Exponential x₂ y₂ → x₂ ≤ x₁ by
    intro h₁ h₂
    suffices y₂ ≤ y₁ → x₂ ≤ x₁ by contrapose; simpa
    intro hy
    exact this x₁ h₁.lt y₂ hy x₂ h₂.lt h₁ h₂
  induction y₁ using ISigma0.order_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind y₁ IH =>
    intro x₁ _ y₂ hy x₂ _ h₁ h₂
    rcases zero_or_succ x₁ with (rfl | ⟨x₁, rfl⟩) <;> rcases zero_or_succ x₂ with (rfl | ⟨x₂, rfl⟩)
    · simp
    · rcases show y₁ = 1 from h₁.zero_uniq
      rcases le_one_iff_eq_zero_or_one.mp hy with (rfl | rfl)
      · have := h₂.range_pos; simp at this
      · exact False.elim <| not_lt.mpr h₂.succ_lt_s one_lt_two
    · simp
    · rcases exponential_succ.mp h₁ with ⟨y₁, rfl, h₁'⟩
      rcases exponential_succ.mp h₂ with ⟨y₂, rfl, h₂'⟩
      have : x₂ ≤ x₁ := IH y₁ (lt_mul_of_pos_of_one_lt_left h₁'.range_pos one_lt_two)
        x₁ h₁'.lt y₂ (le_of_mul_le_mul_left hy (by simp)) x₂ h₂'.lt h₁' h₂'
      simpa using this

lemma monotone_le {x₁ x₂ y₁ y₂ : V} (h₁ : Exponential x₁ y₁) (h₂ : Exponential x₂ y₂) :
    x₁ ≤ x₂ → y₁ ≤ y₂ := by
  rintro (rfl | h)
  · exact (h₁.uniq h₂).le
  · exact le_of_lt (monotone h₁ h₂ h)

lemma monotone_iff {x₁ x₂ y₁ y₂ : V} (h₁ : Exponential x₁ y₁) (h₂ : Exponential x₂ y₂) :
    x₁ < x₂ ↔ y₁ < y₂ := by
  constructor
  · exact monotone h₁ h₂
  · contrapose; simpa using monotone_le h₂ h₁

lemma monotone_le_iff {x₁ x₂ y₁ y₂ : V} (h₁ : Exponential x₁ y₁) (h₂ : Exponential x₂ y₂) :
    x₁ ≤ x₂ ↔ y₁ ≤ y₂ := by
  constructor
  · exact monotone_le h₁ h₂
  · contrapose; simpa using monotone h₂ h₁

lemma add_mul {x₁ x₂ y₁ y₂ : V} (h₁ : Exponential x₁ y₁) (h₂ : Exponential x₂ y₂) :
    Exponential (x₁ + x₂) (y₁ * y₂) := by
  wlog hy : y₁ ≥ y₂
  · simpa [add_comm, mul_comm] using this h₂ h₁ (le_of_not_ge hy)
  revert y₂
  suffices ∀ y₂ ≤ y₁, Exponential x₂ y₂ → Exponential (x₁ + x₂) (y₁ * y₂) by
    intro y₂ h₂ hy; exact this y₂ hy h₂
  induction x₂ using ISigma0.succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    intro y₂ _ h₂
    simpa [show y₂ = 1 from h₂.zero_uniq] using h₁
  case succ x₂ IH =>
    intro y₂ hy h₂
    rcases exponential_succ.mp h₂ with ⟨y₂, rfl, H₂⟩
    have : Exponential (x₁ + x₂) (y₁ * y₂) := IH y₂ (le_trans (by simp) hy) H₂
    simpa [←add_assoc, mul_left_comm y₁ 2 y₂] using this.succ

end Exponential

end ISigma0

section ISigma1

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace Exponential

/-- The exponential function is proved to be total in $\mathsf I Σ_1$. -/
lemma range_exists (x : V) : ∃ y, Exponential x y := by
  induction x using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => exact ⟨1, by simp⟩
  case succ x IH =>
    rcases IH with ⟨y, IH⟩
    exact ⟨2 * y, IH.succ⟩

lemma range_exists_unique (x : V) : ∃! y, Exponential x y := by
  rcases range_exists x with ⟨y, h⟩
  exact ExistsUnique.intro y h (by intro y' h'; exact h'.uniq h)

end Exponential

noncomputable instance : Exp V := ⟨fun a ↦ Classical.choose! (Exponential.range_exists_unique a)⟩

section exponential

lemma exponential_exp (a : V) : Exponential a (Exp.exp a) :=
  Classical.choose!_spec (Exponential.range_exists_unique a)

lemma exponential_graph {a b : V} : a = Exp.exp b ↔ Exponential b a :=
  Classical.choose!_eq_iff_right _

def _root_.FFL.FirstOrder.Arithmetic.expDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (exponentialDef.val ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))

instance exp_defined_deltaZero : 𝚺ᴬ₀-Function₁[V] Exp.exp via expDef := .mk fun v ↦ by
  simp [expDef, exponential_graph]

instance exp_definable_deltaZero : 𝚺ᴬ₀-Function₁ (Exp.exp : V → V) :=
  exp_defined_deltaZero.to_definable

lemma exp_of_exponential {a b : V} (h : Exponential a b) : Exp.exp a = b :=
  Eq.symm <| exponential_graph.mpr h

lemma exp_inj : Function.Injective (Exp.exp : V → V) := fun a _ H ↦
  (exponential_exp a).inj (exponential_graph.mp H)

@[simp] lemma exp_zero : Exp.exp (0 : V) = 1 := exp_of_exponential (by simp)

@[simp] lemma exp_one : Exp.exp (1 : V) = 2 := exp_of_exponential (by simp)

lemma exp_succ (a : V) : Exp.exp (a + 1) = 2 * Exp.exp a :=
  exp_of_exponential <| Exponential.exponential_succ_mul_two.mpr <| exponential_exp a

lemma exp_even (a : V) : Exp.exp (2 * a) = (Exp.exp a) ^ 2 :=
  exp_of_exponential <| Exponential.exponential_even_sq.mpr <| exponential_exp a

@[simp] lemma lt_exp (a : V) : a < Exp.exp a := (exponential_exp a).lt

@[simp] lemma exp_pos (a : V) : 0 < Exp.exp a := (exponential_exp a).range_pos

@[simp] lemma one_le_exp (a : V) : 1 ≤ Exp.exp a := pos_iff_one_le.mp (by simp)

@[simp] lemma exp_pow2 (a : V) : Pow2 (Exp.exp a) := (exponential_exp a).range_pow2

@[simp] lemma exp_monotone {a b : V} : Exp.exp a < Exp.exp b ↔ a < b :=
  Iff.symm <| Exponential.monotone_iff (exponential_exp a) (exponential_exp b)

@[simp] lemma exp_monotone_le {a b : V} : Exp.exp a ≤ Exp.exp b ↔ a ≤ b :=
  Iff.symm <| Exponential.monotone_le_iff (exponential_exp a) (exponential_exp b)

set_option backward.isDefEq.respectTransparency false in
lemma nat_cast_exp (n : ℕ) : (Exp.exp n : ℕ) = Exp.exp (n : V) := by
  induction n with
  | zero => simp
  | succ n ih => simp [exp_succ, ih]

end exponential

lemma exp_nat_eq_two_pow (n : ℕ) : Exp.exp n = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => grind [exp_succ]

end ISigma1

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential.Log (from Vendor/Foundation/FirstOrder/Arithmetic/Exponential/Log.lean) -/


section
/-!
# Logarithmic function
-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

section ISigma0

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

lemma log_exists_unique_pos {y : V} (hy : 0 < y) :
    ∃! x, x < y ∧ ∃ y' ≤ y, Exponential x y' ∧ y < 2 * y' := by
  have : ∃ x < y, ∃ y' ≤ y, Exponential x y' ∧ y < 2 * y' := by
    induction y using sigma0_polynomial_induction
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
    case zero => simp at hy
    case even y _ IH =>
      rcases (IH (by simpa using hy) : ∃ x < y, ∃ y' ≤ y, Exponential x y' ∧ y < 2 * y') with
        ⟨x, hxy, y', gey, H, lty⟩
      exact ⟨x + 1, lt_of_lt_of_le (by simp [hxy]) (succ_le_double_of_pos (pos_of_gt hxy)),
        2 * y', by simpa using gey, Exponential.exponential_succ_mul_two.mpr H, by simpa using lty⟩
    case odd y IH =>
      rcases (Arithmetic.zero_le y : 0 ≤ y) with (rfl | pos)
      · simp
      · rcases (IH pos : ∃ x < y, ∃ y' ≤ y, Exponential x y' ∧ y < 2 * y') with
          ⟨x, hxy, y', gey, H, lty⟩
        exact ⟨x + 1, by simpa using lt_of_lt_of_le hxy (by simp),
          2 * y', le_trans (by simpa using gey) le_self_add,
          Exponential.exponential_succ_mul_two.mpr H, two_mul_add_one_lt_two_mul_of_lt lty⟩
  rcases this with ⟨x, hx⟩
  exact ExistsUnique.intro x hx (fun x' ↦ by
    intro hx'
    by_contra A
    wlog lt : x < x'
    · exact this hy x' hx' x hx (Ne.symm A) (lt_of_le_of_ne (by simpa using lt) A)
    rcases hx with ⟨_, z, _, H, hyz⟩
    rcases hx' with ⟨_, z', hzy', H', _⟩
    have : z < z' := Exponential.monotone H H' lt
    have : y < y := calc
      y < 2 * z := hyz
      _ ≤ z'    := (Pow2.lt_iff_two_mul_le H.range_pow2 H'.range_pow2).mp this
      _ ≤ y     := hzy'
    simp at this)

lemma log_exists_unique (y : V) :
    ∃! x, (y = 0 → x = 0) ∧ (0 < y → x < y ∧ ∃ y' ≤ y, Exponential x y' ∧ y < 2 * y') := by
  by_cases hy : y = 0
  · rcases hy; simp
  · simp [hy, pos_iff_ne_zero.mpr hy, log_exists_unique_pos]

noncomputable def log (a : V) : V := Classical.choose! (log_exists_unique a)

@[simp] lemma log_zero : log (0 : V) = 0 :=
  (Classical.choose!_spec (log_exists_unique (0 : V))).1 rfl

lemma log_pos {y : V} (pos : 0 < y) : ∃ y' ≤ y, Exponential (log y) y' ∧ y < 2 * y' :=
  ((Classical.choose!_spec (log_exists_unique y)).2 pos).2

lemma log_lt_self_of_pos {y : V} (pos : 0 < y) : log y < y :=
  ((Classical.choose!_spec (log_exists_unique y)).2 pos).1

@[simp] lemma log_le_self (a : V) : log a ≤ a := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · exact le_of_lt <| log_lt_self_of_pos pos

lemma log_graph {x y : V} :
    x = log y ↔ (y = 0 → x = 0) ∧ (0 < y → x < y ∧ ∃ y' ≤ y, Exponential x y' ∧ y < 2 * y') :=
  Classical.choose!_eq_iff_right _

def _root_.FFL.FirstOrder.Arithmetic.logDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (exponentialDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 2), (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)])]))))))

instance log_defined : 𝚺ᴬ₀-Function₁[V] log via logDef := .mk fun v ↦ by simp [logDef, log_graph]

instance log_definable : 𝚺ᴬ₀-Function₁ (log : V → V) := log_defined.to_definable

instance : Bounded₁ (log : V → V) := ⟨#0, fun _ ↦ by simp⟩

lemma log_eq_of_pos {x y : V} (pos : 0 < y) {y'} (H : Exponential x y') (hy' : y' ≤ y)
    (hy : y < 2 * y') : log y = x :=
  (log_exists_unique_pos pos).unique ⟨log_lt_self_of_pos pos, log_pos pos⟩
    ⟨lt_of_lt_of_le H.lt hy', y', hy', H, hy⟩

@[simp] lemma log_one : log (1 : V) = 0 :=
  log_eq_of_pos (by simp) (y' := 1) (by simp) (by rfl) (by simp)

@[simp] lemma log_two : log (2 : V) = 1 :=
  log_eq_of_pos (by simp) (y' := 2) (by simp) (by rfl) (by simp)

lemma log_two_mul_of_pos {y : V} (pos : 0 < y) : log (2 * y) = log y + 1 := by
  rcases log_pos pos with ⟨y', hy', H, hy⟩
  exact log_eq_of_pos (by simpa using pos) (Exponential.exponential_succ_mul_two.mpr H)
    (by simpa using hy') (by simpa using hy)

lemma log_two_mul_add_one_of_pos {y : V} (pos : 0 < y) : log (2 * y + 1) = log y + 1 := by
  rcases log_pos pos with ⟨y', hy', H, hy⟩
  exact log_eq_of_pos (by simp) (Exponential.exponential_succ_mul_two.mpr H)
    (le_trans (by simpa using hy') le_self_add) (two_mul_add_one_lt_two_mul_of_lt hy)

lemma Exponential.log_eq_of_exp {x y : V} (H : Exponential x y) : log y = x :=
  log_eq_of_pos H.range_pos H (by { rfl }) (lt_mul_of_pos_of_one_lt_left H.range_pos one_lt_two)

lemma exponential_of_pow2 {p : V} (pp : Pow2 p) : Exponential (log p) p := by
  rcases log_pos pp.pos with ⟨q, hq, H, hp⟩
  suffices p = q by simpa [this] using H
  by_contra ne
  have : q < p := lt_of_le_of_ne hq (Ne.symm ne)
  have : 2 * q < 2 * q := calc
    2 * q ≤ p     := (Pow2.lt_iff_two_mul_le H.range_pow2 pp).mp this
    _     < 2 * q := hp
  simp at this

lemma log_mul_pow2_add_of_lt {a p b : V} (pos : 0 < a) (pp : Pow2 p) (hb : b < p) :
    log (a * p + b) = log a + log p := by
  rcases log_pos pos with ⟨a', ha', Ha, ha⟩
  rcases log_pos pp.pos with ⟨p', hp', Hp, hp⟩
  exact log_eq_of_pos (lt_of_lt_of_le (mul_pos pos pp.pos) le_self_add)
    (Exponential.add_mul Ha Hp) (le_trans (mul_le_mul' ha' hp') le_self_add) (by
      rcases Hp.uniq (exponential_of_pow2 pp)
      calc
        a * p + b < a * p + p    := by simp [hb]
        _         = (a + 1) * p  := by simp [add_mul]
        _         ≤ 2 * (a' * p) := by
          simpa [←mul_assoc] using mul_le_mul_right (lt_iff_succ_le.mp ha))

lemma log_mul_pow2 {a p : V} (pos : 0 < a) (pp : Pow2 p) : log (a * p) = log a + log p := by
  simpa using log_mul_pow2_add_of_lt pos pp pp.pos

lemma log_monotone {a b : V} (h : a ≤ b) : log a ≤ log b := by
  rcases Arithmetic.zero_le a with (rfl | posa)
  · simp
  rcases Arithmetic.zero_le b with (rfl | posb)
  · have := lt_of_lt_of_le posa h; simp_all
  rcases log_pos posa with ⟨a', ha', Ha, _⟩
  rcases log_pos posb with ⟨b', _, Hb, hb⟩
  by_contra lt
  have : b' < a' := (Exponential.monotone_iff Hb Ha).mp (by simpa using lt)
  have : b < b := calc
    b < 2 * b' := hb
    _ ≤ a'     := (Pow2.lt_iff_two_mul_le Hb.range_pow2 Ha.range_pow2).mp this
    _ ≤ a      := ha'
    _ ≤ b      := h
  simp_all

noncomputable def binaryLength (a : V) : V := if 0 < a then log a + 1 else 0

noncomputable scoped instance : Length V := ⟨binaryLength⟩

lemma length_eq_binaryLength (a : V) : ‖a‖ = if 0 < a then log a + 1 else 0 := rfl

@[simp] lemma length_zero : ‖(0 : V)‖ = 0 := by simp [length_eq_binaryLength]

lemma length_of_pos {a : V} (pos : 0 < a) : ‖a‖ = log a + 1 := by simp [length_eq_binaryLength, pos]

@[simp] lemma length_le (a : V) : ‖a‖ ≤ a := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · simp [pos, length_of_pos, ←lt_iff_succ_le, log_lt_self_of_pos]

lemma length_graph {i a : V} :
    i = ‖a‖ ↔ (0 < a → ∃ k ≤ a, k = log a ∧ i = k + 1) ∧ (a = 0 → i = 0) := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · simp [length_of_pos, pos, pos_iff_ne_zero.mp pos]

def _root_.FFL.FirstOrder.Arithmetic.lengthDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.numeral 0), (Semiterm.bvar 1)]) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (logDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)])])))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

instance length_defined : 𝚺ᴬ₀-Function₁[V] Length.length via lengthDef := .mk fun v ↦ by
  simp [lengthDef, length_graph]

instance length_definable : 𝚺ᴬ₀-Function₁ (‖·‖ : V → V) := length_defined.to_definable

instance : Bounded₁ (‖·‖ : V → V) := ⟨#0, fun _ ↦ by simp⟩

@[simp] lemma length_one : ‖(1 : V)‖ = 1 := by simp [length_eq_binaryLength]

lemma Exponential.length_eq {x y : V} (H : Exponential x y) : ‖y‖ = x + 1 := by
  simpa [length_of_pos H.range_pos] using H.log_eq_of_exp

lemma length_two_mul_of_pos {a : V} (pos : 0 < a) : ‖2 * a‖ = ‖a‖ + 1 := by
  simp [pos, length_of_pos, log_two_mul_of_pos]

lemma length_two_mul_add_one (a : V) : ‖2 * a + 1‖ = ‖a‖ + 1 := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · simp [pos, length_of_pos, log_two_mul_add_one_of_pos]

lemma length_mul_pow2_add_of_lt {a p b : V} (pos : 0 < a) (pp : Pow2 p) (hb : b < p) :
    ‖a * p + b‖ = ‖a‖ + log p := by
  simp [length_of_pos, pos, pp.pos, log_mul_pow2_add_of_lt pos pp hb,
    add_right_comm (log a) (log p) 1]

lemma length_mul_pow2 {a p : V} (pos : 0 < a) (pp : Pow2 p) : ‖a * p‖ = ‖a‖ + log p := by
  simp [length_of_pos, pos, pp.pos, log_mul_pow2 pos pp, add_right_comm (log a) (log p) 1]

lemma length_monotone {a b : V} (h : a ≤ b) : ‖a‖ ≤ ‖b‖ := by
  rcases Arithmetic.zero_le a with (rfl | posa)
  · simp
  · simpa [length_of_pos posa, length_of_pos (lt_of_lt_of_le posa h)]
    using log_monotone h

lemma pos_of_lt_length {a b : V} (h : a < ‖b‖) : 0 < b := by
  by_contra A; rcases (show b = 0 from by simpa using A); simp_all

@[simp] lemma length_pos_iff {a : V} : 0 < ‖a‖ ↔ 0 < a :=
  ⟨by intro h; by_contra A; rcases (show a = 0 from by simpa using A); simp_all,
   by intro h; exact pos_iff_one_le.mpr (by simpa using length_monotone (pos_iff_one_le.mp h))⟩

@[simp] lemma length_eq_zero_iff {a : V} : ‖a‖ = 0 ↔ a = 0 :=
  not_iff_not.mp (by simp [←pos_iff_ne_zero])

lemma le_log_of_lt_length {a b : V} (h : a < ‖b‖) : a ≤ log b := by
  have : 0 < b := pos_of_lt_length h
  exact le_iff_lt_succ.mpr (by simpa [length_of_pos this] using h)

lemma exponential_log_le_self {a b : V} (pos : 0 < a) (h : Exponential (log a) b) : b ≤ a := by
  rcases log_pos pos with ⟨_, _, H, _⟩; rcases H.uniq h
  assumption

lemma lt_exponential_log_self {a b : V} (h : Exponential (log a) b) : a < 2 * b := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp at h; simp [h]
  rcases log_pos pos with ⟨_, _, H, _⟩; rcases H.uniq h
  assumption

lemma lt_exp_len_self {a b : V} (h : Exponential ‖a‖ b) : a < b := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp at h; simp [h]
  have : Exponential (log a + 1) b := by simpa [length_of_pos pos] using h
  rcases Exponential.exponential_succ.mp this with ⟨b, rfl, H⟩
  exact lt_exponential_log_self H

lemma le_iff_le_log_of_exp {x y a : V} (H : Exponential x y) (pos : 0 < a) : y ≤ a ↔ x ≤ log a :=
  ⟨by rcases H.log_eq_of_exp; exact log_monotone,
   fun h ↦ by
    rcases log_pos pos with ⟨a', ha', Haa', _⟩; exact le_trans (Exponential.monotone_le H Haa' h)
      ha'⟩

lemma le_iff_lt_length_of_exp {x y a : V} (H : Exponential x y) : y ≤ a ↔ x < ‖a‖ := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simpa using pos_iff_ne_zero.mp H.range_pos
  simp [le_iff_le_log_of_exp H pos, length_of_pos pos, ←le_iff_lt_succ]

lemma Exponential.lt_iff_log_lt {x y a : V} (H : Exponential x y) (pos : 0 < a) :
    a < y ↔ log a < x :=
  not_iff_not.mp (by simpa using le_iff_le_log_of_exp H pos)

lemma Exponential.lt_iff_len_le {x y a : V} (H : Exponential x y) : a < y ↔ ‖a‖ ≤ x :=
  not_iff_not.mp (by simpa using le_iff_lt_length_of_exp H)

lemma Exponential.le_of_lt_length {x y a : V} (H : Exponential x y) : x < ‖a‖ → y ≤ a := fun h ↦
  (le_iff_lt_length_of_exp H).mpr h

lemma Exponential.le_log {x y : V} (H : Exponential x y) : x ≤ log y :=
  (le_iff_le_log_of_exp H H.range_pos).mp (by rfl)

lemma Exponential.lt_length {x y : V} (H : Exponential x y) : x < ‖y‖ :=
  (le_iff_lt_length_of_exp H).mp (by rfl)

lemma lt_exponential_length {a b : V} (h : Exponential ‖a‖ b) : a < b := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp at h; simp [h]
  have : Exponential (log a + 1) b := by simpa [length_of_pos pos] using h
  rcases Exponential.exponential_succ.mp this with ⟨b, rfl, H⟩
  exact lt_exponential_log_self H

lemma sq_len_le_three_mul (a : V) : ‖a‖ ^ 2 ≤ 3 * a := by
  induction a using sigma0_polynomial_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero => simp
  case even a pos IH =>
    calc
      ‖2 * a‖ ^ 2 = (‖a‖ + 1) ^ 2         := by rw [length_two_mul_of_pos pos]
      _           = ‖a‖ ^ 2 + 2 * ‖a‖ + 1 := by simp [sq, add_mul_self_eq]
      _           ≤ 3 * a + 2 * ‖a‖ + 1   := by simpa using IH
      _           ≤ 3 * a + 2 * a + 1     := by simp
      _           ≤ 3 * a + 2 * a + a     := by simp [←pos_iff_one_le, pos]
      _           = 3 * (2 * a)           := by
        simp_all only [←two_add_one_eq_three, two_mul, add_mul, add_assoc, one_mul]
  case odd a IH =>
    rcases Arithmetic.zero_le a with (rfl | pos)
    · simp [←two_add_one_eq_three]
    calc
      ‖2 * a + 1‖ ^ 2 = (‖a‖ + 1) ^ 2         := by rw [length_two_mul_add_one a]
      _               = ‖a‖ ^ 2 + 2 * ‖a‖ + 1 := by simp [sq, add_mul_self_eq]
      _               ≤ 3 * a + 2 * ‖a‖ + 1   := by simpa using IH
      _               ≤ 3 * a + 2 * a + 1     := by simp
      _               ≤ 3 * a + 2 * a + a     := by simp [←pos_iff_one_le, pos]
      _               = 3 * (2 * a)           := by
        simp_all only [←two_add_one_eq_three, two_mul, add_mul, add_assoc, one_mul]
      _               ≤ 3 * (2 * a + 1)       := by simp

lemma brange_exists_unique (a : V) : ∀ x < ‖a‖, ∃! y, Exponential x y := by
  suffices ∀ x < ‖a‖, ∃ y ≤ a, Exponential x y by
    intro x hx; rcases this x hx with ⟨_, _, H⟩
    exact ExistsUnique.intro _ H (fun y' H' ↦ H'.uniq H)
  intro x
  induction x using ISigma0.succ_induction
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    intro ha
    have : 0 < a := pos_of_lt_length ha
    exact ⟨1, pos_iff_one_le.mp this, by simp⟩
  case succ x IH =>
    intro hx
    rcases (IH (lt_of_le_of_lt (by simp) hx) : ∃ y ≤ a, Exponential x y) with ⟨y, hy, H⟩
    have : 0 < a := by by_contra A; rcases (show a = 0 from by simpa using A); simp_all
    have : 2 * y ≤ a := (le_iff_le_log_of_exp H.succ this).mpr (le_log_of_lt_length hx)
    exact ⟨2 * y, this, H.succ⟩

lemma bexp_exists_unique (a x : V) : ∃! y, (x < ‖a‖ → Exponential x y) ∧ (‖a‖ ≤ x → y = 0) := by
  by_cases hx : x < ‖a‖
  · simpa [hx, show ¬‖a‖ ≤ x from by simpa using hx, log_exists_unique_pos]
    using brange_exists_unique a x hx
  · simp [hx, show ‖a‖ ≤ x from by simpa using hx]

/-- `bexp a x = exp x` if `x < ‖a‖`; `= 0` otherwise. -/
noncomputable def bexp (a x : V) : V := Classical.choose! (bexp_exists_unique a x)

lemma exp_bexp_of_lt {a x : V} (h : x < ‖a‖) : Exponential x (bexp a x) :=
  (Classical.choose!_spec (bexp_exists_unique a x)).1 h

lemma bexp_eq_zero_of_le {a x : V} (h : ‖a‖ ≤ x) : bexp a x = 0 :=
  (Classical.choose!_spec (bexp_exists_unique a x)).2 h

@[simp] lemma bexp_zero (x : V) : bexp 0 x = 0 := bexp_eq_zero_of_le (by simp)

@[simp] lemma exp_bexp_of_lt_iff {a x : V} : Exponential x (bexp a x) ↔ x < ‖a‖ :=
  ⟨by intro h; by_contra A
      have : bexp a x = 0 := bexp_eq_zero_of_le (not_lt.mp A)
      simp [this] at h
      have := h.range_pos; simp_all,
   exp_bexp_of_lt⟩

@[simp] lemma bexp_le_self (a x : V) : bexp a x ≤ a := by
  rcases show x < ‖a‖ ∨ ‖a‖ ≤ x from lt_or_ge _ _ with (lt | le)
  · have : 0 < a := pos_of_lt_length lt
    exact (le_iff_le_log_of_exp (exp_bexp_of_lt lt) this).mpr (le_log_of_lt_length lt)
  · simp [bexp_eq_zero_of_le le]

lemma bexp_graph {y a x : V} :
    y = bexp a x ↔ ∃ l ≤ a, l = ‖a‖ ∧ (x < l → Exponential x y) ∧ (l ≤ x → y = 0) :=
  ⟨by rintro rfl; exact ⟨‖a‖, by simp, rfl, exp_bexp_of_lt, bexp_eq_zero_of_le⟩, by
    rintro ⟨_, _, rfl, hlt, hle⟩
    rcases show x < ‖a‖ ∨ ‖a‖ ≤ x from lt_or_ge _ _ with (lt | le)
    · exact (hlt lt).uniq (exp_bexp_of_lt lt)
    · rcases hle le; simp [bexp_eq_zero_of_le le]⟩

def _root_.FFL.FirstOrder.Arithmetic.bexpDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lengthDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 3), (Semiterm.bvar 0)]) (exponentialDef ⇜ ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LE.le ![(Semiterm.bvar 0), (Semiterm.bvar 3)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])))))

instance bexp_defined : 𝚺ᴬ₀-Function₂[V] bexp via bexpDef := .mk fun v ↦ by
  simp [bexpDef, bexp_graph]

instance bexp_definable : 𝚺ᴬ₀-Function₂[V] bexp := bexp_defined.to_definable

instance : Bounded₂ (bexp : V → V → V) := ⟨#0, fun _ ↦ by simp⟩

lemma bexp_monotone_iff {a i j : V} (hi : i < ‖a‖) (hj : j < ‖a‖) : bexp a i < bexp a j ↔ i < j :=
  Iff.symm <| Exponential.monotone_iff (by simp [hi]) (by simp [hj])

lemma bexp_monotone_le_iff {a i j : V} (hi : i < ‖a‖) (hj : j < ‖a‖) :
    bexp a i ≤ bexp a j ↔ i ≤ j :=
  Iff.symm <| Exponential.monotone_le_iff (by simp [hi]) (by simp [hj])

lemma bexp_eq_of_lt_length {i a a' : V} (ha : i < ‖a‖) (ha' : i < ‖a'‖) : bexp a i = bexp a' i := by
  have H : Exponential i (bexp a i) := by simp [ha]
  have H' : Exponential i (bexp a' i) := by simp [ha']
  exact H.uniq H'

@[simp] lemma bexp_pow2 {a x : V} (h : x < ‖a‖) : Pow2 (bexp a x) := (exp_bexp_of_lt h).range_pow2

@[simp] lemma lt_bexp {a x : V} (h : x < ‖a‖) : x < bexp a x := (exp_bexp_of_lt h).lt

@[simp] lemma bexp_pos {a x : V} (h : x < ‖a‖) : 0 < bexp a x := (exp_bexp_of_lt h).range_pos

lemma lt_bexp_len {a x : V} (h : ‖x‖ < ‖a‖) : x < bexp a ‖x‖ := lt_exp_len_self (exp_bexp_of_lt h)

lemma bexp_eq_of_exp {a x y : V} (h : x < ‖a‖) (H : Exponential x y) : bexp a x = y :=
  (exp_bexp_of_lt h).uniq H

lemma log_bexp {a x : V} (h : x < ‖a‖) : log (bexp a x) = x :=
  Exponential.log_eq_of_exp (exp_bexp_of_lt h)

lemma len_bexp {a x : V} (h : x < ‖a‖) : ‖bexp a x‖ = x + 1 := by
  rw [length_of_pos (bexp_pos h), log_bexp h]

@[simp] lemma bexp_zero_zero : bexp (0 : V) 0 = 0 := bexp_eq_zero_of_le (by simp)

@[simp] lemma bexp_pos_zero {a : V} (h : 0 < a) : bexp a 0 = 1 :=
  bexp_eq_of_exp (by simpa) (by simp)

lemma bexp_monotone {a₁ x₁ a₂ x₂ : V} (h₁ : x₁ < ‖a₁‖) (h₂ : x₂ < ‖a₂‖) :
  bexp a₁ x₁ < bexp a₂ x₂ ↔ x₁ < x₂ :=
  Iff.symm <| (exp_bexp_of_lt h₁).monotone_iff (exp_bexp_of_lt h₂)

lemma bexp_monotone_le {a₁ x₁ a₂ x₂ : V} (h₁ : x₁ < ‖a₁‖) (h₂ : x₂ < ‖a₂‖) :
  bexp a₁ x₁ ≤ bexp a₂ x₂ ↔ x₁ ≤ x₂ :=
  Iff.symm <| (exp_bexp_of_lt h₁).monotone_le_iff (exp_bexp_of_lt h₂)

lemma bexp_add {x₁ x₂ a : V} (h : x₁ + x₂ < ‖a‖) :
    bexp a (x₁ + x₂) = bexp a x₁ * bexp a x₂ :=
  (exp_bexp_of_lt h).uniq ((exp_bexp_of_lt (lt_of_le_of_lt le_self_add h)).add_mul
    (exp_bexp_of_lt (lt_of_le_of_lt le_add_self h)))

lemma bexp_two_mul {a a' x : V} (hx : 2 * x < ‖a‖) (hx' : x < ‖a'‖) :
    bexp a (2 * x) = (bexp a' x) ^ 2 :=
  bexp_eq_of_exp hx (exp_bexp_of_lt hx').bit_zero

lemma bexp_two_mul_succ {a i : V} : bexp (2 * a) (i + 1) = 2 * bexp a i := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  rcases show i ≥ ‖a‖ ∨ i < ‖a‖ from le_or_gt ‖a‖ i with (h | h)
  · simp [bexp_eq_zero_of_le, h, show ‖2 * a‖ ≤ i + 1 from by simp [length_two_mul_of_pos pos, h]]
  · exact bexp_eq_of_exp (by simp [length_two_mul_of_pos pos, h]) (exp_bexp_of_lt h).succ

lemma bexp_two_mul_add_one_succ {a i : V} : bexp (2 * a + 1) (i + 1) = 2 * bexp a i := by
  rcases show i ≥ ‖a‖ ∨ i < ‖a‖ from le_or_gt ‖a‖ i with (h | h)
  · simp [bexp_eq_zero_of_le, h, show ‖2 * a + 1‖ ≤ i + 1 from by simp [length_two_mul_add_one, h]]
  · exact bexp_eq_of_exp (by simp [length_two_mul_add_one, h]) (exp_bexp_of_lt h).succ

noncomputable def fbit (a i : V) : V := (a / bexp a i) % 2

@[simp] lemma fbit_lt_two (a i : V) : fbit a i < 2 := by simp [fbit]

@[simp] lemma fbit_le_one (a i : V) : fbit a i ≤ 1 := lt_two_iff_le_one.mp (by simp [fbit])

lemma fbit_eq_one_iff {a i : V} : fbit a i = 1 ↔ LenBit (bexp a i) a := by
  simp [fbit, LenBit.iff_rem]

lemma fbit_eq_zero_iff {a i : V} : fbit a i = 0 ↔ ¬LenBit (bexp a i) a := by
  simp [fbit, LenBit.iff_rem]

lemma fbit_eq_zero_of_le {a i : V} (hi : ‖a‖ ≤ i) : fbit a i = 0 := by
  simp [fbit, bexp_eq_zero_of_le hi]

def _root_.FFL.FirstOrder.Arithmetic.fbitDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (bexpDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (divDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (remDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.numeral 2) :> (![])))))))))

instance fbit_defined : 𝚺ᴬ₀-Function₂[V] fbit via fbitDef := .mk fun v ↦ by simp [fbitDef, fbit]

instance fbit_definable : 𝚺ᴬ₀-Function₂[V] fbit := fbit_defined.to_definable

instance : Bounded₂ (fbit : V → V → V) := ⟨(Semiterm.numeral 1), fun _ ↦ by simp⟩

@[simp] lemma fbit_zero (i : V) : fbit 0 i = 0 := by simp [fbit]

@[simp] lemma fbit_mul_two_mul (a i : V) : fbit (2 * a) (i + 1) = fbit a i := by
  simp [fbit, bexp_two_mul_succ, div_cancel_left]

@[simp] lemma fbit_mul_two_add_one_mul (a i : V) : fbit (2 * a + 1) (i + 1) = fbit a i := by
  simp [fbit, bexp_two_mul_add_one_succ, Arithmetic.div_mul]

@[simp] lemma fbit_two_mul_zero_eq_zero (a : V) : fbit (2 * a) 0 = 0 := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp
  · have : bexp (2 * a) 0 = 1 := bexp_eq_of_exp (by simp [pos]) (by simp)
    simp [fbit, this]

@[simp] lemma fbit_two_mul_add_one_zero_eq_one (a : V) : fbit (2 * a + 1) 0 = 1 := by simp [fbit]

end ISigma0

section ISigma1

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] lemma log_exponential (a : V) : log (Exp.exp a) = a := (exponential_exp a).log_eq_of_exp

lemma exp_log_le_self {a : V} (pos : 0 < a) : Exp.exp (log a) ≤ a := by
  rcases log_pos pos with ⟨_, _, H, _⟩
  rcases H.uniq (exponential_exp (log a))
  assumption

lemma lt_two_mul_exponential_log {a : V} (pos : 0 < a) : a < 2 * Exp.exp (log a) := by
  rcases log_pos pos with ⟨_, _, H, _⟩
  rcases H.uniq (exponential_exp (log a))
  assumption

@[simp] lemma length_exponential (a : V) : ‖Exp.exp a‖ = a + 1 := by
  simp [length_of_pos (exp_pos a)]

lemma exp_add (a b : V) : Exp.exp (a + b) = Exp.exp a * Exp.exp b :=
  exp_of_exponential (Exponential.add_mul (exponential_exp a) (exponential_exp b))

lemma log_mul_exp_add_of_lt {a b : V} (pos : 0 < a) (i : V) (hb : b < Exp.exp i) :
    log (a * Exp.exp i + b) = log a + i := by
  simp [log_mul_pow2_add_of_lt pos (exp_pow2 i) hb]

lemma log_mul_exp {a : V} (pos : 0 < a) (i : V) : log (a * Exp.exp i) = log a + i := by
  simp [log_mul_pow2 pos (exp_pow2 i)]

lemma length_mul_exp_add_of_lt {a b : V} (pos : 0 < a) (i : V) (hb : b < Exp.exp i) :
    ‖a * Exp.exp i + b‖ = ‖a‖ + i := by
  simp [length_mul_pow2_add_of_lt pos (exp_pow2 i) hb]

lemma length_mul_exp {a : V} (pos : 0 < a) (i : V) : ‖a * Exp.exp i‖ = ‖a‖ + i := by
  simp [length_mul_pow2 pos (exp_pow2 i)]

lemma exp_le_iff_le_log {i a : V} (pos : 0 < a) : Exp.exp i ≤ a ↔ i ≤ log a :=
  ⟨by intro h; simpa using log_monotone h,
    fun h ↦ le_trans (exp_monotone_le.mpr h) (exp_log_le_self pos)⟩

end ISigma1

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential.Bit (from Vendor/Foundation/FirstOrder/Arithmetic/Exponential/Bit.lean) -/


/-!
# $\mathrm{Bit}$ predicate
-/

section

set_option autoImplicit true

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V]

section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section model

def Bit (i a : V) : Prop := LenBit (Exp.exp i) a

/-- Support for `∈` notation over a model of arithmetic, implemented by binary encoding. -/
instance : Membership V V := ⟨fun a i ↦ Bit i a⟩

def _root_.FFL.FirstOrder.Arithmetic.bitDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (expDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (lenbitDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![]))))))

set_option linter.flexible false in
instance bit_defined : 𝚺ᴬ₀-Relation[V] (· ∈ ·) via bitDef := .mk fun v ↦ by
  simp [bitDef]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by simp [h.le], h⟩

instance mem_definable : 𝚺ᴬ₀-Relation[V] (· ∈ ·) := bit_defined.to_definable

instance mem_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation[V] (· ∈ ·) := mem_definable.of_zero

instance mem_definable'' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation[V] Membership.mem := by
  simpa using (mem_definable' ℌ).retraction ![1, 0]

lemma mem_absolute (i a : ℕ) : i ∈ a ↔ (i : V) ∈ (a : V) := by
  simpa using Defined.sigmaZero_absolute V bit_defined bit_defined ![i, a]

lemma mem_iff_bit {i a : V} : i ∈ a ↔ Bit i a := iff_of_eq rfl

lemma exp_le_of_mem {i a : V} (h : i ∈ a) : Exp.exp i ≤ a := LenBit.le h

lemma lt_of_mem {i a : V} (h : i ∈ a) : i < a := lt_of_lt_of_le (lt_exp i) (exp_le_of_mem h)

lemma not_mem_of_lt_exp {i a : V} (h : a < Exp.exp i) : i ∉ a := fun H ↦ by
  have := lt_of_le_of_lt (exp_le_of_mem H) h; simp at this

@[aesop 10 (rule_sets := [Definability]) safe] lemma _root_.FFL.FirstOrder.Bounding.HierarchySymbol.Definable.arithmetic_ball_mem
    (Γ m) {P : (Fin k → V) → V → Prop}
    {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f) (h : Γᴬ_[m + 1].Definable (fun w ↦ P (w ·.succ) (w 0))) :
    Γᴬ_[m + 1].Definable (fun v ↦ ∀ x ∈ f v, P v x) := by
  have : Γᴬ_[m + 1].Definable (fun v ↦ ∀ x < f v, x ∈ f v → P v x) :=
    .arithmetic_ball_lt hf
      (.imp (Bounding.HierarchySymbol.Definable.comp₂ (P := (· ∈ ·)) (.var 0)
        (hf.retraction Fin.succ)) h)
  exact this.of_iff <| by intro v; exact ⟨fun h x _ hxv ↦ h x hxv,
    fun h x hx ↦ h x (lt_of_mem hx) hx⟩

@[aesop 10 (rule_sets := [Definability]) safe] lemma _root_.FFL.FirstOrder.Bounding.HierarchySymbol.Definable.arithmetic_bexs_mem
    (Γ m) {P : (Fin k → V) → V → Prop}
    {f : (Fin k → V) → V}
    (hf : 𝚺ᴬ_[m + 1].DefinableFunction f) (h : Γᴬ_[m + 1].Definable (fun w ↦ P (w ·.succ) (w 0))) :
    Γᴬ_[m + 1].Definable (fun v ↦ ∃ x ∈ f v, P v x) := by
  have : Γᴬ_[m + 1].Definable (fun v ↦ ∃ x < f v, x ∈ f v ∧ P v x) :=
    .arithmetic_bexs_lt hf
      (.and (Bounding.HierarchySymbol.Definable.comp₂ (P := (· ∈ ·)) (.var 0)
        (hf.retraction _)) h)
  exact this.of_iff <| by
    intro v; exact ⟨by rintro ⟨x, hx, hxv⟩; exact ⟨x, lt_of_mem hx, hx, hxv⟩,
      by rintro ⟨x, _, hx, hvx⟩; exact ⟨x, hx, hvx⟩⟩

end model

section mem

variable {ξ : Type*} {n}

instance : Semiformula.Operator.Mem ℒₒᵣ := ⟨⟨bitDef.val⟩⟩

lemma operator_mem_def : Semiformula.Operator.Mem.mem.sentence = bitDef.val := by
  simp [Semiformula.Operator.Mem.mem]

def ballIn (t : ArithmeticSemiterm ξ n) (p : ArithmeticSemiformula ξ (n + 1)) :
    ArithmeticSemiformula ξ n := (Semiformula.ballLT (t) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), ((Rew.bShift t))]) (p ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 1))))))

def bexsIn (t : ArithmeticSemiterm ξ n) (p : ArithmeticSemiformula ξ (n + 1)) :
    ArithmeticSemiformula ξ n := (Semiformula.bexsLT (t) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), ((Rew.bShift t))]) (p ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 1))))))

@[simp] lemma _root_.FFL.FirstOrder.Bounding.Hierarchy.arithmetic_bit
    {t u : ArithmeticSemiterm μ n} :
    ℬ[<, ℒₒᵣ].Hierarchy Γ s (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(t), (u)]) := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two, operator_mem_def]

@[simp] lemma _root_.FFL.FirstOrder.Bounding.Hierarchy.arithmetic_ballIn_iff {Γ m}
    (t : ArithmeticSemiterm ξ n)
    (p : ArithmeticSemiformula ξ (n + 1)) :
    ℬ[<, ℒₒᵣ].Hierarchy Γ m (ballIn t p) ↔ ℬ[<, ℒₒᵣ].Hierarchy Γ m p := by
  simp only [Arithmetic.ballIn]
  simp [Semiformula.Operator.operator, operator_mem_def]

@[simp] lemma _root_.FFL.FirstOrder.Bounding.Hierarchy.arithmetic_bexsIn_iff {Γ m}
    (t : ArithmeticSemiterm ξ n)
    (p : ArithmeticSemiformula ξ (n + 1)) :
    ℬ[<, ℒₒᵣ].Hierarchy Γ m (bexsIn t p) ↔ ℬ[<, ℒₒᵣ].Hierarchy Γ m p := by
  simp only [Arithmetic.bexsIn]
  simp [Semiformula.Operator.operator, operator_mem_def]

def memRel : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 3) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)])))

def memRel₃ : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 3)]), (Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 4) :> (![]))))) (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.bvar 0)]), (Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> ((Semiterm.bvar 1) :> (![]))))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 2)])))))

/-- The relation `(pair (x) (y)) ∈ R` in arithmetic, implemented by binary coding, as an operator. -/
def memRelOpr : Semiformula.Operator ℒₒᵣ 3 := ⟨memRel.val⟩

def memRel₃Opr : Semiformula.Operator ℒₒᵣ 4 := ⟨memRel₃.val⟩

section notations

open Lean PrettyPrinter Delaborator

@[simp] lemma _root_.FFL.FirstOrder.Bounding.Hierarchy.arithmetic_memRel
    {t₁ t₂ u : ArithmeticSemiterm μ n} :
    ℬ[<, ℒₒᵣ].Hierarchy Γ s (memRelOpr.operator ![(u), (t₁), (t₂)]) := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two, memRelOpr]

@[simp] lemma _root_.FFL.FirstOrder.Bounding.Hierarchy.arithmetic_memRel₃
    {t₁ t₂ t₃ u : ArithmeticSemiterm μ n} :
    ℬ[<, ℒₒᵣ].Hierarchy Γ s (memRel₃Opr.operator ![(u), (t₁), (t₂), (t₃)]) := by
  simp [Semiformula.Operator.operator, Matrix.fun_eq_vec_two, memRel₃Opr]

end notations

end mem

section model

scoped instance : Tarski.Structure.Mem ℒₒᵣ V :=
  ⟨by intro a b; simp [Semiformula.Operator.val, operator_mem_def]⟩

@[simp] lemma eval_ballIn {t : ArithmeticSemiterm ξ n} {φ : ArithmeticSemiformula ξ (n + 1)}
    {bv : Fin n → V} {fv : ξ → V} :
    (ballIn t φ).Eval (M := V) bv fv ↔ ∀ x ∈ t.val bv fv, φ.Eval (x :> bv) fv := by
  suffices
    (∀ x < t.val bv fv, x ∈ t.val bv fv → φ.Eval (x :> bv) fv) ↔
    ∀ x ∈ t.val bv fv, φ.Eval (x :> bv) fv by simpa [ballIn]
  constructor
  · intro h x hx; exact h x (lt_of_mem hx) hx
  · intro h x _ hx; exact h x hx

@[simp] lemma eval_bexsIn {t : ArithmeticSemiterm ξ n} {φ : ArithmeticSemiformula ξ (n + 1)}
    {bv : Fin n → V} {fv : ξ → V} :
    (bexsIn t φ).Eval (M := V) bv fv ↔ ∃ x ∈ t.val bv fv, φ.Eval (x :> bv) fv := by
  suffices
    (∃ x < t.val bv fv, x ∈ t.val bv fv ∧ φ.Eval (x :> bv) fv) ↔
    ∃ x ∈ t.val bv fv, φ.Eval (x :> bv) fv by simpa [bexsIn]
  constructor
  · rintro ⟨x, _, hx, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, lt_of_mem hx, hx, h⟩

instance memRel_defined : 𝚺ᴬ₀-Relation₃ (fun r x y : V ↦ (pair (x) (y)) ∈ r) via memRel :=
  .mk fun v ↦ by simp [memRel]

instance memRel₃_defined : 𝚺ᴬ₀-Relation₄ (fun r x y z : V ↦ (pair (x) ((pair (y) (z)))) ∈ r) via memRel₃ :=
  .mk fun v ↦ by simp [memRel₃]

@[simp] lemma eval_memRel {x y r : V} :
    memRelOpr.val ![r, x, y] ↔ (pair (x) (y)) ∈ r := by
  unfold Semiformula.Operator.val
  simp [memRelOpr]

@[simp] lemma eval_memRel₃ {x y z r : V} :
    memRel₃Opr.val ![r, x, y, z] ↔ (pair (x) ((pair (y) (z)))) ∈ r := by
  unfold Semiformula.Operator.val
  simp [memRel₃Opr]

end model

section model

lemma mem_iff_mul_exp_add_exp_add {i a : V} :
    i ∈ a ↔ ∃ k, ∃ r < Exp.exp i, a = k * Exp.exp (i + 1) + Exp.exp i + r := by
  simpa [mem_iff_bit, exp_succ] using! lenbit_iff_add_mul (exp_pow2 i) (a := a)

lemma not_mem_iff_mul_exp_add {i a : V} :
    i ∉ a ↔ ∃ k, ∃ r < Exp.exp i, a = k * Exp.exp (i + 1) + r := by
  simpa [mem_iff_bit, exp_succ] using! not_lenbit_iff_add_mul (exp_pow2 i) (a := a)

section empty

scoped instance : EmptyCollection V := ⟨0⟩

omit [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
lemma emptyset_def : (∅ : V) = 0 := rfl

@[simp] lemma not_mem_empty (i : V) : i ∉ (∅ : V) := by simp [emptyset_def, mem_iff_bit, Bit]

@[simp] lemma not_mem_zero (i : V) : i ∉ (0 : V) := by simp [mem_iff_bit, Bit]

end empty

section singleton

noncomputable scoped instance : Singleton V V := ⟨fun a ↦ Exp.exp a⟩

lemma singleton_def (a : V) : {a} = Exp.exp a := rfl

@[simp] lemma singleton_injective (a b : V) : ({a} : V) = {b} ↔ a = b := by
  constructor
  · intro h
    simpa [singleton_def] using congr_arg log h
  · rintro rfl; rfl

end singleton

section insert

open Classical in
noncomputable def bitInsert (i a : V) : V := if i ∈ a then a else a + Exp.exp i

open Classical in
noncomputable def bitRemove (i a : V) : V := if i ∈ a then a - Exp.exp i else a

noncomputable scoped instance : Insert V V := ⟨bitInsert⟩

lemma insert_eq {i a : V} : insert i a = bitInsert i a := rfl

lemma singleton_eq_insert (i : V) : ({i} : V) = insert i ∅ := by
  simp [singleton_def, insert, bitInsert, emptyset_def]

instance : LawfulSingleton V V where
  insert_empty_eq := fun x ↦ Eq.symm <| singleton_eq_insert x

@[simp] lemma mem_bitInsert_iff {i j a : V} :
    i ∈ insert j a ↔ i = j ∨ i ∈ a := by
  by_cases h : j ∈ a <;> simp [h, insert_eq, bitInsert]
  · by_cases e : i = j <;> simp [h, e]
  · simpa [exp_inj.eq_iff] using!
      lenbit_add_pow2_iff_of_not_lenbit (exp_pow2 i) (exp_pow2 j) h

@[simp] lemma mem_bitRemove_iff {i j a : V} :
    i ∈ bitRemove j a ↔ i ≠ j ∧ i ∈ a := by
  by_cases h : j ∈ a
  · simpa [h, bitRemove, exp_inj.eq_iff] using!
      lenbit_sub_pow2_iff_of_lenbit (exp_pow2 i) (exp_pow2 j) h
  · simp only [bitRemove, h, ↓reduceIte, ne_eq, iff_and_self]
    rintro _ rfl; contradiction

@[simp] lemma not_mem_bitRemove_self (i a : V) : i ∉ bitRemove i a := by simp

lemma insert_graph (b i a : V) :
    b = insert i a ↔ (i ∈ a ∧ b = a) ∨ (i ∉ a ∧ ∃ e ≤ b, e = Exp.exp i ∧ b = a + e) :=
  ⟨by rintro rfl; by_cases hi : i ∈ a <;> simp [hi, insert, bitInsert],
   by by_cases hi : i ∈ a <;> simp only [hi, true_and, not_true_eq_false, false_and,
        or_false, insert, bitInsert, ↓reduceIte, imp_self,
        not_false_eq_true, true_and, false_or, forall_exists_index, and_imp]
      rintro x _ rfl rfl; rfl ⟩

def _root_.FFL.FirstOrder.Arithmetic.insertDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (@HVee.hVee _ _ _ Vee.instHVee (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 1), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 2)])) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HTilde.hTilde _ _ Tilde.instHTilde (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 1), (Semiterm.bvar 2)])) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (expDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 3), (Semiterm.bvar 0)])])))))

instance insert_defined : 𝚺ᴬ₀-Function₂[V] insert via insertDef :=
  .mk fun v ↦ by simp [insertDef, insert_graph]

instance insert_definable : 𝚺ᴬ₀-Function₂[V] insert := insert_defined.to_definable

instance insert_definable' (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₂[V] insert := insert_definable.of_zero

open Classical in
lemma insert_le_of_le_of_le {i j a b : V} (hij : i ≤ j) (hab : a ≤ b) :
    insert i a ≤ b + Exp.exp j := by
  suffices (if i ∈ a then a else a + Exp.exp i) ≤ b + Exp.exp j by simpa [insert, bitInsert]
  by_cases hi : i ∈ a
  · simpa [hi] using le_trans hab (by simp)
  · simpa [hi] using add_le_add hab (exp_monotone_le.mpr hij)

lemma insert_absolute (x s : ℕ) :
    ((insert x s : ℕ) : V) = insert (x : V) (s : V) := by
  have := DefinedFunction.sigmaZero_absolute_func V (k := 2) (f := fun v ↦ insert (v 0) (v 1))
      (f' := fun v ↦ insert (v 0) (v 1))
      (φ := insertDef) insert_defined insert_defined ![x, s]
  simpa using this

end insert

lemma one_eq_singleton : (1 : V) = {∅} := by
  simp [singleton_eq_insert, insert, bitInsert, emptyset_def]

@[simp] lemma mem_singleton_iff {i j : V} :
    i ∈ ({j} : V) ↔ i = j := by simp [singleton_eq_insert, -insert_empty_eq]

lemma bitRemove_lt_of_mem {i a : V} (h : i ∈ a) : bitRemove i a < a := by
  simp [h, bitRemove, tsub_lt_iff_left (exp_le_of_mem h)]

lemma pos_of_nonempty {i a : V} (h : i ∈ a) : 0 < a := by
  by_contra A
  rcases show a = 0 by simpa using A
  simp_all

@[simp] lemma mem_insert (i a : V) : i ∈ insert i a := by simp

lemma insert_eq_self_of_mem {i a : V} (h : i ∈ a) : insert i a = a := by
  simp [insert_eq, bitInsert, h]

lemma log_mem_of_pos {a : V} (h : 0 < a) : log a ∈ a :=
  mem_iff_mul_exp_add_exp_add.mpr
    ⟨0, a - Exp.exp (log a),
      (tsub_lt_iff_left (exp_log_le_self h)).mpr
        (by rw [←two_mul]; exact lt_two_mul_exponential_log h),
      by simpa using Eq.symm <| add_tsub_self_of_le (exp_log_le_self h)⟩

lemma le_log_of_mem {i a : V} (h : i ∈ a) : i ≤ log a :=
  (exp_le_iff_le_log (pos_of_nonempty h)).mp (exp_le_of_mem h)

lemma succ_mem_iff_mem_div_two {i a : V} : i + 1 ∈ a ↔ i ∈ a / 2 := by
  simp [mem_iff_bit, Bit, LenBit.iff_rem, exp_succ, Arithmetic.div_mul]

lemma lt_length_of_mem {i a : V} (h : i ∈ a) : i < ‖a‖ := by
  simpa [length_of_pos (pos_of_nonempty h), ←le_iff_lt_succ] using le_log_of_mem h

lemma lt_exp_iff {a i : V} : a < Exp.exp i ↔ ∀ j ∈ a, j < i :=
  ⟨fun h j hj ↦ exp_monotone.mp <| lt_of_le_of_lt (exp_le_of_mem hj) h,
   by suffices Exp.exp i ≤ a → ∃ x ∈ a, i ≤ x by contrapose; simpa
      intro h
      have pos : 0 < a := lt_of_lt_of_le (by simp) h
      exact ⟨log a, log_mem_of_pos pos, (exp_le_iff_le_log pos).mp h⟩⟩

instance : HasSubset V := ⟨fun a b ↦ ∀ ⦃i⦄, i ∈ a → i ∈ b⟩

def _root_.FFL.FirstOrder.Arithmetic.bitSubsetDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (Semiformula.ballLT (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 2)])))

instance bitSubset_defined : 𝚺ᴬ₀-Relation[V] Subset via bitSubsetDef := .mk fun v ↦ by
  simpa [bitSubsetDef]
    using ⟨by intro h x hx; exact h x (lt_of_mem hx) hx, by intro h x _ hx; exact h hx⟩

instance bitSubset_definable : 𝚺ᴬ₀-Relation[V] Subset := bitSubset_defined.to_definable₀

@[simp, aesop 10 (rule_sets := [Definability]) safe] instance bitSubset_definable'
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation[V] Subset := bitSubset_defined.to_definable₀

lemma subset_iff {a b : V} : a ⊆ b ↔ (∀ x ∈ a, x ∈ b) := by simp [HasSubset.Subset]

@[refl, simp] lemma subset_refl (a : V) : a ⊆ a := by intro x; simp

@[trans] lemma subset_trans {a b c : V} (hab : a ⊆ b) (hbc : b ⊆ c) : a ⊆ c := by
  intro x hx; exact hbc (hab hx)

lemma mem_exp_add_succ_sub_one (i j : V) : i ∈ Exp.exp (i + j + 1) - 1 := by
  have : Exp.exp (i + j + 1) - 1 =
      (Exp.exp j - 1) * Exp.exp (i + 1) + Exp.exp i + (Exp.exp i - 1) := calc
    Exp.exp (i + j + 1) - 1 = Exp.exp j * Exp.exp (i + 1) - 1 := by
      simp [exp_add, ←mul_assoc, mul_comm]
    _ = Exp.exp j * Exp.exp (i + 1) - Exp.exp (i + 1) + Exp.exp (i + 1) - 1 := by
      rw [sub_add_self_of_le]; exact le_mul_of_pos_left (exp_pos j)
    _ = (Exp.exp j - 1) * Exp.exp (i + 1) + Exp.exp (i + 1) - 1 := by simp [sub_mul]
    _ = (Exp.exp j - 1) * Exp.exp (i + 1) + (Exp.exp i + Exp.exp i) - 1 := by
      simp [←two_mul, ←exp_succ i]
    _ = (Exp.exp j - 1) * Exp.exp (i + 1) + (Exp.exp i + Exp.exp i - 1) := by
      rw [add_tsub_assoc_of_le]; simp [←two_mul, ←pos_iff_one_le]
    _ = (Exp.exp j - 1) * Exp.exp (i + 1) + Exp.exp i + (Exp.exp i - 1) := by
      simp [add_assoc, add_tsub_assoc_of_le]
  exact mem_iff_mul_exp_add_exp_add.mpr
    ⟨Exp.exp j - 1, Exp.exp i - 1, (tsub_lt_iff_left (by simp)).mpr <| by simp, this⟩

/-- under a = {0, 1, 2, ..., a - 1} -/
noncomputable def under (a : V) : V := Exp.exp a - 1

@[simp] lemma le_under (a : V) : a ≤ under a :=
  le_iff_lt_succ.mpr (by
    simp [under, show Exp.exp a - 1 + 1 = Exp.exp a from sub_add_self_of_le (by simp)])

@[simp] lemma mem_under_iff {i j : V} : i ∈ under j ↔ i < j := by
  constructor
  · intro h
    have : Exp.exp i < Exp.exp j := calc
      Exp.exp i ≤ Exp.exp j - 1 := exp_le_of_mem h
      _     < Exp.exp j     := pred_lt_self_of_pos (exp_pos j)
    exact exp_monotone.mp this
  · intro lt
    have := lt_iff_succ_le.mp lt
    let k := j - (i + 1)
    have : j = i + k + 1 := calc
      j = i + (j - i)         := by rw [add_tsub_self_of_le (le_of_lt lt)]
      _ = i + (j - i - 1 + 1) := by
        rw [sub_add_self_of_le <| le_tsub_of_add_le_left <| lt_iff_succ_le.mp lt]
      _ = i + k + 1           := by simp [add_assoc, ←Arithmetic.sub_sub, k]
    rw [this]; exact mem_exp_add_succ_sub_one i k

@[simp] lemma not_mem_under_self (i : V) : i ∉ under i := by simp

private lemma under_graph (x y : V) : y = under x ↔ y + 1 = Exp.exp x := by
  constructor
  · rintro rfl; simp [under, sub_add_self_of_le]
  · intro h
    have := congr_arg (· - 1) h
    simpa [under] using this

def _root_.FFL.FirstOrder.Arithmetic.underDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (expDef.val ⇜ ((Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.numeral 1)]) :> ((Semiterm.bvar 1) :> (![]))))

instance under_defined : 𝚺ᴬ₀-Function₁[V] under via underDef :=
  .mk fun v ↦ by simp [underDef, under_graph]

instance under_definable : 𝚺ᴬ₀-Function₁[V] under := under_defined.to_definable

instance under_definable' (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₁[V] under := under_definable.of_zero

lemma eq_zero_of_subset_zero {a : V} : a ⊆ 0 → a = 0 := by
  intro h; by_contra A
  have : log a ∈ (0 : V) := h (log_mem_of_pos (pos_iff_ne_zero.mpr A))
  simp_all

lemma subset_div_two {a b : V} : a ⊆ b → a / 2 ⊆ b / 2 := by
  intro ss i hi
  have : i + 1 ∈ a := succ_mem_iff_mem_div_two.mpr hi
  exact succ_mem_iff_mem_div_two.mp <| ss this

lemma zero_mem_iff {a : V} : 0 ∉ a ↔ 2 ∣ a := by simp [mem_iff_bit, Bit, LenBit]

@[simp] lemma zero_not_mem (a : V) : 0 ∉ 2 * a := by simp [mem_iff_bit, Bit, LenBit]

@[simp] lemma zero_mem_double_add_one (a : V) : 0 ∈ 2 * a + 1 := by
  simp [mem_iff_bit, Bit, LenBit, ←mod_eq_zero_iff_dvd]

@[simp] lemma succ_mem_two_mul_iff {i a : V} : i + 1 ∈ 2 * a ↔ i ∈ a := by
  simp [mem_iff_bit, Bit, LenBit, exp_succ, div_cancel_left]

@[simp] lemma succ_mem_two_mul_succ_iff {i a : V} : i + 1 ∈ 2 * a + 1 ↔ i ∈ a := by
  simp [mem_iff_bit, Bit, LenBit, exp_succ, Arithmetic.div_mul]

lemma le_of_subset {a b : V} (h : a ⊆ b) : a ≤ b := by
  induction b using pi1_polynomial_induction generalizing a
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    simp [eq_zero_of_subset_zero h]
  case even b _ IH =>
    have IH : a / 2 ≤ b := IH (by simpa using subset_div_two h)
    have : 2 * (a / 2) = a :=
      mul_div_self_of_dvd.mpr (zero_mem_iff.mp <| by intro ha; have : 0 ∈ 2 * b := h ha; simp_all)
    simpa [this] using mul_le_mul_left (a := 2) IH
  case odd b IH =>
    have IH : a / 2 ≤ b := IH (by simpa [div_mul_add' b 2 one_lt_two] using subset_div_two h)
    exact le_trans (le_two_mul_div_two_add_one a) (by simpa using IH)

lemma mem_ext {a b : V} (h : ∀ i, i ∈ a ↔ i ∈ b) : a = b :=
  le_antisymm (le_of_subset fun i hi ↦ (h i).mp hi) (le_of_subset fun i hi ↦ (h i).mpr hi)

lemma mem_ext_iff {a b : V} : a = b ↔ ∀ i, i ∈ a ↔ i ∈ b := ⟨by rintro rfl; simp, mem_ext⟩

lemma pos_iff_nonempty {s : V} : 0 < s ↔ s ≠ ∅ := pos_iff_ne_zero

lemma nonempty_of_pos {a : V} (h : 0 < a) : ∃ i, i ∈ a := by
  by_contra A
  have : a = 0 := mem_ext (by simpa using A)
  simp [this] at h

lemma eq_empty_or_nonempty (a : V) : a = ∅ ∨ ∃ i, i ∈ a := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp [emptyset_def]
  · right; exact nonempty_of_pos pos

lemma nonempty_iff {s : V} : s ≠ ∅ ↔ ∃ x, x ∈ s := by
  rcases eq_empty_or_nonempty s with ⟨rfl, hy⟩
  · simp
  · simpa [show s ≠ ∅ from by rintro rfl; simp_all]

lemma isempty_iff {s : V} : s = ∅ ↔ ∀ x, x ∉ s := by
  simpa using not_iff_not.mpr (nonempty_iff (s := s))

@[simp] lemma empty_subset (s : V) : ∅ ⊆ s := by intro x; simp

lemma lt_of_lt_log {a b : V} (pos : 0 < b) (h : ∀ i ∈ a, i < log b) : a < b := by
  rcases Arithmetic.zero_le a with (rfl | apos)
  · exact pos
  by_contra A
  exact not_lt_of_ge (log_monotone <| show b ≤ a by simpa using A) (h (log a) (log_mem_of_pos apos))

@[simp] lemma under_inj {i j : V} : under i = under j ↔ i = j := ⟨fun h ↦ by
  by_contra ne
  wlog lt : i < j
  · exact this (Eq.symm h) (Ne.symm ne) (lt_of_le_of_ne (by simpa using lt) (Ne.symm ne))
  have : i ∉ under i := by simp
  have : i ∈ under i := by rw [h]; simp [mem_under_iff, lt]
  contradiction, by rintro rfl; simp⟩

@[simp] lemma under_zero : under (0 : V) = ∅ := mem_ext (by simp [mem_under_iff])

@[simp] lemma under_succ (i : V) : under (i + 1) = insert i (under i) :=
  mem_ext (by simp [mem_under_iff, lt_succ_iff_le, le_iff_eq_or_lt])

lemma insert_remove {i a : V} (h : i ∈ a) : insert i (bitRemove i a) = a := mem_ext <| by
  suffices ∀ j, j = i ∨ j ≠ i ∧ j ∈ a ↔ j ∈ a by simpa
  intro j
  constructor
  · rintro (rfl | ⟨_, hj⟩) <;> assumption
  · intro hj; simp [hj, eq_or_ne j i]

end model

end


section

variable {m : ℕ} [Fact (1 ≤ m)] [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 𝚺 m]

lemma finset_comprehension_aux (Γ : Polarity) {P : V → Prop} (hP : Γᴬ_[m]-Predicate P) (a : V) :
  haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
  ∃ s < Exp.exp a, ∀ i < a, i ∈ s ↔ P i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
  have : ∃ s < Exp.exp a, ∀ i < a, P i → i ∈ s :=
    ⟨under a, pred_lt_self_of_pos (by simp), fun i hi _ ↦ by simpa [mem_under_iff] using hi⟩
  rcases this with ⟨s, hsn, hs⟩
  have : Γ.altᴬ_[m].DefinablePred (fun s : V ↦ ∀ i < a, P i → i ∈ s) := by
    apply Bounding.HierarchySymbol.Definable.arithmetic_ball_blt
    · simp
    apply Bounding.HierarchySymbol.Definable.imp
    · simpa using Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₁ (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
    · simpa using Bounding.HierarchySymbol.Definable.arithmetic_bounded_comp₂
        (by aesop (config := { terminal := true }) (rule_sets := [Definability])) (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
  have : ∃ t, (∀ i < a, P i → i ∈ t) ∧ ∀ t' < t, ∃ x < a, P x ∧ x ∉ (t' : V) := by
    simpa using InductionOnHierarchy.least_number Γ.alt m this hs
  rcases this with ⟨t, ht, t_minimal⟩
  have t_le_s : t ≤ s := not_lt.mp (by
    intro lt
    rcases t_minimal s lt with ⟨i, hin, hi, his⟩
    exact his (hs i hin hi))
  have : ∀ i < a, i ∈ t → P i := by
    intro i _ hit
    by_contra Hi
    have : ∃ j < a, P j ∧ (j ∈ t → j = i) := by
      simpa [not_imp_not] using t_minimal (bitRemove i t) (bitRemove_lt_of_mem hit)
    rcases this with ⟨j, hjn, Hj, hm⟩
    rcases hm (ht j hjn Hj); contradiction
  exact ⟨t, lt_of_le_of_lt t_le_s hsn, fun i hi ↦ ⟨this i hi, ht i hi⟩⟩

theorem finset_comprehension {Γ} {P : V → Prop} (hP : Γᴬ_[m]-Predicate P) (a : V) :
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
    ∃ s < Exp.exp a, ∀ i < a, i ∈ s ↔ P i :=
  match Γ with
  | 𝚺 => finset_comprehension_aux 𝚺 hP a
  | 𝚷 => finset_comprehension_aux 𝚷 hP a
  | 𝚫 => finset_comprehension_aux 𝚺 hP.of_delta a

theorem finset_comprehension_exists_unique {P : V → Prop} (hP : Γᴬ_[m]-Predicate P) (a : V) :
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
    ∃! s, s < Exp.exp a ∧ ∀ i < a, i ∈ s ↔ P i := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := mod_ISigma_of_le (show 1 ≤ m from Fact.out)
  rcases finset_comprehension hP a with ⟨s, hs, Hs⟩
  exact ExistsUnique.intro s ⟨hs, Hs⟩ (by
    intro t ⟨ht, Ht⟩
    apply mem_ext
    intro i
    constructor
    · intro hi
      have hin : i < a := exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem hi) ht)
      exact (Hs i hin).mpr ((Ht i hin).mp hi)
    · intro hi
      have hin : i < a := exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem hi) hs)
      exact (Ht i hin).mpr ((Hs i hin).mp hi))

end


section

variable [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance : Fact (1 ≤ 1) := ⟨by rfl⟩

theorem finset_comprehension₁ {P : V → Prop} (hP : Γᴬ_[1]-Predicate P) (a : V) :
    ∃ s < Exp.exp a, ∀ i < a, i ∈ s ↔ P i :=
  finset_comprehension hP a

theorem finset_comprehension₁! {P : V → Prop} (hP : Γᴬ_[1]-Predicate P) (a : V) :
    ∃! s, s < Exp.exp a ∧ (∀ i < a, i ∈ s ↔ P i) := by
  rcases finset_comprehension₁ hP a with ⟨s, hs, Ha⟩
  exact ExistsUnique.intro s ⟨hs, Ha⟩
    (by
      rintro b ⟨hb, Hb⟩
      apply mem_ext
      intro x
      constructor
      · intro hx
        have : x < a := exp_monotone.mp <| LE.le.trans_lt (exp_le_of_mem hx) hb
        exact (Ha x this).mpr <| (Hb x this).mp hx
      · intro hx
        have : x < a := exp_monotone.mp <| LE.le.trans_lt (exp_le_of_mem hx) hs
        exact (Hb x this).mpr <| (Ha x this).mp hx)

theorem finite_comprehension₁! {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (fin : ∃ m, ∀ i, P i → i < m) :
    ∃! s : V, ∀ i, i ∈ s ↔ P i := by
  rcases fin with ⟨m, hm⟩
  rcases finset_comprehension₁ hP m with ⟨s, hs, Hs⟩
  have H : ∀ i, i ∈ s ↔ P i :=
    fun i ↦ ⟨
      fun h ↦ (Hs i (exp_monotone.mp (lt_of_le_of_lt (exp_le_of_mem h) hs))).mp h,
      fun h ↦ (Hs i (hm i h)).mpr h⟩
  exact ExistsUnique.intro s H (fun s' H' ↦ mem_ext <| fun i ↦ by simp [H, H'])

/-- A version of `finite_comprehension₁!` with an upper bound, given an explicit bound on
the predicate. -/
theorem finite_comprehension₁!_bound {m} {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (hm : ∀ i, P i → i < m) :
    Classical.choose! (finite_comprehension₁! hP ⟨m, hm⟩) < Exp.exp m := by
  rcases finset_comprehension₁ hP m with ⟨s, hs, Hs⟩
  refine lt_of_lt_log (exp_pos m) ?_
  intro i himem
  exact (log_exponential m).symm ▸
    hm i ((Classical.choose!_spec (finite_comprehension₁! hP ⟨m, hm⟩) i).mp himem)

end

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.Exponential (from Vendor/Foundation/FirstOrder/Arithmetic/Exponential.lean) -/

end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Basic (from Vendor/Foundation/FirstOrder/Arithmetic/HFS/Basic.lean) -/


section
/-!

# Hereditary Finite Set Theory in $\mathsf{I}\Sigma_1$

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] lemma susbset_insert (x a : V) : a ⊆ insert x a := by intro z hz; simp [hz]

@[simp] lemma bitRemove_susbset (x a : V) : bitRemove x a ⊆ a := by intro z; simp

lemma lt_of_mem_dom {x y m : V} (h : (pair (x) (y)) ∈ m) : x < m := lt_of_le_of_lt (by simp) (lt_of_mem h)

lemma lt_of_mem_rng {x y m : V} (h : (pair (x) (y)) ∈ m) : y < m := lt_of_le_of_lt (by simp) (lt_of_mem h)

lemma insert_subset_insert_of_subset {a b : V} (x : V) (h : a ⊆ b) : insert x a ⊆ insert x b := by
  intro z hz
  rcases mem_bitInsert_iff.mp hz with (rfl | hz)
  · simp
  · simp [h hz]

section under

@[simp] lemma under_subset_under_of_le {i j : V} : under i ⊆ under j ↔ i ≤ j :=
  ⟨by intro h; by_contra hij
      have : j < i := by simpa using hij
      simpa using h (mem_under_iff.mpr this),
   by intro hij x
      simp only [mem_under_iff]
      intro hx
      exact lt_of_lt_of_le hx hij⟩

end under

section sUnion

lemma sUnion_exists_unique (s : V) :
    ∃! u : V, ∀ x, (x ∈ u ↔ ∃ t ∈ s, x ∈ t) := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ ∃ t ∈ s, x ∈ t := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  exact finite_comprehension₁! this
    ⟨s, fun i ↦ by
      rintro ⟨t, ht, hi⟩; exact lt_trans (lt_of_mem hi) (lt_of_mem ht)⟩

noncomputable def sUnion (s : V) : V := Classical.choose! (sUnion_exists_unique s)

prefix:80 "⋃ʰᶠ " => sUnion

@[simp] lemma mem_sUnion_iff {a b : V} : a ∈ ⋃ʰᶠ b ↔ ∃ c ∈ b, a ∈ c :=
  Classical.choose!_spec (sUnion_exists_unique b) a

@[simp] lemma sUnion_empty : (⋃ʰᶠ ∅ : V) = ∅ := mem_ext (by simp)

lemma sUnion_lt_of_pos {a : V} (ha : 0 < a) : ⋃ʰᶠ a < a :=
  lt_of_lt_log ha <| by
    suffices ∀ i x, x ∈ a → i ∈ x → i < log a by simpa
    intro i x hx hi
    exact lt_of_lt_of_le (lt_of_mem hi) (le_log_of_mem hx)

@[simp] lemma sUnion_le (a : V) : ⋃ʰᶠ a ≤ a := by
  rcases Arithmetic.zero_le a with (rfl | pos)
  · simp [←emptyset_def]
  · exact le_of_lt (sUnion_lt_of_pos pos)

lemma sUnion_graph {u s : V} : u = ⋃ʰᶠ s ↔ ∀ x < u + s, (x ∈ u ↔ ∃ t ∈ s, x ∈ t) :=
  ⟨by rintro rfl; simp, by
    intro h; apply mem_ext
    intro x
    suffices x ∈ u ↔ ∃ c ∈ s, x ∈ c by simpa
    constructor
    · intro hx
      exact h x (lt_of_lt_of_le (lt_of_mem hx) (by simp)) |>.mp hx
    · rintro ⟨c, hc, hx⟩
      exact h x (lt_of_lt_of_le (lt_trans (lt_of_mem hx) (lt_of_mem hc)) (by simp))
        |>.mpr ⟨c, hc, hx⟩⟩

def _root_.FFL.FirstOrder.Arithmetic.sUnionDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (Semiformula.ballLT (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) 🡘 (bexsIn (Semiterm.bvar 2) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 1), (Semiterm.bvar 0)]))))

instance sUnion_defined : 𝚺ᴬ₀-Function₁[V] sUnion via sUnionDef :=
  .mk fun v ↦ by simp [sUnionDef, sUnion_graph]

instance sUnion_definable : 𝚺ᴬ₀-Function₁[V] sUnion := sUnion_defined.to_definable

instance sUnion_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁[V] sUnion :=
  sUnion_definable.of_zero

end sUnion

section union

noncomputable def union (a b : V) : V := ⋃ʰᶠ {a, b}

noncomputable scoped instance : Union V := ⟨union⟩

@[simp] lemma mem_cup_iff {a b c : V} : a ∈ b ∪ c ↔ a ∈ b ∨ a ∈ c := by simp [Union.union, union]

private lemma union_graph {u s t : V} : u = s ∪ t ↔ ∀ x < u + s + t, (x ∈ u ↔ x ∈ s ∨ x ∈ t) :=
  ⟨by rintro rfl; simp, by
    intro h; apply mem_ext
    intro x
    suffices x ∈ u ↔ x ∈ s ∨ x ∈ t by simpa
    constructor
    · intro hx; exact h x (lt_of_lt_of_le (lt_of_mem hx) (by simp [add_assoc])) |>.mp hx
    · rintro (hx | hx)
      · exact h x (lt_of_lt_of_le (lt_of_mem hx) (by simp )) |>.mpr (Or.inl hx)
      · exact h x (lt_of_lt_of_le (lt_of_mem hx) (by simp )) |>.mpr (Or.inr hx)⟩

def _root_.FFL.FirstOrder.Arithmetic.unionDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (∀¹[(Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 0), (Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.bvar 3)])])] ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) 🡘 (@HVee.hVee _ _ _ Vee.instHVee (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 2)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 3)]))))

instance union_defined : 𝚺ᴬ₀-Function₂[V] (· ∪ ·) via unionDef := .mk fun v ↦ by
  simp [unionDef, union_graph]

instance union_definable : 𝚺ᴬ₀-Function₂[V] (· ∪ ·) := union_defined.to_definable

instance union_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂[V] (· ∪ ·) :=
  union_definable.of_zero

lemma insert_eq_union_singleton (a s : V) : insert a s = {a} ∪ s := mem_ext (fun x ↦ by simp)

@[simp] lemma union_polybound (a b : V) : a ∪ b ≤ 2 * (a + b) := by
  suffices ∀ i, i ∈ a ∨ i ∈ b → i < log (2 * (a + b) + 1) from
    le_iff_lt_succ.mpr <| lt_of_lt_log (by simp) <| by simpa
  rintro i (hi | hi)
  · calc
      i ≤ log (a + b) := le_trans (le_log_of_mem hi) (log_monotone (by simp))
      _ < log (2 * (a + b)) := by
        simp [log_two_mul_of_pos (show 0 < a + b from by simp [pos_of_nonempty hi])]
      _ ≤ log (2 * (a + b) + 1) := log_monotone (by simp)
  · calc
      i ≤ log (a + b) := le_trans (le_log_of_mem hi) (log_monotone (by simp))
      _ < log (2 * (a + b)) := by
        simp [log_two_mul_of_pos (show 0 < a + b from by simp [pos_of_nonempty hi])]
      _ ≤ log (2 * (a + b) + 1) := log_monotone (by simp)

instance : Bounded₂ ((· ∪ ·) : V → V → V) := ⟨(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)])]), fun _ ↦ by simp⟩

lemma union_comm (a b : V) : a ∪ b = b ∪ a := mem_ext (by simp [or_comm])

@[simp] lemma union_succ_union_left (a b : V) : a ⊆ a ∪ b := by intro x hx; simp [hx]

@[simp] lemma union_succ_union_right (a b : V) : b ⊆ a ∪ b := by intro x hx; simp [hx]

@[simp] lemma union_succ_union_union_left (a b c : V) : a ⊆ a ∪ b ∪ c := by intro x hx; simp [hx]

@[simp] lemma union_succ_union_union_right (a b c : V) : b ⊆ a ∪ b ∪ c := by intro x hx; simp [hx]

@[simp] lemma union_empty_eq_right (a : V) : a ∪ ∅ = a := mem_ext <| by simp

@[simp] lemma union_empty_eq_left (a : V) : ∅ ∪ a = a := mem_ext <| by simp

end union

section sInter

lemma sInter_exists_unique (s : V) :
    ∃! u : V, ∀ x, (x ∈ u ↔ s ≠ ∅ ∧ ∀ t ∈ s, x ∈ t) := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ s ≠ ∅ ∧ ∀ t ∈ s, x ∈ t := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  exact finite_comprehension₁! this
    ⟨s, fun i ↦ by
      rintro ⟨hs, h⟩
      have : log s ∈ s := log_mem_of_pos <| pos_iff_ne_zero.mpr hs
      exact _root_.trans (lt_of_mem <| h (log s) this) (lt_of_mem this)⟩

noncomputable def sInter (s : V) : V := Classical.choose! (sInter_exists_unique s)

prefix:80 "⋂ʰᶠ " => sInter

lemma mem_sInter_iff {x s : V} : x ∈ ⋂ʰᶠ s ↔ s ≠ ∅ ∧ ∀ t ∈ s, x ∈ t :=
  Classical.choose!_spec (sInter_exists_unique s) x

@[simp] lemma mem_sInter_iff_empty : ⋂ʰᶠ (∅ : V) = ∅ := mem_ext (by simp [mem_sInter_iff])

lemma mem_sInter_iff_of_pos {x s : V} (h : s ≠ ∅) : x ∈ ⋂ʰᶠ s ↔ ∀ t ∈ s, x ∈ t := by
  simp [mem_sInter_iff, h]

end sInter

section inter

noncomputable def inter (a b : V) : V := ⋂ʰᶠ {a, b}

noncomputable scoped instance : Inter V := ⟨inter⟩

@[simp] lemma mem_inter_iff {a b c : V} : a ∈ b ∩ c ↔ a ∈ b ∧ a ∈ c := by
  simp [Inter.inter, inter, mem_sInter_iff_of_pos (s := {b, c}) (nonempty_iff.mpr ⟨b, by simp⟩)]

lemma inter_comm (a b : V) : a ∩ b = b ∩ a := mem_ext (by simp [and_comm])

lemma inter_eq_self_of_subset {a b : V} (h : a ⊆ b) :
  a ∩ b = a := mem_ext (by simpa using fun i hi↦ h hi)

end inter

section product

lemma product_exists_unique (a b : V) :
    ∃! u : V, ∀ x, (x ∈ u ↔ ∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z))) := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ ∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z)) := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  exact finite_comprehension₁! this
    ⟨(pair (log a) (log b)) + 1, fun i ↦ by
      rintro ⟨y, hy, z, hz, rfl⟩
      simpa [lt_succ_iff_le]
      using pair_le_pair (le_log_of_mem hy) (le_log_of_mem hz)⟩

noncomputable def product (a b : V) : V := Classical.choose! (product_exists_unique a b)

infixl:60 " ×ʰᶠ " => product

lemma mem_product_iff {x a b : V} : x ∈ a ×ʰᶠ b ↔ ∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z)) :=
  Classical.choose!_spec (product_exists_unique a b) x

lemma mem_product_iff' {x a b : V} : x ∈ a ×ʰᶠ b ↔ π₁ x ∈ a ∧ π₂ x ∈ b := by
  suffices (∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z))) ↔ π₁ x ∈ a ∧ π₂ x ∈ b by simpa [mem_product_iff]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩; simp [*]
  · rintro ⟨h₁, h₂⟩; exact ⟨π₁ x, h₁, π₂ x, h₂, by simp⟩

@[simp] lemma pair_mem_product_iff {x y a b : V} : (pair (x) (y)) ∈ a ×ʰᶠ b ↔ x ∈ a ∧ y ∈ b := by
  simp [mem_product_iff']

lemma pair_mem_product {x y a b : V} (hx : x ∈ a) (hy : y ∈ b) : (pair (x) (y)) ∈ a ×ʰᶠ b := by
  simpa [mem_product_iff] using ⟨hx, hy⟩

private lemma product_graph {u a b : V} : u = a ×ʰᶠ b ↔
    ∀ x < u + (a + b + 1) ^ 2, (x ∈ u ↔ ∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z))) :=
  ⟨by rintro rfl x _; simp [mem_product_iff], by
    intro h
    apply mem_ext; intro x
    suffices x ∈ u ↔ ∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z)) by simpa [mem_product_iff]
    constructor
    · intro hx; exact h x (lt_of_lt_of_le (lt_of_mem hx) (by simp)) |>.mp hx
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact h (pair (y) (z)) (lt_of_lt_of_le (pair_lt_pair (lt_of_mem hy) (lt_of_mem hz))
        (le_trans (pair_polybound a b) <| by simp)) |>.mpr ⟨y, hy, z, hz, rfl⟩⟩

def _root_.FFL.FirstOrder.Arithmetic.productDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.ballLT (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.bvar 2)]), (Semiterm.numeral 1)])])]) ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) 🡘 (bexsIn (Semiterm.bvar 2) (bexsIn (Semiterm.bvar 4) (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))))))

instance product_defined : 𝚺ᴬ₀-Function₂[V] (· ×ʰᶠ ·) via productDef := .mk fun v ↦ by
  simp [productDef, product_graph]

instance product_definable : 𝚺ᴬ₀-Function₂[V] (· ×ʰᶠ ·) := product_defined.to_definable

instance product_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂[V] (· ×ʰᶠ ·) :=
  product_definable.of_zero

@[simp] lemma zero_product {b : V} : ∅ ×ʰᶠ b = ∅ := by
  refine mem_ext (fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩) <;> simp_all [mem_product_iff]

@[simp] lemma product_zero {a : V} : a ×ʰᶠ ∅ = ∅ := by
  refine mem_ext (fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩) <;> simp_all [mem_product_iff]

lemma product_bound {a b : V} : a ×ʰᶠ b < Exp.exp ((log a + log b + 1) ^ 2 + 1) := by
  unfold product
  have : 𝚺ᴬ₁-Predicate fun x ↦ ∃ y ∈ a, ∃ z ∈ b, x = (pair (y) (z)) := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  refine finite_comprehension₁!_bound (m := (log a + log b + 1) ^ 2 + 1) this ?_
  rintro i ⟨y, hymem, z, hzmem, rfl⟩
  apply le_log_of_mem at hymem
  apply le_log_of_mem at hzmem
  calc
    (pair (y) (z)) ≤ (y + z + 1) ^ 2 := pair_polybound y z
    _ ≤ (log a + log b + 1) ^ 2 := sq_le_sq.mpr (add_le_add (add_le_add hymem hzmem) (le_refl 1))
    _ < (log a + log b + 1) ^ 2 + 1 := by aesop

/-- A weaker upper bound than `product_bound`. -/
lemma product_bound' {a b : V} : a ×ʰᶠ b < Exp.exp ((a + b + 1) ^ 2) := by
  by_cases hpos : 0 < a ∧ 0 < b
  · have : (log a + log b + 1) ^ 2 + 1 ≤ (a + b + 1) ^ 2 :=
      lt_iff_succ_le.mp (sq_lt_sq.mpr (add_lt_add_left (add_lt_add_of_lt_of_lt
        (log_lt_self_of_pos hpos.1) (log_lt_self_of_pos hpos.2)) 1))
    exact lt_of_lt_of_le (product_bound) (exp_monotone_le.mpr this)
  · apply not_and_or.mp at hpos
    rcases hpos with (ha | hb)
    · simp only [(by aesop : a = 0), ← emptyset_def, zero_product]
      exact exp_pos ((∅ + b + 1) ^ 2)
    · simp only [(by aesop : b = 0), ← emptyset_def, product_zero]
      exact exp_pos ((a + ∅ + 1) ^ 2)

end product

section domain

lemma domain_exists_unique (s : V) :
    ∃! d : V, ∀ x, x ∈ d ↔ ∃ y, (pair (x) (y)) ∈ s := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ ∃ y, (pair (x) (y)) ∈ s :=
    Bounding.HierarchySymbol.DefinablePred.of_iff (Q := fun x ↦ ∃ y < s, (pair (x) (y)) ∈ s)
      (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      (fun x ↦ ⟨by rintro ⟨y, hy⟩; exact ⟨y, lt_of_le_of_lt (le_pair_right x y) (lt_of_mem hy), hy⟩,
                by rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩⟩)
  exact finite_comprehension₁!
    this
    (⟨s, fun x ↦ by rintro ⟨y, hy⟩; exact lt_of_le_of_lt (le_pair_left x y) (lt_of_mem hy)⟩)

noncomputable def domain (s : V) : V := Classical.choose! (domain_exists_unique s)

lemma mem_domain_iff {x s : V} : x ∈ domain s ↔ ∃ y, (pair (x) (y)) ∈ s :=
  Classical.choose!_spec (domain_exists_unique s) x

private lemma domain_graph {u s : V} : u = domain s ↔
    ∀ x < u + s, (x ∈ u ↔ ∃ y < s, ∃ z ∈ s, z = (pair (x) (y))) := by
  constructor
  · rintro rfl x _
    suffices (∃ y, (pair (x) (y)) ∈ s) ↔ ∃ y < s, (pair (x) (y)) ∈ s by simpa [mem_domain_iff]
    exact ⟨by rintro ⟨y, hy⟩; exact ⟨y, lt_of_le_of_lt (le_pair_right x y) (lt_of_mem hy), hy⟩, by
      rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩⟩
  · intro h; apply mem_ext; intro x
    suffices x ∈ u ↔ ∃ y, (pair (x) (y)) ∈ s by simpa [mem_domain_iff]
    constructor
    · intro hx
      rcases h x (lt_of_lt_of_le (lt_of_mem hx) (by simp)) |>.mp hx with ⟨y, _, _, hy, rfl⟩
      exact ⟨y, hy⟩
    · rintro ⟨y, hy⟩
      exact h x (lt_of_lt_of_le (lt_of_le_of_lt (le_pair_left x y) (lt_of_mem hy)) (by simp))
        |>.mpr ⟨y, lt_of_le_of_lt (le_pair_right x y) (lt_of_mem hy), _, hy, rfl⟩

def _root_.FFL.FirstOrder.Arithmetic.domainDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (Semiformula.ballLT (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) 🡘 (Semiformula.bexsLT (Semiterm.bvar 2) (bexsIn (Semiterm.bvar 3) (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> (![])))))))))

instance domain_defined : 𝚺ᴬ₀-Function₁[V] domain via domainDef :=
  .mk fun v ↦ by simp [domainDef, domain_graph]

instance domain_definable : 𝚺ᴬ₀-Function₁[V] domain := domain_defined.to_definable

instance domain_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁[V] domain :=
  domain_definable.of_zero

@[simp] lemma domain_empty : domain (∅ : V) = ∅ := mem_ext (by simp [mem_domain_iff])

@[simp] lemma domain_union (a b : V) : domain (a ∪ b) = domain a ∪ domain b := mem_ext (by
  suffices ∀ i, (∃ y, (pair (i) (y)) ∈ a ∨ (pair (i) (y)) ∈ b) ↔
      (∃ y, (pair (i) (y)) ∈ a) ∨ ∃ y, (pair (i) (y)) ∈ b by simpa [mem_domain_iff]
  intro x; constructor
  · rintro ⟨y, (hy | hy)⟩
    · left; exact ⟨y, hy⟩
    · right; exact ⟨y, hy⟩
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact ⟨y, Or.inl hy⟩
    · exact ⟨y, Or.inr hy⟩)

@[simp] lemma domain_singleton (x y : V) : (domain {(pair (x) (y))} : V) = {x} :=
  mem_ext (by simp [mem_domain_iff])

@[simp] lemma domain_insert (x y s : V) : domain (insert (pair (x) (y)) s) = insert x (domain s) := by
  simp [insert_eq_union_singleton]

@[simp] lemma domain_bound (s : V) : domain s ≤ 2 * s := le_iff_lt_succ.mpr
  <| lt_of_lt_log (by simp) (by
    simp only [mem_domain_iff, forall_exists_index]
    intro i x hix
    exact lt_of_le_of_lt (le_trans (le_pair_left i x) (le_log_of_mem hix))
      (by simp [log_two_mul_add_one_of_pos (pos_of_nonempty hix)]))

instance : Bounded₁ (domain : V → V) := ⟨(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]), fun _ ↦ by simp⟩

lemma mem_domain_of_pair_mem {x y s : V} (h : (pair (x) (y)) ∈ s) : x ∈ domain s :=
  mem_domain_iff.mpr ⟨y, h⟩

lemma domain_subset_domain_of_subset {s t : V} (h : s ⊆ t) : domain s ⊆ domain t := by
  intro x hx
  rcases mem_domain_iff.mp hx with ⟨y, hy⟩
  exact mem_domain_iff.mpr ⟨y, h hy⟩

@[simp] lemma domain_eq_empty_iff_eq_empty {s : V} : domain s = ∅ ↔ s = ∅ :=
  ⟨by simp only [isempty_iff, mem_domain_iff, not_exists]
      intro h x hx
      exact h (π₁ x) (π₂ x) (by simpa using hx), by rintro rfl; simp⟩

/-
@[simp] lemma domain_le_self {P : V → Prop}
    (hempty : P ∅) (hinsert : ∀ s x, x ∉ s → P s → P (insert x s)) : ∀ x, P x := by {  }

@[simp] lemma domain_le_self (P : V → Prop) (s : V) : domain s ≤ s := le_iff_lt_succ.mpr
-/

end domain

/-! ### Range -/

section range

lemma range_exists_unique (s : V) :
    ∃! r : V, ∀ y, y ∈ r ↔ ∃ x, (pair (x) (y)) ∈ s := by
  have : 𝚺ᴬ₁-Predicate fun y ↦ ∃ x, (pair (x) (y)) ∈ s :=
    Bounding.HierarchySymbol.DefinablePred.of_iff (Q := fun y ↦ ∃ x < s, (pair (x) (y)) ∈ s)
      (by aesop (config := { terminal := true }) (rule_sets := [Definability]))
      (fun y ↦ ⟨by rintro ⟨x, hy⟩; exact ⟨x, lt_of_le_of_lt (le_pair_left x y) (lt_of_mem hy), hy⟩,
                by rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩⟩)
  exact finite_comprehension₁!
    this
    (⟨s, fun y ↦ by rintro ⟨x, hx⟩; exact lt_of_le_of_lt (le_pair_right x y) (lt_of_mem hx)⟩)


noncomputable def range (s : V) : V := Classical.choose! (range_exists_unique s)

lemma mem_range_iff {y s : V} : y ∈ range s ↔ ∃ x, (pair (x) (y)) ∈ s :=
  Classical.choose!_spec (range_exists_unique s) y

private lemma range_graph {s' s : V} : s' = range s ↔
    ∀ y < s' + s, (y ∈ s' ↔ ∃ x < s, ∃ z ∈ s, z = (pair (x) (y))) :=
  ⟨by rintro rfl y _
      suffices (∃ x, (pair (x) (y)) ∈ s) ↔ ∃ x < s, (pair (x) (y)) ∈ s by simpa [mem_range_iff]
      exact ⟨by rintro ⟨x, hx⟩; exact ⟨x, lt_of_mem_dom hx, hx⟩,
        by rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩⟩,
   by intro h
      apply mem_ext
      intro y
      suffices y ∈ s' ↔ ∃ x, (pair (x) (y)) ∈ s by simpa [mem_range_iff]
      constructor
      · intro hy
        rcases h y (lt_of_lt_of_le (lt_of_mem hy) (by simp)) |>.mp hy with ⟨y, _, _, hy, rfl⟩
        exact ⟨y, hy⟩
      · rintro ⟨x, hx⟩
        exact h y (lt_of_lt_of_le (lt_of_mem_rng hx) (by simp))
          |>.mpr ⟨x, lt_of_mem_dom hx, _, hx, rfl⟩⟩

def _root_.FFL.FirstOrder.Arithmetic.rangeDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (Semiformula.ballLT (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) ((Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) 🡘 (Semiformula.bexsLT (Semiterm.bvar 2) (bexsIn (Semiterm.bvar 3) (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (![])))))))))

instance range_defined : 𝚺ᴬ₀-Function₁[V] range via rangeDef :=
  .mk fun v ↦ by simp [rangeDef, range_graph]

instance range_definable : 𝚺ᴬ₀-Function₁[V] range := range_defined.to_definable

instance range_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁[V] range :=
  range_definable.of_zero

@[simp] lemma range_empty : range (∅ : V) = ∅ := mem_ext (by simp [mem_range_iff])

@[simp] lemma range_bound (s : V) : range s ≤ 2 * s := le_iff_lt_succ.mpr
  <| lt_of_lt_log (by simp) (by
    simp only [mem_range_iff, forall_exists_index]
    intro i x hix
    exact lt_of_le_of_lt (le_trans (le_pair_right x i) (le_log_of_mem hix))
      (by simp [log_two_mul_add_one_of_pos (pos_of_nonempty hix)]))

instance : Bounded₁ (range : V → V) := ⟨(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]), fun _ ↦ by simp⟩

end range

/-! ### Disjoint -/

section disjoint

def Disjoint (s t : V) : Prop := s ∩ t = ∅

lemma Disjoint.iff {s t : V} : Disjoint s t ↔ ∀ x, x ∉ s ∨ x ∉ t := by
  simp [Disjoint, isempty_iff, imp_iff_not_or]

lemma Disjoint.not_of_mem {s t x : V} (hs : x ∈ s) (ht : x ∈ t) : ¬Disjoint s t := by
  simpa [Disjoint.iff, not_or] using ⟨x, hs, ht⟩

lemma Disjoint.symm {s t : V} (h : Disjoint s t) : Disjoint t s := by
  simpa [Disjoint, inter_comm t s] using h

@[simp] lemma Disjoint.singleton_iff {a s : V} : Disjoint ({a} : V) s ↔ a ∉ s := by
  simp [Disjoint, isempty_iff]

end disjoint

/-! ### Mapping -/

section mapping

def IsMapping (m : V) : Prop := ∀ x ∈ domain m, ∃! y, (pair (x) (y)) ∈ m

section

private lemma isMapping_iff {m : V} :
    IsMapping m ↔ ∃ d ≤ 2 * m, d = domain m ∧ ∀ x ∈ d, ∃ y < m,
      (pair (x) (y)) ∈ m ∧ ∀ y' < m, (pair (x) (y')) ∈ m → y' = y :=
  ⟨by intro hm
      exact ⟨domain m, by simp, rfl, fun x hx ↦ by
        rcases hm x hx with ⟨y, hy, uniq⟩
        exact ⟨y, lt_of_mem_rng hy, hy, fun y' _ h' ↦ uniq y' h'⟩⟩,
   by rintro ⟨_, _, rfl, h⟩ x hx
      rcases h x hx with ⟨y, _, hxy, h⟩
      exact ExistsUnique.intro y hxy (fun y' hxy' ↦ h y' (lt_of_mem_rng hxy') hxy')⟩

def _root_.FFL.FirstOrder.Arithmetic.isMappingDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (domainDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (ballIn (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (memRelOpr.operator ![(Semiterm.bvar 3), (Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.ballLT (Semiterm.bvar 3) (@HArrow.hArrow _ _ _ Arrow.instHArrow (memRelOpr.operator ![(Semiterm.bvar 4), (Semiterm.bvar 2), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.bvar 1)]))))))))

instance isMapping_defined : 𝚺ᴬ₀-Predicate[V] IsMapping via isMappingDef := .mk <| by
  intro v; simp [isMappingDef, isMapping_iff]

instance isMapping_definable : 𝚺ᴬ₀-Predicate[V] IsMapping :=
  isMapping_defined.to_definable

instance isMapping_definable'
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) : ℌ-Predicate[V] IsMapping :=
  isMapping_definable.of_zero

end

lemma IsMapping.get_exists_uniq {m : V} (h : IsMapping m) {x : V} (hx : x ∈ domain m) :
    ∃! y, (pair (x) (y)) ∈ m := h x hx

noncomputable def IsMapping.get {m : V} (h : IsMapping m) {x : V} (hx : x ∈ domain m) : V :=
  Classical.choose! (IsMapping.get_exists_uniq h hx)

@[simp] lemma IsMapping.get_mem {m : V} (h : IsMapping m) {x : V} (hx : x ∈ domain m) :
    (pair (x) (h.get hx)) ∈ m := Classical.choose!_spec (IsMapping.get_exists_uniq h hx)

lemma IsMapping.get_uniq {m : V} (h : IsMapping m) {x y : V} (hx : x ∈ domain m)
    (hy : (pair (x) (y)) ∈ m) : y = h.get hx :=
    (h x hx).unique hy (by simp)

@[simp] lemma IsMapping.empty : IsMapping (∅ : V) := by intro x; simp

lemma IsMapping.union_of_disjoint_domain {m₁ m₂ : V}
    (h₁ : IsMapping m₁) (h₂ : IsMapping m₂)
    (disjoint : Disjoint (domain m₁) (domain m₂)) : IsMapping (m₁ ∪ m₂) := by
  intro x
  suffices x ∈ domain m₁ ∨ x ∈ domain m₂ → ∃! y, (pair (x) (y)) ∈ m₁ ∨ (pair (x) (y)) ∈ m₂ by simpa
  rintro (hx | hx)
  · exact ExistsUnique.intro (h₁.get hx) (by simp) (by
      intro y
      rintro (hy | hy)
      · exact h₁.get_uniq hx hy
      · by_contra; exact Disjoint.not_of_mem hx (mem_domain_of_pair_mem hy) disjoint)
  · exact ExistsUnique.intro (h₂.get hx) (by simp) (by
      intro y
      rintro (hy | hy)
      · by_contra; exact Disjoint.not_of_mem hx (mem_domain_of_pair_mem hy) disjoint.symm
      · exact h₂.get_uniq hx hy)

@[simp] lemma IsMapping.singleton (x y : V) : IsMapping ({(pair (x) (y))} : V) := by
  intro x; simp only [domain_singleton, mem_singleton_iff, pair_ext_iff]
  rintro rfl; exact ExistsUnique.intro y (by simp) (by rintro _ ⟨_, rfl⟩; simp)

lemma IsMapping.insert {x y m : V}
    (h : IsMapping m) (disjoint : x ∉ domain m) : IsMapping (insert (pair (x) (y)) m) := by
  simpa [insert_eq_union_singleton]
  using IsMapping.union_of_disjoint_domain (by simp) h (by simpa)

lemma IsMapping.of_subset {m m' : V} (h : IsMapping m) (ss : m' ⊆ m) : IsMapping m' := fun x hx ↦ by
  rcases mem_domain_iff.mp hx with ⟨y, hy⟩
  have : ∃! y, (pair (x) (y)) ∈ m := h x (domain_subset_domain_of_subset ss hx)
  exact ExistsUnique.intro y hy (fun y' hy' ↦ this.unique (ss hy') (ss hy))

lemma IsMapping.uniq {m x y₁ y₂ : V} (h : IsMapping m) :
    (pair (x) (y₁)) ∈ m → (pair (x) (y₂)) ∈ m → y₁ = y₂ := fun h₁ h₂ ↦
  h x (mem_domain_iff.mpr ⟨y₁, h₁⟩) |>.unique h₁ h₂

/-! #### Properties of mappings -/

def IsMapping.Injective (m : V) : Prop := ∀ x x' y, (pair (x) (y)) ∈ m → (pair (x') (y)) ∈ m → x = x'

def _root_.FFL.FirstOrder.Arithmetic.IsMapping.injectiveDef : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (Semiformula.ballLT (Semiterm.bvar 0) (Semiformula.ballLT (Semiterm.bvar 1) (Semiformula.ballLT (Semiterm.bvar 2) (@HArrow.hArrow _ _ _ Arrow.instHArrow (memRelOpr.operator ![(Semiterm.bvar 3), (Semiterm.bvar 2), (Semiterm.bvar 0)]) (@HArrow.hArrow _ _ _ Arrow.instHArrow (memRelOpr.operator ![(Semiterm.bvar 3), (Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 2), (Semiterm.bvar 1)]))))))

/-- An equivalent formulation of injectivity in which all quantifiers are bounded. -/
lemma IsMapping.injective_iff_bounded {m : V} :
    IsMapping.Injective m ↔
    ∀ x < m, ∀ x_1 < m, ∀ x_2 < m, (pair (x) (x_2)) ∈ m → (pair (x_1) (x_2)) ∈ m → x = x_1 := by
  constructor <;> intro h
  · aesop
  · intro x x' y hxy hx'y
    have hxlt : x < m := lt_of_le_of_lt (le_pair_left x y) (lt_of_mem hxy)
    have hx'lt : x' < m := lt_of_le_of_lt (le_pair_left x' y) (lt_of_mem hx'y)
    have hylt : y < m := lt_of_le_of_lt (le_pair_right x y) (lt_of_mem hxy)
    exact h x hxlt x' hx'lt y hylt hxy hx'y

instance IsMapping.injective_defined :
    𝚺ᴬ₀-Predicate[V] IsMapping.Injective via IsMapping.injectiveDef :=
  .mk fun v ↦ by simp [IsMapping.injectiveDef, injective_iff_bounded]

instance IsMapping.injective_definable : 𝚺ᴬ₀-Predicate[V] IsMapping.Injective :=
  injective_defined.to_definable

instance IsMapping.injective_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Predicate[V] IsMapping.Injective :=
  injective_definable.of_zero

@[simp] lemma IsMapping.injective_empty : IsMapping.Injective (∅ : V) := by intro x x' y; simp

def IsMapping.Surjective (m : V) : Prop := ∀ y ∈ range m, ∃ x, (pair (x) (y)) ∈ m

def _root_.FFL.FirstOrder.Arithmetic.IsMapping.surjectiveDef : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (rangeDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.ballLT (Semiterm.bvar 1) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Semiformula.bexsLT (Semiterm.bvar 2) (memRelOpr.operator ![(Semiterm.bvar 3), (Semiterm.bvar 0), (Semiterm.bvar 1)]))))))

/-- An equivalent formulation of surjectivity in which all quantifiers are bounded. -/
lemma IsMapping.surjective_iff_bounded {m : V} :
    IsMapping.Surjective m ↔
    ∀ y < m, y ∈ range m → ∃ x < m, (pair (x) (y)) ∈ m := by
  constructor <;> intro h
  · intro y _ hy
    obtain ⟨x, hx⟩ := h y hy
    have hxlt : x < m := lt_of_le_of_lt (le_pair_left x y) (lt_of_mem hx)
    exact ⟨x, hxlt, hx⟩
  · intro y hy
    have hylt : y < m :=
      lt_of_le_of_lt (le_pair_right _ y) (lt_of_mem (Classical.choose_spec (mem_range_iff.mp hy)))
    obtain ⟨x, _, hx⟩ := h y hylt hy
    exact ⟨x, hx⟩

instance IsMapping.surjective_defined :
    𝚺ᴬ₀-Predicate[V] IsMapping.Surjective via IsMapping.surjectiveDef :=
  .mk fun v ↦ by simp [IsMapping.surjectiveDef, surjective_iff_bounded]

instance IsMapping.surjective_definable : 𝚺ᴬ₀-Predicate[V] IsMapping.Surjective :=
  IsMapping.surjective_defined.to_definable

instance IsMapping.surjective_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Predicate[V] IsMapping.Surjective :=
  IsMapping.surjective_definable.of_zero

@[simp] lemma IsMapping.surjective_empty : IsMapping.Surjective (∅ : V) := by intro y; simp

end mapping

/-! ### Restriction of mapping -/

section restriction

lemma restr_exists_unique (f s : V) :
    ∃! g : V, ∀ x, (x ∈ g ↔ x ∈ f ∧ π₁ x ∈ s) := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ x ∈ f ∧ π₁ x ∈ s := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  exact finite_comprehension₁! this
    ⟨f, fun i ↦ by rintro ⟨hi, _⟩; exact lt_of_mem hi⟩

noncomputable def restr (f s : V) : V := Classical.choose! (restr_exists_unique f s)

scoped infix:80 " ↾ " => restr

lemma mem_restr_iff {x f s : V} : x ∈ f ↾ s ↔ x ∈ f ∧ π₁ x ∈ s :=
  Classical.choose!_spec (restr_exists_unique f s) x

@[simp] lemma pair_mem_restr_iff {x y f s : V} :
    (pair (x) (y)) ∈ f ↾ s ↔ (pair (x) (y)) ∈ f ∧ x ∈ s := by simp [mem_restr_iff]

@[simp] lemma restr_empty (f : V) : f ↾ ∅ = ∅ := mem_ext (by simp [mem_restr_iff])

@[simp] lemma restr_subset_self (f s : V) : f ↾ s ⊆ f := fun _ hx ↦ (mem_restr_iff.mp hx).1

@[simp] lemma restr_le_self (f s : V) : f ↾ s ≤ f := le_of_subset (by simp)

lemma IsMapping.restr {m : V} (h : IsMapping m) (s : V) : IsMapping (m ↾ s) := h.of_subset (by simp)

lemma domain_restr (f s : V) : domain (f ↾ s) = domain f ∩ s :=
  mem_ext (by simp [mem_domain_iff, pair_mem_restr_iff, exists_and_right, mem_inter_iff])

lemma domain_restr_of_subset_domain {f s : V} (h : s ⊆ domain f) : domain (f ↾ s) = s := by
  simp [domain_restr, inter_comm, inter_eq_self_of_subset h]

end restriction

section function

def IsMapping.IsFunction (f : V) : Prop := IsMapping f ∧ f ⊆ domain f ×ʰᶠ range f

def _root_.FFL.FirstOrder.Arithmetic.IsMapping.isFunctionDef : 𝚺ᴬ₀.Semisentence 1 :=
  .mkSigma (@HWedge.hWedge _ _ _ Wedge.instHWedge (isMappingDef ⇜ ((Semiterm.bvar 0) :> (![]))) (Semiformula.ballLT (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 1)]) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 2) (pairDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))))))

set_option linter.flexible false in
instance IsMapping.isFunction_defined :
    𝚺ᴬ₀-Predicate[V] IsMapping.IsFunction via IsMapping.isFunctionDef :=
  .mk fun v ↦ by
    simp [IsMapping.isFunctionDef]
    constructor <;> intro h
    · refine ⟨h.1, ?_⟩
      intro p hpmem
      have hplt : p < v 0 := lt_of_mem hpmem
      obtain ⟨x, hxlt, y, hylt, rfl⟩ := h.2 p hplt hpmem
      refine mem_product_iff.mpr ?_
      have hxmem : x ∈ domain (v 0) := mem_domain_iff.mpr ⟨y, hpmem⟩
      have hymem : y ∈ range (v 0) := mem_range_iff.mpr ⟨x, hpmem⟩
      refine ⟨x, hxmem, y, hymem, rfl⟩
    · refine ⟨h.1, ?_⟩
      intro p hplt hpmem
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_product_iff.mp (h.2 hpmem)
      have hxlt : x < v 0 := lt_of_le_of_lt (le_pair_left x y) hplt
      have hylt : y < v 0 := lt_of_le_of_lt (le_pair_right x y) hplt
      exact ⟨x, hxlt, y, hylt, rfl⟩

instance IsMapping.isFunction_definable : 𝚺ᴬ₀-Predicate[V] IsMapping.IsFunction :=
  IsMapping.isFunction_defined.to_definable

instance IsMapping.isFunction_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Predicate[V] IsMapping.IsFunction :=
  IsMapping.isFunction_definable.of_zero

end function

theorem insert_induction {Γ} {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (hempty : P ∅) (hinsert : ∀ a s, a ∉ s → P s → P (insert a s)) : ∀ s, P s :=
  InductionOnHierarchy.order_induction_sigma Γ 1 hP <| by
    intro s IH
    rcases eq_empty_or_nonempty s with (rfl | ⟨x, hx⟩)
    · exact hempty
    · simpa [insert_remove hx] using
        hinsert x (bitRemove x s) (by simp) (IH _ (bitRemove_lt_of_mem hx))

@[elab_as_elim]
lemma insert_induction_sigmaOne {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (hempty : P ∅) (hinsert : ∀ a s, a ∉ s → P s → P (insert a s)) : ∀ s, P s :=
  insert_induction hP hempty hinsert

@[elab_as_elim]
lemma insert_induction_piOne {P : V → Prop} (hP : 𝚷ᴬ₁-Predicate P)
    (hempty : P ∅) (hinsert : ∀ a s, a ∉ s → P s → P (insert a s)) : ∀ s, P s :=
  insert_induction hP hempty hinsert

theorem sigmaOne_skolem {R : V → V → Prop} (hP : 𝚺ᴬ₁-Relation R) {s : V}
    (H : ∀ x ∈ s, ∃ y, R x y) : ∃ f, IsMapping f ∧ domain f = s ∧ ∀ x y, (pair (x) (y)) ∈ f → R x y := by
  have : ∀ u, u ⊆ s → ∃ f, IsMapping f ∧ domain f = u ∧ ∀ x y, (pair (x) (y)) ∈ f → R x y := by
    intro u hu
    induction u using insert_induction_sigmaOne
    · have : 𝚺ᴬ₁-Predicate fun u ↦ u ⊆ s → ∃ f, IsMapping f ∧ domain f = u ∧
          ∀ x < f, ∀ y < f, (pair (x) (y)) ∈ f → R x y := by aesop (config := { terminal := true }) (rule_sets := [Definability])
      exact this.of_iff <| by
        intro x; apply imp_congr_right <| fun _ ↦ exists_congr <| fun f ↦ and_congr_right
          <| fun _ ↦ and_congr_right <| fun _ ↦
            ⟨fun h x _ y _ hxy ↦ h x y hxy,
              fun h x y hxy ↦ h x (lt_of_mem_dom hxy) y (lt_of_mem_rng hxy) hxy⟩
    case hempty =>
      exact ⟨∅, by simp⟩
    case hinsert a u ha ih =>
      have : ∃ f, IsMapping f ∧ domain f = u ∧ ∀ x y, (pair (x) (y)) ∈ f → R x y :=
        ih (subset_trans (susbset_insert a u) hu)
      rcases this with ⟨f, mf, rfl, hf⟩
      have : ∃ b, R a b := H a <| And.left <| by simpa [subset_iff] using hu
      rcases this with ⟨b, hb⟩
      let f' := insert (pair (a) (b)) f
      exact ⟨f', mf.insert (by simpa using ha), by simp [f'], by
        intro x y hxy
        rcases (show x = a ∧ y = b ∨ (pair (x) (y)) ∈ f by simpa [f'] using hxy) with (⟨rfl, rfl⟩ | h)
        · exact hb
        · exact hf x y h⟩
  exact this s (by rfl)

theorem sigma₁_replacement {f : V → V} (hf : 𝚺ᴬ₁-Function₁ f) (s : V) :
    ∃! t : V, ∀ y, y ∈ t ↔ ∃ x ∈ s, y = f x := by
  have : ∀ x ∈ s, ∃ y, y = f x := by intro x _; exact ⟨f x, rfl⟩
  have : ∃ F, IsMapping F ∧ domain F = s ∧ ∀ (x y : V), (pair (x) (y)) ∈ F → y = f x :=
    sigmaOne_skolem (by aesop (config := { terminal := true }) (rule_sets := [Definability])) this
  rcases this with ⟨F, _, rfl, hF⟩
  refine ExistsUnique.intro (range F) ?_ ?_
  · intro y
    simp only [mem_range_iff]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x, by simpa [mem_domain_iff] using ⟨y, hx⟩, hF _ _ hx⟩
    · simp only [mem_domain_iff, forall_exists_index, and_imp]
      rintro x y hxy rfl; exact ⟨x, by rcases hF _ _ hxy; exact hxy⟩
  · intro s' hs'
    apply mem_ext; intro y
    suffices (∃ x, (∃ y, (pair (x) (y)) ∈ F) ∧ y = f x) ↔ ∃ x, (pair (x) (y)) ∈ F by
      simpa [hs', mem_domain_iff, mem_range_iff]
    constructor
    · rintro ⟨x, ⟨y, hxy⟩, rfl⟩; exact ⟨x, by rcases hF _ _ hxy; exact hxy⟩
    · rintro ⟨x, hxy⟩; exact ⟨x, ⟨y, hxy⟩, hF _ _ hxy⟩

theorem sigma₁_replacement₂ {f : V → V → V} (hf : 𝚺ᴬ₁-Function₂ f) (s₁ s₂ : V) :
    ∃! t : V, ∀ y, y ∈ t ↔ ∃ x₁ ∈ s₁, ∃ x₂ ∈ s₂, y = f x₁ x₂ := by
  have : 𝚺ᴬ₁-Function₁ (fun x ↦ f (π₁ x) (π₂ x)) := by aesop (config := { terminal := true }) (rule_sets := [Definability])
  exact (existsUnique_congr (by
      intro t; apply forall_congr'; intro y; apply iff_congr (by rfl)
      simp only [mem_product_iff']
      constructor
      · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩; exact ⟨π₁ x, h₁, π₂ x, h₂, by rfl⟩
      · rintro ⟨x₁, h₁, x₂, h₂, rfl⟩; exact ⟨(pair (x₁) (x₂)), by simp [h₁, h₂]⟩)).mp
    (sigma₁_replacement this (s₁ ×ʰᶠ s₂))

/-! ### Image of HFS -/

noncomputable def hfsImage (f : V → V) [𝚺ᴬ₁-Function₁ f] (s : V) : V :=
  Classical.choose! (sigma₁_replacement (f := f) inferInstance s)


variable {L}

section hfsImage

variable {f : V → V} [𝚺ᴬ₁-Function₁ f]

lemma mem_hfsImage_iff {s y : V} : y ∈ hfsImage f s ↔ ∃ x ∈ s, y = f x :=
  Classical.choose!_spec (sigma₁_replacement (f := f) inferInstance s) y

lemma app_mem_hfsImage {p s : V} (h : p ∈ s) : f p ∈ hfsImage f s :=
  mem_hfsImage_iff.mpr ⟨p, h, rfl⟩

lemma hfsImage_subset_of_subset {s t : V} (h : s ⊆ t) : hfsImage f s ⊆ hfsImage f t := by
  intro y hy
  rcases mem_hfsImage_iff.mp hy with ⟨x, hx, rfl⟩
  exact app_mem_hfsImage (h hx)

@[simp] lemma mem_hfsImage_union {s t : V} :
    hfsImage f (s ∪ t) = hfsImage f s ∪ hfsImage f t := mem_ext <| by
  simp only [mem_hfsImage_iff, mem_cup_iff]; grind

@[simp] lemma mem_hfsImage_insert {x s : V} :
    hfsImage f (insert x s) = insert (f x) (hfsImage f s) := mem_ext <| by
  simp [mem_hfsImage_iff]

@[simp] lemma hfsImage_empty : hfsImage f (∅ : V) = ∅ := mem_ext <| by simp [mem_hfsImage_iff]

section

private lemma hfsImage_graph (t s : V) :
    t = hfsImage f s ↔ (∀ y ∈ t, ∃ x ∈ s, y = f x) ∧ (∀ x ∈ s, f x ∈ t) := by
  constructor
  · rintro rfl
    constructor
    · intro y hy; exact mem_hfsImage_iff.mp hy
    · intro x hx; exact mem_hfsImage_iff.mpr ⟨x, hx, rfl⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext; intro y; constructor
    · intro hy; exact mem_hfsImage_iff.mpr (h₁ y hy)
    · intro hy
      rcases mem_hfsImage_iff.mp hy with ⟨x, hx, rfl⟩
      exact h₂ x hx

noncomputable def hfsImage.graph (δ : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (ballIn (Semiterm.bvar 0) (bexsIn (Semiterm.bvar 2) (δ ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![])))))) (ballIn (Semiterm.bvar 1) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (δ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Mem.mem ![(Semiterm.bvar 0), (Semiterm.bvar 2)])))))

abbrev hfsImage.defined (f : V → V) [𝚺ᴬ₁-Function₁ f] (δ : 𝚺ᴬ₁.Semisentence 2)
    [𝚺ᴬ₁-Function₁ f via δ] :
    𝚺ᴬ₁-Function₁[V] (hfsImage f) via (hfsImage.graph δ) :=
  .mk fun v ↦ by simp [hfsImage.graph, hfsImage_graph]

abbrev hfsImage.definable (f : V → V) [𝚺ᴬ₁-Function₁ f] (δ : 𝚺ᴬ₁.Semisentence 2)
    [𝚺ᴬ₁-Function₁ f via δ] :
    𝚺ᴬ₁-Function₁[V] hfsImage f := (hfsImage.defined f δ).to_definable

end

end hfsImage

section fstIdx

noncomputable def fstIdx (p : V) : V := π₁ (p - 1)

@[simp] lemma fstIdx_le_self (p : V) : fstIdx p ≤ p :=
  le_trans (by simp [fstIdx]) (show p - 1 ≤ p by simp)

def _root_.FFL.FirstOrder.Arithmetic.fstIdxDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (subDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 1) :> (![]))))) (pi₁Def ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))

instance fstIdx_defined : 𝚺ᴬ₀-Function₁[V] fstIdx via fstIdxDef := .mk <| by
  intro v; simp [fstIdxDef, fstIdx]

instance fstIdx_definable : 𝚺ᴬ₀-Function₁[V] fstIdx := fstIdx_defined.to_definable

instance fstIdx_definable' (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₁[V] fstIdx := fstIdx_definable.of_zero

end fstIdx

section sndIdx

noncomputable def sndIdx (p : V) : V := π₂ (p - 1)

@[simp] lemma sndIdx_le_self (p : V) : sndIdx p ≤ p :=
  le_trans (by simp [sndIdx]) (show p - 1 ≤ p by simp)

def _root_.FFL.FirstOrder.Arithmetic.sndIdxDef : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Semiformula.bexsLTSucc (Semiterm.bvar 1) (@HWedge.hWedge _ _ _ Wedge.instHWedge (subDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> ((Semiterm.numeral 1) :> (![]))))) (pi₂Def ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> (![]))))))

instance sndIdx_defined : 𝚺ᴬ₀-Function₁[V] sndIdx via sndIdxDef :=
  .mk fun v ↦ by simp [sndIdxDef, sndIdx]

instance sndIdx_definable : 𝚺ᴬ₀-Function₁[V] sndIdx := sndIdx_defined.to_definable

instance sndIdx_definable' (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₁[V] sndIdx := sndIdx_definable.of_zero

end sndIdx

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Seq (from Vendor/Foundation/FirstOrder/Arithmetic/HFS/Seq.lean) -/


section
/-!

# Sequence

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def Seq (s : V) : Prop := IsMapping s ∧ ∃ l, domain s = under l

theorem Seq.isMapping {s : V} (h : Seq s) : IsMapping s := h.1

private lemma seq_iff (s : V) :
    Seq s ↔ IsMapping s ∧ ∃ l ≤ 2 * s, ∃ d ≤ 2 * s, d = domain s ∧ d = under l :=
  ⟨by rintro ⟨hs, l, h⟩
      exact ⟨hs, l, (by
      calc
        l ≤ domain s := by simp [h]
        _ ≤ 2 * s    := by simp), ⟨domain s , by simp,  rfl, h⟩⟩,
   by rintro ⟨hs, l, _, _, _, rfl, h⟩; exact ⟨hs, l, h⟩⟩

def _root_.FFL.FirstOrder.Arithmetic.seqDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (isMappingDef ⇜ ((Semiterm.bvar 0) :> (![]))) (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (domainDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (underDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))))

instance seq_defined : 𝚺ᴬ₀-Predicate (Seq : V → Prop) via seqDef := .mk <| by
  intro v; simp [seqDef, seq_iff, -existsAndEq]

instance seq_definable : 𝚺ᴬ₀-Predicate (Seq : V → Prop) := seq_defined.to_definable

instance seq_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Predicate (Seq : V → Prop) := seq_definable.of_zero

section

open Lean PrettyPrinter Delaborator

end

lemma lh_exists_uniq (s : V) : ∃! l, (Seq s → domain s = under l) ∧ (¬Seq s → l = 0) := by
  by_cases h : Seq s
  · rcases h with ⟨h, l, hl⟩
    exact ExistsUnique.intro l
      (by simp [show Seq s from ⟨h, l, hl⟩, hl])
      (by simp [show Seq s from ⟨h, l, hl⟩, hl])
  · simp [h]

noncomputable def lh (s : V) : V := Classical.choose! (lh_exists_uniq s)

lemma lh_prop (s : V) : (Seq s → domain s = under (lh s)) ∧ (¬Seq s → lh s = 0) :=
    Classical.choose!_spec (lh_exists_uniq s)

lemma lh_prop_of_not_seq {s : V} (h : ¬Seq s) : lh s = 0 := (lh_prop s).2 h

lemma Seq.domain_eq {s : V} (h : Seq s) : domain s = under (lh s) := (lh_prop s).1 h

@[simp] lemma lh_bound (s : V) : lh s ≤ 2 * s := by
  by_cases hs : Seq s
  · calc
      lh s ≤ under (lh s) := le_under _
      _    ≤ 2 * s        := by simp [←hs.domain_eq]
  · simp [lh_prop_of_not_seq hs]

private lemma lh_graph (l s : V) :
    l = lh s ↔ (Seq s → ∃ d ≤ 2 * s, d = domain s ∧ d = under l) ∧ (¬Seq s → l = 0) :=
  ⟨by
    rintro rfl
    by_cases Hs : Seq s <;> simp [Hs, ←Seq.domain_eq, lh_prop_of_not_seq], by
    rintro ⟨h, hn⟩
    by_cases Hs : Seq s
    · rcases h Hs with ⟨_, _, rfl, h⟩; simpa [h] using Hs.domain_eq
    · simp [lh_prop_of_not_seq Hs, hn Hs]⟩

def _root_.FFL.FirstOrder.Arithmetic.lhDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (seqDef ⇜ ((Semiterm.bvar 1) :> (![]))) (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (domainDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (underDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> (![]))))))) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (seqDef ⇜ ((Semiterm.bvar 1) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 0), (Semiterm.numeral 0)])))

instance lh_defined : 𝚺ᴬ₀-Function₁ (lh : V → V) via lhDef :=
  .mk fun v ↦ by simp [lhDef, -exists_eq_right_right, lh_graph]

instance lh_definable : 𝚺ᴬ₀-Function₁ (lh : V → V) := lh_defined.to_definable

instance lh_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (lh : V → V) := lh_definable.of_zero

instance : Bounded₁ (lh : V → V) := ⟨(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]), fun _ ↦ by simp⟩

lemma Seq.exists {s : V} (h : Seq s) {x : V} (hx : x < lh s) : ∃ y, (pair (x) (y)) ∈ s :=
    h.isMapping x (by simpa [h.domain_eq] using hx) |>.exists

lemma Seq.nth_exists_uniq {s : V} (h : Seq s) {x : V} (hx : x < lh s) : ∃! y, (pair (x) (y)) ∈ s :=
    h.isMapping x (by simpa [h.domain_eq] using hx)

noncomputable def Seq.nth {s : V} (h : Seq s) {x : V} (hx : x < lh s) : V :=
  Classical.choose! (h.nth_exists_uniq hx)

@[simp] lemma Seq.nth_mem {s : V} (h : Seq s) {x : V} (hx : x < lh s) :
    (pair (x) (h.nth hx)) ∈ s := Classical.choose!_spec (h.nth_exists_uniq hx)

lemma Seq.nth_uniq {s : V} (h : Seq s) {x y : V} (hx : x < lh s) (hy : (pair (x) (y)) ∈ s) : y = h.nth hx :=
    (h.nth_exists_uniq hx).unique hy (by simp)

@[simp] lemma Seq.nth_lt {s : V} (h : Seq s) {x} (hx : x < lh s) : h.nth hx < s :=
    lt_of_mem_rng (h.nth_mem hx)

lemma Seq.lh_eq_of {s : V} (H : Seq s) {l} (h : domain s = under l) : lh s = l := by
  simpa [H.domain_eq] using h

lemma Seq.lt_lh_iff {s : V} (h : Seq s) {i} : i < lh s ↔ i ∈ domain s := by simp [h.domain_eq]

lemma Seq.lt_lh_of_mem {s : V} (h : Seq s) {i x} (hix : (pair (i) (x)) ∈ s) : i < lh s := by
  simpa [h.lt_lh_iff, mem_domain_iff] using ⟨x, hix⟩

noncomputable def seqCons (s x : V) : V := insert (pair (lh s) (x)) s

section znth

theorem znth_existsUnique (s i : V) :
    ∃! x, (Seq s ∧ i < lh s → (pair (i) (x)) ∈ s) ∧ (¬(Seq s ∧ i < lh s) → x = 0) := by
  by_cases h : Seq s ∧ i < lh s
  · simpa [h] using h.1.nth_exists_uniq h.2
  · simp [h]

noncomputable def znth (s i : V) : V := Classical.choose! (znth_existsUnique s i)

protected lemma Seq.znth {s i : V} (h : Seq s) (hi : i < lh s) : (pair (i) (znth s i)) ∈ s :=
    Classical.choose!_spec (znth_existsUnique s i) |>.1 ⟨h, hi⟩

lemma Seq.znth_eq_of_mem {s i x : V} (h : Seq s) (hi : (pair (i) (x)) ∈ s) : znth s i = x :=
  h.isMapping.uniq (h.znth (h.lt_lh_of_mem hi)) hi

lemma znth_prop_not {s i : V} (h : ¬Seq s ∨ lh s ≤ i) : znth s i = 0 :=
  Classical.choose!_spec (znth_existsUnique s i) |>.2 (by simpa [-not_and, not_and_or] using h)

def _root_.FFL.FirstOrder.Arithmetic.znthDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lhDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HWedge.hWedge _ _ _ Wedge.instHWedge (seqDef.val ⇜ ((Semiterm.bvar 2) :> (![]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 3), (Semiterm.bvar 0)])) (memRelOpr.operator ![(Semiterm.bvar 2), (Semiterm.bvar 3), (Semiterm.bvar 1)])) (@HArrow.hArrow _ _ _ Arrow.instHArrow (@HTilde.hTilde _ _ Tilde.instHTilde (@HWedge.hWedge _ _ _ Wedge.instHWedge (seqDef.val ⇜ ((Semiterm.bvar 2) :> (![]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.bvar 3), (Semiterm.bvar 0)]))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.Eq.eq ![(Semiterm.bvar 1), (Semiterm.numeral 0)])))))

private lemma znth_graph {x s i : V} :
    (∃ l ≤ 2 * s, l = lh s ∧ (Seq s ∧ i < l → (pair (i) (x)) ∈ s) ∧ (¬(Seq s ∧ i < l) → x = 0)) ↔
      x = znth s i := by
  simp [znth, Classical.choose!_eq_iff_right]

instance znth_defined : 𝚺ᴬ₀-Function₂ (znth : V → V → V) via znthDef := .mk fun v ↦ by
  simpa [znthDef, -not_and, not_and_or] using znth_graph (V := V)

instance znth_definable : 𝚺ᴬ₀-Function₂ (znth : V → V → V) := znth_defined.to_definable

instance znth_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (znth : V → V → V) := znth_definable.of_zero

end znth

-- infixr:67 " ::ˢ " => seqCons

infixr:67 " ⁀' " => seqCons

@[simp] lemma seq_empty : Seq (∅ : V) := ⟨by simp, 0, by simp⟩

@[simp] lemma lh_empty : lh (∅ : V) = 0 := by
  have : under (lh ∅ : V) = under 0 := by
    simpa using Eq.symm <| Seq.domain_eq (V := V) (s := ∅) (by simp)
  exact under_inj.mp this

lemma Seq.isempty_of_lh_eq_zero {s : V} (Hs : Seq s) (h : lh s = 0) : s = ∅ := by
  simpa [h] using Hs.domain_eq

@[simp] lemma Seq.subset_seqCons (s x : V) : s ⊆ s ⁀' x := by simp [seqCons]

lemma Seq.lt_seqCons {s} (hs : Seq s) (x : V) : s < s ⁀' x :=
  lt_iff_le_and_ne.mpr <| ⟨le_of_subset <| by simp, by
    simp only [seqCons, ne_eq]; intro A
    have : (pair (lh s) (x)) ∈ s := by simpa [←A] using mem_insert (pair (lh s) (x)) s
    simpa using hs.lt_lh_of_mem this⟩

@[simp] lemma Seq.mem_seqCons (s x : V) : (pair (lh s) (x)) ∈ s ⁀' x := by simp [seqCons]

protected lemma Seq.seqCons {s : V} (h : Seq s) (x : V) : Seq (s ⁀' x) :=
  ⟨h.isMapping.insert (by simp [h.domain_eq]), lh s + 1, by simp [seqCons, h.domain_eq]⟩

@[simp] lemma Seq.lh_seqCons (x : V) {s} (h : Seq s) : lh (s ⁀' x) = lh s + 1 := by
  have : under (lh s + 1) = under (lh (s ⁀' x)) := by
    simpa [seqCons, h.domain_eq] using (h.seqCons x).domain_eq
  exact Eq.symm <| under_inj.mp this

lemma mem_seqCons_iff {i x z s : V} : (pair (i) (x)) ∈ s ⁀' z ↔ (i = lh s ∧ x = z) ∨ (pair (i) (x)) ∈ s := by
  simp [seqCons]

@[simp] lemma lh_mem_seqCons (s z : V) : (pair (lh s) (z)) ∈ s ⁀' z := by simp [seqCons]

@[simp] lemma lh_mem_seqCons_iff {s x z : V} (H : Seq s) : (pair (lh s) (x)) ∈ s ⁀' z ↔ x = z := by
  suffices (pair (lh s) (x)) ∈ s → x = z by simpa [seqCons]
  intro h; have := H.lt_lh_of_mem h; simp at this

lemma Seq.mem_seqCons_iff_of_lt {s x z i : V} (hi : i < lh s) : (pair (i) (x)) ∈ s ⁀' z ↔ (pair (i) (x)) ∈ s := by
  suffices i = lh s → x = z → (pair (i) (x)) ∈ s by simpa [seqCons, hi]
  rintro rfl; simp at hi

@[simp] lemma lh_not_mem {s} (Ss : Seq s) (x : V) : (pair (lh s) (x)) ∉ s := fun h ↦ by
  have := Ss.lt_lh_of_mem h; simp at this

section

lemma seqCons_graph (t x s : V) :
    t = s ⁀' x ↔ ∃ l ≤ 2 * s, l = lh s ∧ ∃ p ≤ (2 * s + x + 1)^2, p = (pair (l) (x)) ∧ t = insert p s :=
  ⟨by rintro rfl
      exact ⟨lh s, by simp, rfl, (pair (lh s) (x)),
        le_trans (pair_le_pair_left (by simp) x) (pair_polybound (2 * s) x), rfl, by rfl⟩,
   by rintro ⟨l, _, rfl, p, _, rfl, rfl⟩; rfl⟩

def _root_.FFL.FirstOrder.Arithmetic.seqConsDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lhDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.bexsLTSucc ((Semiterm.Operator.npow _ 2).operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Add.add.operator ![(Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 2)]), (Semiterm.bvar 3)]), (Semiterm.numeral 1)])]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (pairDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 4) :> (![]))))) (insertDef ⇜ ((Semiterm.bvar 2) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))))

instance seqCons_defined : 𝚺ᴬ₀-Function₂ (seqCons : V → V → V) via seqConsDef :=
  .mk fun v ↦ by simp [seqConsDef, seqCons_graph]

instance seqCons_definable : 𝚺ᴬ₀-Function₂ (seqCons : V → V → V) := seqCons_defined.to_definable

instance seqCons_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (seqCons : V → V → V) := seqCons_definable.of_zero

@[simp] lemma natCast_empty : ((∅ : ℕ) : V) = ∅ := by simp [emptyset_def]

lemma seqCons_absolute (s a : ℕ) : ((s ⁀' a : ℕ) : V) = (s : V) ⁀' (a : V) := by
  simpa using DefinedFunction.sigmaZero_absolute_func V seqCons_defined seqCons_defined ![s, a]

end

lemma Seq.restr {s : V} (H : Seq s) {i : V} (hi : i ≤ lh s) : Seq (s ↾ under i) :=
  ⟨H.isMapping.restr (under i), i, domain_restr_of_subset_domain (by simp [H.domain_eq, hi])⟩

@[simp] lemma Seq.restr_lh {s : V} (H : Seq s) {i : V} (hi : i ≤ lh s) : lh (s ↾ under i) = i :=
  (H.restr hi).lh_eq_of (domain_restr_of_subset_domain <| by simp [H.domain_eq, hi])

@[simp] lemma domain_bitRemove_of_isMapping_of_mem {x y s : V}
    (hs : IsMapping s) (hxy : (pair (x) (y)) ∈ s) :
    domain (bitRemove (pair (x) (y)) s) = bitRemove x (domain s) := by
  suffices ∀ x₁, (∃ y₁, (x₁ = x → y₁ ≠ y) ∧ (pair (x₁) (y₁)) ∈ s) ↔ x₁ ≠ x ∧ ∃ y, (pair (x₁) (y)) ∈ s by
    apply mem_ext; simpa [mem_domain_iff]
  intro x₁
  constructor
  · rintro ⟨y₁, hy₁, hx₁y₁⟩; exact ⟨by rintro rfl; exact hy₁ rfl (hs.uniq hx₁y₁ hxy), y₁, hx₁y₁⟩
  · intro ⟨hx, y₁, hx₁y₁⟩
    exact ⟨y₁, by intro _; contradiction, hx₁y₁⟩

lemma Seq.eq_of_eq_of_subset {s₁ s₂ : V} (H₁ : Seq s₁) (H₂ : Seq s₂)
    (hl : lh s₁ = lh s₂) (h : s₁ ⊆ s₂) : s₁ = s₂ := by
  apply mem_ext; intro u
  constructor
  · intro hu; exact h hu
  · intro hu
    have : π₁ u < lh s₁ := by
      simpa [hl] using H₂.lt_lh_of_mem (show (pair (π₁ u) (π₂ u)) ∈ s₂ from by simpa using hu)
    have : ∃ y, (pair (π₁ u) (y)) ∈ s₁ := H₁.exists this
    rcases this with ⟨y, hy⟩
    have : y = π₂ u := H₂.isMapping.uniq (h hy) (show (pair (π₁ u) (π₂ u)) ∈ s₂ from by simpa using hu)
    rcases this with rfl
    simpa using hy

lemma subset_pair {s t : V} (h : ∀ i x, (pair (i) (x)) ∈ s → (pair (i) (x)) ∈ t) : s ⊆ t := by
  intro u hu
  simpa using h (π₁ u) (π₂ u) (by simpa using hu)

lemma Seq.lh_ext {s₁ s₂ : V} (H₁ : Seq s₁) (H₂ : Seq s₂) (h : lh s₁ = lh s₂)
    (H : ∀ i x₁ x₂, (pair (i) (x₁)) ∈ s₁ → (pair (i) (x₂)) ∈ s₂ → x₁ = x₂) : s₁ = s₂ :=
  H₁.eq_of_eq_of_subset H₂ h <| subset_pair <| by
      intro i x hx
      have hi : i < lh s₂ := by simpa [← h] using H₁.lt_lh_of_mem hx
      rcases H i _ _ hx (H₂.nth_mem hi)
      simp

@[simp] lemma Seq.seqCons_ext {a₁ a₂ s₁ s₂ : V} (H₁ : Seq s₁) (H₂ : Seq s₂) :
    s₁ ⁀' a₁ = s₂ ⁀' a₂ ↔ a₁ = a₂ ∧ s₁ = s₂ :=
  ⟨by intro h
      have hs₁s₂ : lh s₁ = lh s₂ := by simpa [H₁, H₂] using congr_arg lh h
      have hs₁ : (pair (lh s₁) (a₁)) ∈ s₂ ⁀' a₂ := by simpa [h] using lh_mem_seqCons s₁ a₁
      have hs₂ : (pair (lh s₁) (a₂)) ∈ s₂ ⁀' a₂ := by simp [hs₁s₂]
      have ha₁a₂ : a₁ = a₂ := (H₂.seqCons a₂).isMapping.uniq hs₁ hs₂
      have : s₁ ⊆ s₂ := subset_pair <| by
        intro i x hix
        have : i = lh s₂ ∧ x = a₂ ∨ (pair (i) (x)) ∈ s₂ := by
          simpa [mem_seqCons_iff, h] using Seq.subset_seqCons s₁ a₁ hix
        rcases this with (⟨rfl, rfl⟩ | hix₂)
        · have := H₁.lt_lh_of_mem hix; simp [hs₁s₂] at this
        · assumption
      exact ⟨ha₁a₂, H₁.eq_of_eq_of_subset H₂ hs₁s₂ this⟩,
   by rintro ⟨rfl, rfl⟩; rfl⟩

/-- TODO: move to Lemmata.lean -/
lemma ne_zero_iff_one_le {a : V} : a ≠ 0 ↔ 1 ≤ a :=
    Iff.trans pos_iff_ne_zero.symm (pos_iff_one_le (a := a))

lemma Seq.cases_iff {s : V} : Seq s ↔ s = ∅ ∨ ∃ x s', Seq s' ∧ s = s' ⁀' x := ⟨fun h ↦ by
  by_cases hs : lh s = 0
  · left
    simpa [hs] using h.domain_eq
  · right
    let i := lh s - 1
    have hi : i < lh s := pred_lt_self_of_pos (pos_iff_ne_zero.mpr hs)
    have lhs_eq : lh s = i + 1 := Eq.symm <| tsub_add_cancel_of_le <| ne_zero_iff_one_le.mp hs
    let s' := bitRemove (pair (i) (h.nth hi)) s
    have his : (pair (i) (h.nth hi)) ∈ s := h.nth_mem hi
    have hdoms' : domain s' = under i := by
      simp only [domain_bitRemove_of_isMapping_of_mem h.isMapping his, h.domain_eq, s']
      apply mem_ext
      simpa [lhs_eq, and_or_left] using fun j hj ↦ ne_of_lt hj
    have hs' : Seq s' := ⟨ h.isMapping.of_subset (by simp [s']), i, hdoms' ⟩
    have hs'i : lh s' = i := by simpa [hs'.domain_eq] using hdoms'
    exact ⟨h.nth hi, s', hs', mem_ext <| fun v ↦ by
      simp only [seqCons, hs'i, mem_bitInsert_iff]
      simp [s']
      by_cases hv : v = (pair (i) (h.nth hi)) <;> simp [hv]⟩,
  by  rintro (rfl | ⟨x, s', hs', rfl⟩)
      · simp
      · exact hs'.seqCons x⟩

alias ⟨Seq.cases, _⟩ := Seq.cases_iff

@[elab_as_elim]
theorem seq_induction (Γ) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
  (hnil : P ∅) (hcons : ∀ s x, Seq s → P s → P (s ⁀' x)) :
    ∀ {s : V}, Seq s → P s := by
  intro s sseq
  induction s using ISigma1.order_induction
  · exact Γ
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case ind s ih =>
    have : s = ∅ ∨ ∃ x s', Seq s' ∧ s = s' ⁀' x := sseq.cases
    rcases this with (rfl | ⟨x, s, hs, rfl⟩)
    · exact hnil
    · exact hcons s x hs (ih s (hs.lt_seqCons x) hs)

/-- `((seqCons (seqCons (seqCons (seqCons ∅ x) y) z) ...))` notation for `Seq` -/
@[simp] lemma singleton_seq (x : V) : Seq ((seqCons ∅ x)) := by apply Seq.seqCons; simp

@[simp] lemma doubleton_seq (x y : V) : Seq ((seqCons (seqCons ∅ x) y)) := by apply Seq.seqCons; simp

@[simp] lemma mem_singleton_seq_iff (x y : V) : (pair (0) (x)) ∈ ((seqCons ∅ y)) ↔ x = y := by simp [mem_seqCons_iff]

section

def _root_.FFL.FirstOrder.Arithmetic.mkSeq₁Def : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (seqConsDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 1) :> (![])))))

private theorem specialize_zero (φ : 𝚺ᴬ₀.Semisentence 3) (f : V → V → V)
    (hf : 𝚺ᴬ₀-Function₂ f via φ) :
    𝚺ᴬ₀-Function₁ (fun x ↦ f 0 x) via (.mkSigma (φ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.numeral 0) :> ((Semiterm.bvar 1) :> (![]))))) : 𝚺ᴬ₀.Semisentence 2) :=
  .mk fun v ↦ by
    have h := hf.defined ![v 0, (0 : V), v 1]
    simpa [Semiformula.eval_substs, Matrix.comp_vecCons', Matrix.constant_eq_singleton] using h

instance mkSeq₁_defined : 𝚺ᴬ₀-Function₁ (fun x : V ↦ ((seqCons ∅ x))) via mkSeq₁Def :=
  specialize_zero seqConsDef seqCons seqCons_defined

instance mkSeq₁_definable : 𝚺ᴬ₀-Function₁ (fun x : V ↦ ((seqCons ∅ x))) := mkSeq₁_defined.to_definable

instance mkSeq₁_definable' (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    Γ-Function₁ (fun x : V ↦ ((seqCons ∅ x))) := mkSeq₁_definable.of_zero

def _root_.FFL.FirstOrder.Arithmetic.mkSeq₂Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (mkSeq₁Def ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (seqConsDef ⇜ ((Semiterm.bvar 1) :> ((Semiterm.bvar 0) :> ((Semiterm.bvar 3) :> (![])))))))

instance mkSeq₂_defined : 𝚺ᴬ₁-Function₂ (fun x y : V ↦ ((seqCons (seqCons ∅ x) y))) via mkSeq₂Def :=
  .mk fun v ↦ by simp [mkSeq₂Def]

instance mkSeq₂_definable : 𝚺ᴬ₁-Function₂ (fun x y : V ↦ ((seqCons (seqCons ∅ x) y))) := mkSeq₂_defined.to_definable

instance mkSeq₂_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (fun x y : V ↦ ((seqCons (seqCons ∅ x) y))) :=
  mkSeq₂_definable.of_sigmaOne

end

theorem sigmaOne_skolem_seq {R : V → V → Prop} (hP : 𝚺ᴬ₁-Relation R) {l}
    (H : ∀ x < l, ∃ y, R x y) : ∃ s, Seq s ∧ lh s = l ∧ ∀ i x, (pair (i) (x)) ∈ s → R i x := by
  rcases sigmaOne_skolem hP (show ∀ x ∈ under l, ∃ y, R x y by simpa using H) with ⟨s, ms, sdom, h⟩
  have : Seq s := ⟨ms, l, sdom⟩
  exact ⟨s, this, by simpa [this.domain_eq] using sdom, h⟩

theorem sigmaOne_skolem_seq! {R : V → V → Prop} (hP : 𝚺ᴬ₁-Relation R) {l}
    (H : ∀ x < l, ∃! y, R x y) : ∃! s, Seq s ∧ lh s = l ∧ ∀ i x, (pair (i) (x)) ∈ s → R i x := by
  have : ∀ x < l, ∃ y, R x y := fun x hx ↦ (H x hx).exists
  rcases sigmaOne_skolem_seq hP this with ⟨s, Ss, rfl, hs⟩
  exact ExistsUnique.intro s ⟨Ss, rfl, hs⟩ (by
    rintro s' ⟨Ss', hss', hs'⟩
    exact Seq.lh_ext Ss' Ss hss'
      (fun i x₁ x₂ h₁ h₂ ↦ H i (Ss.lt_lh_of_mem h₂) |>.unique (hs' i x₁ h₁) (hs i x₂ h₂)))

section seqToVec

noncomputable def vecToSeq : {n : ℕ} → (Fin n → V) → V
  | 0,     _ => ∅
  | n + 1, v => vecToSeq (v ·.castSucc) ⁀' v (Fin.last n)

@[simp] lemma vecToSeq_nil : vecToSeq ![] = (∅ : V) := by simp [vecToSeq]

@[simp] lemma vecToSeq_vecCons {n} (v : Fin n → V) (a : V) :
    vecToSeq (v <: a) = vecToSeq v ⁀' a := by simp [vecToSeq]

@[simp] lemma vecToSeq_seq {n} (v : Fin n → V) : Seq (vecToSeq v) := by
  induction n with
  | zero => simp [vecToSeq]
  | succ n ih => exact (ih _).seqCons _

@[simp] lemma lh_vecToSeq {n} (v : Fin n → V) : lh (vecToSeq v) = n := by
  induction n with
  | zero => simp [vecToSeq]
  | succ n ih => simp [vecToSeq, *]

lemma mem_vectoSeq {n : ℕ} (v : Fin n → V) (i : Fin n) : (pair ((i : V)) (v i)) ∈ vecToSeq v := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => simp [vecToSeq, mem_seqCons_iff]
    | cast i => simpa [vecToSeq, mem_seqCons_iff] using Or.inr <| ih (v ·.castSucc) i

end seqToVec

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.PRF (from Vendor/Foundation/FirstOrder/Arithmetic/HFS/PRF.lean) -/


section
/-!

# Primitive Recursive Functions in $\mathsf{I} \Sigma_1$

This contains a wrapper `Blueprint` for constructing functions by primitive recursion.

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace PR

structure Blueprint (k : ℕ) where
  /-- `p.zero.Evalb (z :> v)` states that `z` is the value at `0`. Equivalently, `z = c.zero v`. -/
  zero : 𝚺ᴬ₁.Semisentence (k + 1)
  /-- `p.succ.Evalb (u :> z :> i :> v)` states that `u` is the value at `i + 1`, where
  `z` is the value at `i`. Equivalently, `u = c.succ v i z`. -/
  succ : 𝚺ᴬ₁.Semisentence (k + 3)

def Blueprint.cseqDef {k : ℕ} (p : Blueprint k) : 𝚺ᴬ₁.Semisentence (k + 1) := .mkSigma
  (@HWedge.hWedge _ _ _ Wedge.instHWedge (seqDef.val ⇜ ((Semiterm.bvar 0) :> (![]))) (@HWedge.hWedge _ _ _ Wedge.instHWedge (Semiformula.bexsLT (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge (p.zero ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 2)))) (memRelOpr.operator ![(Semiterm.bvar 1), (Semiterm.numeral 0), (Semiterm.bvar 0)]))) (Semiformula.ballLT (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 0)]) (@HArrow.hArrow _ _ _ Arrow.instHArrow (Semiformula.bexsLTSucc (Semiterm.Operator.Mul.mul.operator ![(Semiterm.numeral 2), (Semiterm.bvar 1)]) (@HWedge.hWedge _ _ _ Wedge.instHWedge (lhDef ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 2) :> (![])))) (Semiformula.Operator.operator FFL.FirstOrder.Semiformula.Operator.LT.lt ![(Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 1), (Semiterm.numeral 1)]), (Semiterm.bvar 0)]))) (Semiformula.ballLT (Semiterm.bvar 1) (@HArrow.hArrow _ _ _ Arrow.instHArrow (memRelOpr.operator ![(Semiterm.bvar 2), (Semiterm.bvar 1), (Semiterm.bvar 0)]) (Semiformula.bexsLT (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge (p.succ ⇜ ((Semiterm.bvar 0) :> ((Semiterm.bvar 1) :> ((Semiterm.bvar 2) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 4)))))) (memRelOpr.operator ![(Semiterm.bvar 3), (Semiterm.Operator.Add.add.operator ![(Semiterm.bvar 2), (Semiterm.numeral 1)]), (Semiterm.bvar 0)])))))))))

def Blueprint.resultDef {k : ℕ} (p : Blueprint k) : 𝚺ᴬ₁.Semisentence (k + 2) := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge (p.cseqDef ⇜ ((Semiterm.bvar 0) :> (fun x ↦ Semiterm.bvar (FFL.FirstOrder.BinderNotation.finSuccItr x 3)))) (memRelOpr.operator ![(Semiterm.bvar 0), (Semiterm.bvar 2), (Semiterm.bvar 1)])))

def Blueprint.resultDeltaDef {k : ℕ} (p : Blueprint k) : 𝚫ᴬ₁.Semisentence (k + 2) :=
  p.resultDef.graphDelta

variable (V)

structure Construction {k : ℕ} (p : Blueprint k) where
  /-- `c.zero v` is the value at `0`. -/
  zero : (Fin k → V) → V
  /-- `c.succ v i z` is the value at `i + 1`, where `z` is the value at `i`. -/
  succ : (Fin k → V) → V → V → V
  zero_defined : 𝚺ᴬ₁.DefinedFunction zero p.zero
  succ_defined : 𝚺ᴬ₁.DefinedFunction (fun v ↦ succ (v ·.succ.succ) (v 1) (v 0)) p.succ

variable {V}

namespace Construction

variable {k : ℕ} {p : Blueprint k} (c : Construction V p) (v : Fin k → V)

def CSeq (s : V) : Prop :=
  Seq s ∧ (pair (0) (c.zero v)) ∈ s ∧ ∀ i < lh s - 1, ∀ z, (pair (i) (z)) ∈ s → (pair (i + 1) (c.succ v i z)) ∈ s

private lemma cseq_iff (s : V) : c.CSeq v s ↔
    Seq s
    ∧ (∃ z < s, z = c.zero v ∧ (pair (0) (z)) ∈ s)
    ∧ (∀ i < 2 * s,
      (∃ l ≤ 2 * s, l = lh s ∧ i + 1 < l) → ∀ z < s, (pair (i) (z)) ∈ s →
        ∃ u < s, u = c.succ v i z ∧ (pair (i + 1) (u)) ∈ s) :=
  ⟨by rintro ⟨Hs, hz, hs⟩
      exact ⟨Hs, ⟨c.zero v, lt_of_mem_rng hz, rfl, hz⟩, fun i _ hi z _ hiz ↦
      ⟨c.succ v i z, by
        have := hs i (by rcases hi with ⟨l, _, rfl, hl⟩; simp [lt_tsub_iff_right, hl]) z hiz
        exact ⟨lt_of_mem_rng this, rfl, this⟩⟩⟩,
   by rintro ⟨Hs, ⟨z, _, rfl, hz⟩, h⟩
      exact ⟨Hs, hz, fun i hi z hiz ↦ by
        rcases h i
          (lt_of_lt_of_le hi (by simpa using le_trans (lh_bound _) (by simp)))
          ⟨lh s, by simp, rfl, by simpa [lt_tsub_iff_right] using hi⟩ z
          (lt_of_mem_rng hiz) hiz with ⟨_, _, rfl, h⟩
        exact h⟩⟩

lemma cseq_defined : 𝚺ᴬ₁.Defined (fun v ↦ c.CSeq (v ·.succ) (v 0) : (Fin (k + 1) → V) → Prop)
    p.cseqDef := .mk fun v ↦ by
  simp [Blueprint.cseqDef, cseq_iff, c.zero_defined.iff, c.succ_defined.iff]

@[simp] lemma cseq_defined_iff (v : Fin (k + 1) → V) :
    p.cseqDef.val.Evalb v ↔ c.CSeq (v ·.succ) (v 0) := c.cseq_defined.iff

variable {c v}

/-! ## Helper lemmas for `Cseq`s -/

namespace CSeq

variable {s : V}

lemma seq (h : c.CSeq v s) : Seq s := h.1

lemma zero (h : c.CSeq v s) : (pair (0) (c.zero v)) ∈ s := h.2.1

lemma succ (h : c.CSeq v s) : ∀ i < lh s - 1, ∀ z, (pair (i) (z)) ∈ s → (pair (i + 1) (c.succ v i z)) ∈ s := h.2.2

lemma unique {s₁ s₂ : V} (H₁ : c.CSeq v s₁) (H₂ : c.CSeq v s₂) (h₁₂ : lh s₁ ≤ lh s₂) {i}
    (hi : i < lh s₁) {z₁ z₂} :
    (pair (i) (z₁)) ∈ s₁ → (pair (i) (z₂)) ∈ s₂ → z₁ = z₂ := by
  revert z₁ z₂
  suffices ∀ z₁ < s₁, ∀ z₂ < s₂, (pair (i) (z₁)) ∈ s₁ → (pair (i) (z₂)) ∈ s₂ → z₁ = z₂
  by intro z₁ z₂ hz₁ hz₂; exact this z₁ (lt_of_mem_rng hz₁) z₂ (lt_of_mem_rng hz₂) hz₁ hz₂
  intro z₁ hz₁ z₂ hz₂ h₁ h₂
  induction i using ISigma1.sigma1_succ_induction generalizing z₁ z₂
  · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    have : z₁ = c.zero v := H₁.seq.isMapping.uniq h₁ H₁.zero
    have : z₂ = c.zero v := H₂.seq.isMapping.uniq h₂ H₂.zero
    simp_all
  case succ i ih =>
    have hi' : i < lh s₁ := lt_of_le_of_lt (by simp) hi
    let z' := H₁.seq.nth hi'
    have ih₁ : (pair (i) (z')) ∈ s₁ := H₁.seq.nth_mem hi'
    have ih₂ : (pair (i) (z')) ∈ s₂ := by
      have : z' = H₂.seq.nth (lt_of_lt_of_le hi' h₁₂) :=
        ih hi' z' (by simp [z']) (H₂.seq.nth (lt_of_lt_of_le hi' h₁₂))
          (by simp) (by simp [z']) (by simp)
      simp [this]
    have h₁' : (pair (i + 1) (c.succ v i z')) ∈ s₁ := H₁.succ i (by simp [lt_tsub_iff_right, hi]) z' ih₁
    have h₂' : (pair (i + 1) (c.succ v i z')) ∈ s₂ :=
      H₂.succ i (by simpa [lt_tsub_iff_right] using lt_of_lt_of_le hi h₁₂) z' ih₂
    have e₁ : z₁ = c.succ v i z' := H₁.seq.isMapping.uniq h₁ h₁'
    have e₂ : z₂ = c.succ v i z' := H₂.seq.isMapping.uniq h₂ h₂'
    simp [e₁, e₂]

lemma initial : c.CSeq v (seqCons ∅ (c.zero v)) :=
  ⟨by simp, by simp [seqCons], by simp⟩

lemma successor {s l z : V} (Hs : c.CSeq v s) (hl : l + 1 = lh s) (hz : (pair (l) (z)) ∈ s) :
    c.CSeq v (s ⁀' c.succ v l z) :=
  ⟨ Hs.seq.seqCons _, by simp [seqCons, Hs.zero], by
    simp only [Hs.seq.lh_seqCons, add_tsub_cancel_right]
    intro i hi w hiw
    have hiws : (pair (i) (w)) ∈ s := by
      rcases show i = lh s ∧ w = c.succ v l z ∨ (pair (i) (w)) ∈ s by
        simpa [mem_seqCons_iff] using hiw with (⟨rfl, rfl⟩ | h)
      · simp at hi
      · assumption
    have : i ≤ l := by simpa [←hl, lt_succ_iff_le] using hi
    rcases this with (rfl | hil)
    · have : w = z := Hs.seq.isMapping.uniq hiws hz
      simp [this, hl]
    · simp only [mem_seqCons_iff]; right
      exact Hs.succ i (by simp [←hl, hil]) w hiws ⟩

end CSeq

/-! ## Result of primitive recursion -/

variable (c v)

open Classical in
lemma CSeq.exists (l : V) : ∃ s, c.CSeq v s ∧ l + 1 = lh s := by
  induction l using ISigma1.sigma1_succ_induction
  · apply Bounding.HierarchySymbol.Definable.exs
    apply Bounding.HierarchySymbol.Definable.and
    · exact ⟨p.cseqDef.rew (Rew.embSubsts <| #0 :> fun i ↦ &(v i)), by
         intro w; simpa [Matrix.comp_vecCons''] using! c.cseq_defined_iff (w 0 :> v)⟩
    · aesop (config := { terminal := true }) (rule_sets := [Definability])
  case zero =>
    exact ⟨(seqCons ∅ (c.zero v)), CSeq.initial, by simp⟩
  case succ l ih =>
    rcases ih with ⟨s, Hs, hls⟩
    have hl : l < lh s := by simp [←hls]
    have : ∃ z, (pair (l) (z)) ∈ s := Hs.seq.exists hl
    rcases this with ⟨z, hz⟩
    exact ⟨s ⁀' c.succ v l z, Hs.successor hls hz, by simp [Hs.seq, hls]⟩

lemma cSeq_result_existsUnique (l : V) : ∃! z, ∃ s, c.CSeq v s ∧ l + 1 = lh s ∧ (pair (l) (z)) ∈ s := by
  rcases CSeq.exists c v l with ⟨s, Hs, h⟩
  have : ∃ z, (pair (l) (z)) ∈ s := Hs.seq.exists (show l < lh s from by simp [←h])
  rcases this with ⟨z, hz⟩
  exact ExistsUnique.intro z ⟨s, Hs, h, hz⟩ (by
    rintro z' ⟨s', Hs', h', hz'⟩
    exact Eq.symm <| Hs.unique Hs' (by simp [←h, ←h']) (show l < lh s from by simp [←h]) hz hz')

noncomputable def result (u : V) : V := Classical.choose! (c.cSeq_result_existsUnique v u)

lemma result_spec (u : V) : ∃ s, c.CSeq v s ∧ u + 1 = lh s ∧ (pair (u) (c.result v u)) ∈ s :=
  Classical.choose!_spec (c.cSeq_result_existsUnique v u)

@[simp] theorem result_zero : c.result v 0 = c.zero v := by
  rcases c.result_spec v 0 with ⟨s, Hs, _, h0⟩
  exact Hs.seq.isMapping.uniq h0 Hs.zero

@[simp] theorem result_succ (u : V) : c.result v (u + 1) = c.succ v u (c.result v u) := by
  rcases c.result_spec v u with ⟨s, Hs, hk, h⟩
  have : CSeq c v (s ⁀' c.succ v u (result c v u) ) := Hs.successor hk h
  exact Eq.symm
    <| Classical.choose_uniq (c.cSeq_result_existsUnique v (u + 1))
    ⟨_, this, by simp [Hs.seq, hk], by simp [hk]⟩

lemma result_graph (z u : V) : z = c.result v u ↔ ∃ s, c.CSeq v s ∧ (pair (u) (z)) ∈ s :=
  ⟨by rintro rfl
      rcases c.result_spec v u with ⟨s, Hs, _, h⟩
      exact ⟨s, Hs, h⟩,
   by rintro ⟨s, Hs, h⟩
      rcases c.result_spec v u with ⟨s', Hs', hu, h'⟩
      exact Eq.symm <| Hs'.unique Hs
        (by simpa [←hu, succ_le_iff_lt] using Hs.seq.lt_lh_iff.mpr (mem_domain_of_pair_mem h))
        (by simp [←hu]) h' h⟩

set_option linter.flexible false in
lemma result_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) p.resultDef := .mk fun v ↦ by
  simp [Blueprint.resultDef, result_graph, c.cseq_defined_iff]

lemma result_defined_delta : 𝚫ᴬ₁.DefinedFunction
    (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) p.resultDeltaDef :=
  c.result_defined.graph_delta

@[simp] lemma result_defined_iff (v : Fin (k + 2) → V) :
    p.resultDef.val.Evalb v ↔ v 0 = c.result (v ·.succ.succ) (v 1) :=
  c.result_defined.iff

instance result_definable : 𝚺ᴬ₁.DefinableFunction
    (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) :=
  c.result_defined.to_definable

instance result_definable_delta₁ : 𝚫ᴬ₁.DefinableFunction
    (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) :=
  c.result_defined_delta.to_definable

attribute [irreducible] Blueprint.resultDef

end Construction

end PR

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: ModelPrimitiveRecursion (from ProofSources/ModelPrimitiveRecursion.lean) -/
section
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
namespace ZFR.ArithmeticRepresentation

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

end ZFR.ArithmeticRepresentation
end


