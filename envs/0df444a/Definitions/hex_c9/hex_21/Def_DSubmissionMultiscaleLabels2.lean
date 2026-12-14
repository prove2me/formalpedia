-- Prove2me | Definitions.hex_c9.hex_21.Def_DSubmissionMultiscaleLabels2
-- name    : DSubmissionMultiscaleLabels2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:41:06.915127+00:00
-- url     : https://prove2.me/theorems/c9217f46-0400-50ea-835a-1a735c605ec1
-- title:
--   D module Submission.Multiscale.Labels
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_e4.hex_54.Def_DSubmissionMultiscaleChargedMask2
import Definitions.hex_a5.hex_67.Def_DSubmissionReelMachinery

set_option autoImplicit false

/-! # Transversal labels, block colourings and the exact label identity

A label chooses one letter of `F₂^(r p)` at each of `L` positions. The
positions are split into blocks. A block colouring gives every position a
linear form and a flip bit; a letter is red when its colour bit is zero.

For each block and each local difference size there is a bank of form
tuples and a bank of flip strings. A pair at odd distance uses, in every
block, its first separating form tuple and then its first admissible flip.
That signature is a function of the pair, so the free masks indexed by
signatures sum to the free correction `-P(D)` exactly. Together with the
weighted charged mask they give the label identity.

The multiscale balanced-cover construction is from the research notes in
Joseph Bebel's Fourier repository. The
paired-query routing it feeds is OpenAI's finite-Fourier construction. -/

namespace Multiscale
open OAI.PowerSaving.Binary Finset

/-- The shape of a multiscale label set. -/
structure Shape where
  L : ℕ
  r : Fin L → ℕ
  blk : Fin L → ℕ
  d : ℕ
  blk_lt : ∀ p, blk p < d
  p₀ : Fin L

namespace Shape
variable (S : Shape)

abbrev Letter (p : Fin S.L) := Space (Fin (S.r p))
abbrev Label := ∀ p : Fin S.L, S.Letter p

def block (i : ℕ) : Finset (Fin S.L) := univ.filter fun p => S.blk p = i
def size (i : ℕ) : ℕ := (S.block i).card

/-- Positions where two labels differ. -/
def diff (v w : S.Label) : Finset (Fin S.L) := univ.filter fun p => v p ≠ w p

theorem diff_comm (v w : S.Label) : S.diff v w = S.diff w v := by
  ext p; simp [diff, ne_comm]

theorem diff_self (v : S.Label) : S.diff v v = ∅ := by
  ext p; simp [diff]

theorem diff_eq_empty {v w : S.Label} : S.diff v w = ∅ ↔ v = w := by
  constructor
  · intro h; funext p
    by_contra hp
    have : p ∈ S.diff v w := by simp [diff, hp]
    simp [h] at this
  · rintro rfl; exact S.diff_self v

/-- The charged coefficient of an ordered pair. -/
def charged (v w : S.Label) : ℚ := ChargedMask.P S.r S.p₀ (S.diff v w)

/-- The free correction that the free rectangles must realize. -/
def freeTarget (v w : S.Label) : ℚ :=
  if Odd (S.diff v w).card then -ChargedMask.P S.r S.p₀ (S.diff v w) else 0

/-- Charged mask plus free correction is the label identity. -/
theorem identity (v w : S.Label) :
    S.charged v w + S.freeTarget v w = if v = w then 1 else 0 := by
  unfold charged freeTarget
  by_cases ho : Odd (S.diff v w).card
  · rw [if_pos ho, add_neg_cancel]
    have hne : v ≠ w := by
      rintro rfl; rw [S.diff_self] at ho; simp at ho
    rw [if_neg hne]
  · rw [if_neg ho, add_zero, ChargedMask.P_even _ _ _ (Nat.not_odd_iff_even.mp ho)]
    simp only [S.diff_eq_empty]

/-! ## Equality rectangles of the charged mask -/

/-- Two labels agree on every position of `J`. -/
def Agree (J : Finset (Fin S.L)) (v w : S.Label) : Prop := ∀ p ∈ J, v p = w p

instance (J : Finset (Fin S.L)) (v w : S.Label) : Decidable (S.Agree J v w) := by
  unfold Agree; infer_instance

theorem agree_iff (J : Finset (Fin S.L)) (v w : S.Label) :
    S.Agree J v w ↔ Disjoint J (S.diff v w) := by
  unfold Agree diff
  rw [disjoint_left]
  simp

/-- The charged coefficient is a weighted sum of equality indicators. -/
theorem charged_expand (v w : S.Label) :
    S.charged v w = ∑ J : Finset (Fin S.L),
      ChargedMask.coeff S.r S.p₀ J * (if S.Agree J v w then 1 else 0) := by
  unfold charged
  rw [ChargedMask.P_expand]
  apply sum_congr rfl
  intro J _
  simp only [S.agree_iff]

/-! ## Block colourings -/

/-- A colouring of the positions: one linear form and one flip per position. -/
structure Colouring where
  form : ∀ p : Fin S.L, S.Letter p
  flip : Fin S.L → F

variable {S}

/-- Colour bit of a letter; zero is red. -/
def Colouring.colour (c : S.Colouring) (p : Fin S.L) (x : S.Letter p) : F :=
  dot (c.form p) x + c.flip p

variable (S)

/-- Banks: for block `i` and local size `s`, lists of form tuples and flips. -/
structure Banks where
  forms : ℕ → ℕ → List (∀ p : Fin S.L, S.Letter p)
  flips : ℕ → ℕ → List (Fin S.L → F)

/-- Local difference set of a pair in block `i`. -/
def localDiff (v w : S.Label) (i : ℕ) : Finset (Fin S.L) := S.diff v w ∩ S.block i

/-- A form tuple separates the pair on its local difference set. -/
def Separates (ℓ : ∀ p : Fin S.L, S.Letter p) (D : Finset (Fin S.L)) (v w : S.Label) : Prop :=
  ∀ p ∈ D, dot (ℓ p) (v p + w p) = 1

instance (ℓ : ∀ p : Fin S.L, S.Letter p) (D : Finset (Fin S.L)) (v w : S.Label) :
    Decidable (S.Separates ℓ D v w) := by unfold Separates; infer_instance

/-- The number of red common letters required by a balanced flip. -/
def target (n s : ℕ) : ℕ := (n - s) / 2

/-- A flip is admissible for the source: all local differences red and the
balanced number of red common letters in the block. -/
def Admissible (i : ℕ) (ℓ : ∀ p : Fin S.L, S.Letter p) (φ : Fin S.L → F)
    (D : Finset (Fin S.L)) (v : S.Label) : Prop :=
  (∀ p ∈ D, (Colouring.colour ⟨ℓ, φ⟩ p (v p)) = 0) ∧
    ((S.block i \ D).filter fun p => Colouring.colour ⟨ℓ, φ⟩ p (v p) = 0).card =
      target (S.size i) D.card

instance (i : ℕ) (ℓ : ∀ p : Fin S.L, S.Letter p) (φ : Fin S.L → F) (D : Finset (Fin S.L))
    (v : S.Label) : Decidable (S.Admissible i ℓ φ D v) := by unfold Admissible; infer_instance

variable {S}

/-- First separating form tuple of a pair in block `i`, if any. -/
def Banks.firstForm (B : S.Banks) (v w : S.Label) (i : ℕ) : Option ℕ :=
  let D := S.localDiff v w i
  (B.forms i D.card).findIdx? fun ℓ => decide (S.Separates ℓ D v w)

/-- First admissible flip of a source in block `i` under form tuple `ℓ`. -/
def Banks.firstFlip (B : S.Banks) (ℓ : ∀ p : Fin S.L, S.Letter p) (v : S.Label)
    (D : Finset (Fin S.L)) (i : ℕ) : Option ℕ :=
  (B.flips i D.card).findIdx? fun φ => decide (S.Admissible i ℓ φ D v)

end Shape
end Multiscale


