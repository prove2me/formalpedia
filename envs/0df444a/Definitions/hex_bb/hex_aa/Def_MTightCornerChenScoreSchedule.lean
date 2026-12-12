-- Prove2me | Definitions.hex_bb.hex_aa.Def_MTightCornerChenScoreSchedule
-- name    : MTightCornerChenScoreSchedule
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:26:58.290717+00:00
-- url     : https://prove2.me/theorems/bbaa7f1d-2fae-5a01-8d56-73e005745406
-- title:
--   Matroid prophet module Submission.TightCorner.ChenScoreSchedule
-- statement:
--   Module `Submission.TightCorner.ChenScoreSchedule` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenScoreSchedule.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Init.Data.Int.Lemmas
import Init.Data.Int.DivMod.Lemmas
import Init.Data.Nat.Lemmas

/-! Integer exponents for the two chronological streams in Chen §5.
Within a stage the four blocks are lower competitors, witnesses, incoming flat,
and generators. In a generator block the order is by label, not source birth
order: then shifting an off-parity generator is exactly one stage stride. -/

namespace TightCorner

def chenScoreExponent {m : Nat} (stage : Nat) (band : Fin 4) (label : Fin m) : Nat :=
  (8 * m) * stage + ((2 * m) * band.val + label.val)

private theorem chenScoreOffset_lt_next {m : Nat} (band : Fin 4) (label : Fin m) :
    (2 * m) * band.val + label.val < (2 * m) * (band.val + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.two_mul]
  exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le label.isLt (Nat.le_add_right m m)) _

private theorem chenScoreOffset_lt_stride {m : Nat} (band : Fin 4) (label : Fin m) :
    (2 * m) * band.val + label.val < 8 * m := by
  have h := Nat.mul_le_mul_left (2 * m) (Nat.succ_le_of_lt band.isLt)
  rw [Nat.mul_right_comm 2 m 4] at h
  exact Nat.lt_of_lt_of_le (chenScoreOffset_lt_next band label) h

theorem chenScoreExponent_stage_lt {m s t : Nat} {b c : Fin 4} {e f : Fin m} (h : s < t) :
    chenScoreExponent s b e < chenScoreExponent t c f := by
  unfold chenScoreExponent
  have he : (8 * m) * s + ((2 * m) * b.val + e.val) < (8 * m) * (s + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left (chenScoreOffset_lt_stride b e) _
  exact Nat.lt_of_lt_of_le he (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h))
    (Nat.le_add_right _ _))

theorem chenScoreExponent_band_lt {m s : Nat} {b c : Fin 4} {e f : Fin m} (h : b.val < c.val) :
    chenScoreExponent s b e < chenScoreExponent s c f := by
  unfold chenScoreExponent
  apply Nat.add_lt_add_left
  exact Nat.lt_of_lt_of_le (chenScoreOffset_lt_next b e)
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)) (Nat.le_add_right _ _))

theorem chenScoreExponent_label_lt {m s : Nat} {b : Fin 4} {e f : Fin m} (h : e.val < f.val) :
    chenScoreExponent s b e < chenScoreExponent s b f :=
  Nat.add_lt_add_left (Nat.add_lt_add_left h _) _

/-- The power of two attached to an off-parity generator in the second stream
is obtained by multiplying its first-stream magnitude by `2 ^ (8*m)`.
The sign flip does not change the exponent. -/
theorem chenScoreExponent_succ {m : Nat} (s : Nat) (b : Fin 4) (e : Fin m) :
    chenScoreExponent (s + 1) b e = chenScoreExponent s b e + 8 * m := by
  unfold chenScoreExponent
  rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]

/-- Distinct occurrence keys have distinct exponents; the proof also covers repeated
labels at different stages or in different bands. -/
theorem chenScoreExponent_key_eq {m s t : Nat} {b c : Fin 4} {e f : Fin m}
    (h : chenScoreExponent s b e = chenScoreExponent t c f) : s = t ∧ b = c ∧ e = f := by
  have hst : s = t := by
    rcases Nat.lt_trichotomy s t with h₁ | h₂ | h₃
    · exact False.elim (Nat.ne_of_lt (chenScoreExponent_stage_lt h₁) h)
    · exact h₂
    · exact False.elim (Nat.ne_of_lt (chenScoreExponent_stage_lt h₃) h.symm)
  subst t
  have hbc : b = c := by
    apply Fin.ext
    rcases Nat.lt_trichotomy b.val c.val with h₁ | h₂ | h₃
    · exact False.elim (Nat.ne_of_lt (chenScoreExponent_band_lt h₁) h)
    · exact h₂
    · exact False.elim (Nat.ne_of_lt (chenScoreExponent_band_lt h₃) h.symm)
  subst c
  exact ⟨rfl, rfl, Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel h))⟩

/-- A nonnegative origin shift for both integer timelines. Its additive offset leaves
room at activation; its differences are exactly the original threshold differences. -/
def chenChronStage (a k : Int) : Nat := (k - a + 2).toNat

theorem chenChronStage_cast {a k : Int} (hk : a - 2 ≤ k) :
    (chenChronStage a k : Int) = k - a + 2 :=
  Int.toNat_of_nonneg (by omega)

theorem chenChronStage_lt_iff {a k l : Int} (hk : a - 2 ≤ k) (hl : a - 2 ≤ l) :
    chenChronStage a k < chenChronStage a l ↔ k < l := by
  have h₁ := chenChronStage_cast hk
  have h₂ := chenChronStage_cast hl
  omega

theorem chenChronStage_add_one {a k : Int} (hk : a - 2 ≤ k) :
    chenChronStage a (k + 1) = chenChronStage a k + 1 := by
  have h₁ := chenChronStage_cast hk
  have h₂ := chenChronStage_cast (show a - 2 ≤ k + 1 by omega)
  omega

/-- The first chosen endpoint contains only the activation batch: a natural
birth index cannot be in the second stage when the gap batch is empty. -/
theorem chen_activation_only_at_first_endpoint (a : Int) (ε : Fin 2) (j : Nat)
    (hgap : j ≠ 1) (hborn : a + (j : Int) ≤ if a % 2 = (ε.val : Int) then a else a + 1) :
    j = 0 := by
  split at hborn <;> omega

/-- A generator born after the gap is marked by the same validity test as
its parity test in the first stream. -/
theorem chen_active_first_mark {a k : Int} {ε : Fin 2} (hlo : a + 2 ≤ k) (hhi : k ≤ 0) :
    (a + 2 ≤ k ∧ k ≤ 0 ∧ k % 2 = (ε.val : Int)) ↔ k % 2 = (ε.val : Int) :=
  ⟨fun h => h.2.2, fun h => ⟨hlo, hhi, h⟩⟩

/-- A full comparison rule for chronological refinements, not only the forward
implication for distinct stages. -/
theorem chenScoreExponent_lt_iff {m s t : Nat} {b c : Fin 4} {e f : Fin m} :
    chenScoreExponent s b e < chenScoreExponent t c f ↔
      s < t ∨ s = t ∧ (b.val < c.val ∨ b = c ∧ e.val < f.val) := by
  constructor
  · intro h
    by_cases hs : s < t
    · exact Or.inl hs
    have hst : s = t := by
      have hts : ¬ t < s := fun hts =>
        Nat.not_lt_of_ge (Nat.le_of_lt (chenScoreExponent_stage_lt hts)) h
      omega
    subst t
    refine Or.inr ⟨rfl, ?_⟩
    by_cases hb : b.val < c.val
    · exact Or.inl hb
    have hbc : b = c := by
      apply Fin.ext
      have hcb : ¬ c.val < b.val := fun hcb =>
        Nat.not_lt_of_ge (Nat.le_of_lt (chenScoreExponent_band_lt hcb)) h
      omega
    subst c
    exact Or.inr ⟨rfl, by unfold chenScoreExponent at h; omega⟩
  · rintro (h | ⟨rfl, h | ⟨rfl, h⟩⟩)
    · exact chenScoreExponent_stage_lt h
    · exact chenScoreExponent_band_lt h
    · exact chenScoreExponent_label_lt h

/-- Moving a generator one stage to the right changes only the stride part of its score. -/
theorem chenScoreExponent_int_shift {m : Nat} {a k : Int} (hk : a - 2 ≤ k)
    (b : Fin 4) (e : Fin m) :
    chenScoreExponent (chenChronStage a (k + 1)) b e =
      chenScoreExponent (chenChronStage a k) b e + 8 * m := by
  rw [chenChronStage_add_one hk, chenScoreExponent_succ]

end TightCorner


