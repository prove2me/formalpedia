-- Prove2me | solution 1 for CityLyu.rej_box
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:19.8718+00:00
-- url     : https://prove2.me/submissions/151ff16e-f22c-4e95-aad9-b033d606b76d

import Mathlib
import Definitions.hex_89.hex_c4.Def_CityLyu

namespace CityLyuSol
open Finset CityLyu

theorem mem_box {m : ℕ} {b : ℤ} {y : Fin m → ℤ} : y ∈ CityLyu.box m b ↔ InBox b y := by
  simp only [CityLyu.box, Fintype.mem_piFinset, Finset.mem_Icc, InBox, abs_le]

theorem card_box (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : ((CityLyu.box m b).card : ℚ) = (2 * (b : ℚ) + 1) ^ m := by
  simp only [CityLyu.box, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have h : ((b + 1 - -b).toNat : ℤ) = 2 * b + 1 := by
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  have h2 : (((b + 1 - -b).toNat : ℕ) : ℚ) = 2 * (b : ℚ) + 1 := by
    have := congrArg (Int.cast : ℤ → ℚ) h
    push_cast at this ⊢
    simpa using this
  push_cast
  rw [h2]

theorem card_box_pos (m : ℕ) (b : ℤ) (hb : 0 ≤ b) : (0 : ℚ) < ((CityLyu.box m b).card : ℚ) := by
  rw [card_box m b hb]
  have : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  positivity

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

theorem accRate_pow (m B β : ℕ) (hβ : β ≤ B) :
    accRate B β ^ m = ((CityLyu.box m ((B : ℤ) - β)).card : ℚ) / ((CityLyu.box m (B : ℤ)).card : ℚ) := by
  have hβ'' : (β : ℤ) ≤ B := by exact_mod_cast hβ
  have hβ' : (0 : ℤ) ≤ (B : ℤ) - β := by linarith
  rw [card_box m _ hβ', card_box m _ (by positivity), accRate, div_pow]
  push_cast
  rfl

/-- Shifting by `v` with `‖v‖∞ ≤ β` is a bijection from the accepted part of the big box onto the
small box. -/
theorem shift_card (m : ℕ) (B β : ℤ) (v : Fin m → ℤ) (hv : InBox β v)
    (P : (Fin m → ℤ) → Prop) [DecidablePred P] :
    ((CityLyu.box m B).filter (fun y => InBox (B - β) (y + v) ∧ P (y + v))).card
      = ((CityLyu.box m (B - β)).filter P).card := by
  apply Finset.card_nbij' (fun y => y + v) (fun z => z - v)
  · intro y hy
    have hy := Finset.mem_coe.mp hy
    rw [Finset.mem_filter] at hy
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, mem_box]
    exact hy.2
  · intro z hz
    have hz := Finset.mem_coe.mp hz
    rw [Finset.mem_filter, mem_box] at hz
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, mem_box]
    simp only [sub_add_cancel]
    refine ⟨?_, hz.1, hz.2⟩
    intro i
    have a := abs_le.mp (hz.1 i)
    have b := abs_le.mp (hv i)
    simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · intro y _; simp
  · intro z _; simp

end CityLyuSol

open Finset

theorem solution (m B β : ℕ) (hβ : β ≤ B) (v : Fin m → ℤ)
    (hv : CityLyu.InBox (β : ℤ) v) :
    (∀ t ∈ CityLyu.box m ((B : ℤ) - β),
        CityLyu.prob (CityLyu.box m B) (fun y => y + v = t) = 1 / (2 * (B : ℚ) + 1) ^ m) ∧
      CityLyu.prob (CityLyu.box m B) (fun y => CityLyu.InBox ((B : ℤ) - β) (y + v))
        = CityLyu.accRate B β ^ m ∧
      1 - 2 * (m : ℚ) * β / (2 * (B : ℚ) + 1) ≤ CityLyu.accRate B β ^ m := by
  have hβ' : (β : ℤ) ≤ B := by exact_mod_cast hβ
  have hpos := CityLyuSol.card_box_pos m (B : ℤ) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [CityLyuSol.mem_box] at ht
    unfold CityLyu.prob
    have : (CityLyu.box m B).filter (fun y => y + v = t) = {t - v} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton, CityLyuSol.mem_box]
      constructor
      · rintro ⟨_, h⟩; rw [← h]; simp
      · intro h; subst h
        refine ⟨?_, by simp⟩
        intro i
        have a := abs_le.mp (ht i)
        have b := abs_le.mp (hv i)
        simp only [Pi.sub_apply]
        rw [abs_le]
        constructor <;> linarith [a.1, a.2, b.1, b.2]
    rw [this, CityLyuSol.card_box m (B : ℤ) (by positivity)]
    simp
  · unfold CityLyu.prob
    rw [CityLyuSol.accRate_pow m B β hβ]
    have h := CityLyuSol.shift_card m (B : ℤ) (β : ℤ) v hv (fun _ => True)
    simp only [and_true, Finset.filter_true] at h
    rw [h]
  · have hB : (0 : ℚ) < 2 * (B : ℚ) + 1 := by positivity
    have e : CityLyu.accRate B β = 1 + (-(2 * (β : ℚ)) / (2 * (B : ℚ) + 1)) := by
      unfold CityLyu.accRate; field_simp; ring
    have hβq : (β : ℚ) ≤ B := by exact_mod_cast hβ
    have ha : (-2 : ℚ) ≤ -(2 * (β : ℚ)) / (2 * (B : ℚ) + 1) := by
      rw [le_div_iff₀ hB]; linarith
    have := one_add_mul_le_pow ha m
    rw [e]
    calc 1 - 2 * (m : ℚ) * β / (2 * (B : ℚ) + 1)
        = 1 + (m : ℚ) * (-(2 * (β : ℚ)) / (2 * (B : ℚ) + 1)) := by ring
      _ ≤ _ := this
