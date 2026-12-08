-- Prove2me | solution 1 for CityLyu.witness_indist
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:23.473849+00:00
-- url     : https://prove2.me/submissions/1a60a01f-a90a-414c-ad4d-24f42475b719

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

theorem red_add (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a + b) = red q a + red q b := by
  funext i; simp [red]

theorem red_sub (q : ℕ) {ι : Type*} (a b : ι → ℤ) : red q (a - b) = red q a - red q b := by
  funext i; simp [red]

theorem red_mulVec {m k : ℕ} (q : ℕ) (S : Matrix (Fin m) (Fin k) ℤ) (c : Fin k → ℤ) :
    red q (S.mulVec c) = (S.map (Int.cast : ℤ → ZMod q)).mulVec (red q c) := by
  funext i
  simp [red, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

theorem A_resp {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) :
    A.mulVec (red q (y + S.mulVec c)) = A.mulVec (red q y) + (pk A S).mulVec (red q c) := by
  rw [red_add, Matrix.mulVec_add, red_mulVec, Matrix.mulVec_mulVec, pk]

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

theorem zero_mem_chal (k κ : ℕ) : (0 : Fin k → ℤ) ∈ chal k κ := by
  simp [chal, Fintype.mem_piFinset]

theorem card_chal_pos (k κ : ℕ) : (0 : ℚ) < ((chal k κ).card : ℚ) := by
  have : 0 < (chal k κ).card := Finset.card_pos.mpr ⟨0, zero_mem_chal k κ⟩
  exact_mod_cast this

/-- `(y, c) ↦ (y + S c, c)` is a bijection from accepted runs onto `small box × chal`. -/
theorem shift_pair {m k : ℕ} (S : Matrix (Fin m) (Fin k) ℤ) (κ : ℕ) (B β : ℤ) (hS : Masks S κ β)
    (P : (Fin m → ℤ) × (Fin k → ℤ) → Prop) [DecidablePred P] :
    ((CityLyu.box m B ×ˢ chal k κ).filter
        (fun yc => InBox (B - β) (yc.1 + S.mulVec yc.2) ∧ P (yc.1 + S.mulVec yc.2, yc.2))).card
      = ((CityLyu.box m (B - β) ×ˢ chal k κ).filter P).card := by
  apply Finset.card_nbij' (fun yc => (yc.1 + S.mulVec yc.2, yc.2))
    (fun zc => (zc.1 - S.mulVec zc.2, zc.2))
  · intro yc hyc
    have hyc := Finset.mem_coe.mp hyc
    rw [Finset.mem_filter, Finset.mem_product] at hyc
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, Finset.mem_product, mem_box]
    exact ⟨⟨hyc.2.1, hyc.1.2⟩, hyc.2.2⟩
  · intro zc hzc
    have hzc := Finset.mem_coe.mp hzc
    rw [Finset.mem_filter, Finset.mem_product, mem_box] at hzc
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, Finset.mem_product, mem_box]
    simp only [sub_add_cancel]
    refine ⟨⟨?_, hzc.1.2⟩, hzc.1.1, hzc.2⟩
    intro i
    have a := abs_le.mp (hzc.1.1 i)
    have b := abs_le.mp (hS zc.2 hzc.1.2 i)
    simp only [Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  · intro yc _; simp
  · intro zc _; simp

theorem com_eq {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) (S : Matrix (Fin m) (Fin k) ℤ)
    (y : Fin m → ℤ) (c : Fin k → ℤ) :
    com A y = A.mulVec (red q (y + S.mulVec c)) - (pk A S).mulVec (red q c) := by
  rw [A_resp, com]; abel

end CityLyuSol

namespace CityLyuSol
open Finset CityLyu

/-- The number of `(y, c)` whose view is `v`, written in terms of the public key only. -/
theorem view_card {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S : Matrix (Fin m) (Fin k) ℤ) (κ : ℕ) (B β : ℤ) (hS : Masks S κ β)
    (T : Matrix (Fin n) (Fin k) (ZMod q)) (hT : pk A S = T) (v : View n m k q) :
    (((CityLyu.box m B ×ˢ chal k κ).filter (fun yc => view A S (B - β) yc.1 yc.2 = v)).card : ℤ)
      = match v.2.2 with
        | some z0 => (((CityLyu.box m (B - β) ×ˢ chal k κ).filter
            (fun zc => A.mulVec (red q zc.1) - T.mulVec (red q zc.2) = v.1 ∧ zc.2 = v.2.1 ∧
              zc.1 = z0)).card : ℤ)
        | none => (((CityLyu.box m B ×ˢ chal k κ).filter
            (fun yc => com A yc.1 = v.1 ∧ yc.2 = v.2.1)).card : ℤ)
            - (((CityLyu.box m (B - β) ×ˢ chal k κ).filter
            (fun zc => A.mulVec (red q zc.1) - T.mulVec (red q zc.2) = v.1 ∧ zc.2 = v.2.1)).card : ℤ) := by
  obtain ⟨w, c0, o⟩ := v
  subst hT
  cases o with
  | some z0 =>
    simp only
    rw [← shift_pair S κ B β hS
      (fun zc => A.mulVec (red q zc.1) - (pk A S).mulVec (red q zc.2) = w ∧ zc.2 = c0 ∧ zc.1 = z0)]
    congr 2
    apply Finset.filter_congr
    intro yc _
    unfold view resp
    rw [← com_eq A S yc.1 yc.2]
    split_ifs with h
    · simp [h, Prod.ext_iff]
    · simp [h, Prod.ext_iff]
  | none =>
    simp only
    rw [← shift_pair S κ B β hS
      (fun zc => A.mulVec (red q zc.1) - (pk A S).mulVec (red q zc.2) = w ∧ zc.2 = c0)]
    have e2 := Finset.card_filter_add_card_filter_not
      (s := (CityLyu.box m B ×ˢ chal k κ).filter (fun yc => com A yc.1 = w ∧ yc.2 = c0))
      (fun yc => InBox (B - β) (yc.1 + S.mulVec yc.2))
    rw [Finset.filter_filter, Finset.filter_filter] at e2
    have e3 : (CityLyu.box m B ×ˢ chal k κ).filter (fun yc => view A S (B - β) yc.1 yc.2 = (w, c0, none))
        = (CityLyu.box m B ×ˢ chal k κ).filter
          (fun yc => (com A yc.1 = w ∧ yc.2 = c0) ∧ ¬ InBox (B - β) (yc.1 + S.mulVec yc.2)) := by
      apply Finset.filter_congr
      intro yc _
      unfold view resp
      split_ifs with h
      · simp [h, Prod.ext_iff]
      · simp [h, Prod.ext_iff]
    have e4 : (CityLyu.box m B ×ˢ chal k κ).filter
          (fun yc => InBox (B - β) (yc.1 + S.mulVec yc.2) ∧
            A.mulVec (red q (yc.1 + S.mulVec yc.2, yc.2).1)
              - (pk A S).mulVec (red q (yc.1 + S.mulVec yc.2, yc.2).2) = w ∧
            (yc.1 + S.mulVec yc.2, yc.2).2 = c0)
        = (CityLyu.box m B ×ˢ chal k κ).filter
          (fun yc => (com A yc.1 = w ∧ yc.2 = c0) ∧ InBox (B - β) (yc.1 + S.mulVec yc.2)) := by
      apply Finset.filter_congr
      intro yc _
      rw [← com_eq A S yc.1 yc.2]
      tauto
    rw [e3, e4, ← e2]
    push_cast
    ring

end CityLyuSol

open Finset

theorem solution {n m k q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (S S' : Matrix (Fin m) (Fin k) ℤ) (κ B β : ℕ) (hβ : β ≤ B)
    (hS : CityLyu.Masks S κ (β : ℤ)) (hS' : CityLyu.Masks S' κ (β : ℤ))
    (hpk : CityLyu.pk A S = CityLyu.pk A S') (v : CityLyu.View n m k q) :
    CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
        (fun yc => CityLyu.view A S ((B : ℤ) - β) yc.1 yc.2 = v)
      = CityLyu.prob (CityLyu.box m B ×ˢ CityLyu.chal k κ)
        (fun yc => CityLyu.view A S' ((B : ℤ) - β) yc.1 yc.2 = v) := by
  unfold CityLyu.prob
  have h1 := CityLyuSol.view_card A S κ (B : ℤ) (β : ℤ) hS (CityLyu.pk A S') hpk v
  have h2 := CityLyuSol.view_card A S' κ (B : ℤ) (β : ℤ) hS' (CityLyu.pk A S') rfl v
  have h3 := h1.trans h2.symm
  have h4 : ((CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
        (fun yc => CityLyu.view A S ((B : ℤ) - β) yc.1 yc.2 = v)).card
      = ((CityLyu.box m B ×ˢ CityLyu.chal k κ).filter
        (fun yc => CityLyu.view A S' ((B : ℤ) - β) yc.1 yc.2 = v)).card := by
    exact_mod_cast h3
  rw [h4]
