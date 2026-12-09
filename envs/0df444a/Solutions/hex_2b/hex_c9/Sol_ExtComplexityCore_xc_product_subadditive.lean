-- Prove2me | solution 1 for ExtComplexityCore.xc_product_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:40:01.385896+00:00
-- url     : https://prove2.me/submissions/06bc8293-6b0e-4d5f-92f4-9336ddb536a5

import Definitions.hex_79.hex_23.Def_ExtComplexityCore_8C4VPT
import Theorems.hex_59.hex_c0.Thm_ExtComplexityCore_sumFin_append

open ExtComplexityCore

theorem solution {I1 J1 I2 J2 : Type}
    (S1 : I1 → J1 → Int) (S2 : I2 → J2 → Int) (r1 r2 : Nat)
    (h1 : HasNonnegFact S1 r1) (h2 : HasNonnegFact S2 r2) :
    HasNonnegFact (prodSlack S1 S2) (r1 + r2) := by
  rcases h1 with ⟨U1, V1, hU1, hV1, hS1⟩
  rcases h2 with ⟨U2, V2, hU2, hV2, hS2⟩
  let U : (I1 ⊕ I2) → Fin (r1 + r2) → Int := fun i k =>
    match i with
    | Sum.inl i1 => if hk : k.val < r1 then U1 i1 ⟨k.val, hk⟩ else 0
    | Sum.inr i2 => if hk : r1 ≤ k.val then U2 i2 ⟨k.val - r1, by omega⟩ else 0
  let V : Fin (r1 + r2) → (J1 × J2) → Int := fun k j =>
    if hk : k.val < r1 then V1 ⟨k.val, hk⟩ j.1 else V2 ⟨k.val - r1, by omega⟩ j.2
  have hsum_zero : ∀ {m : Nat} (f : Fin m → Int), (∀ k, f k = 0) → sumFin f = 0 := by
    intro m
    induction m with
    | zero => intros; rfl
    | succ m ih =>
      intro f hf
      unfold sumFin
      rw [ih (fun k => f k.castSucc) (fun k => hf k.castSucc), hf (Fin.last m)]
      omega
  refine ⟨U, V, ?_, ?_, ?_⟩
  · intro i k
    cases i with
    | inl i1 =>
      dsimp only [U]
      split
      · exact hU1 i1 _
      · omega
    | inr i2 =>
      dsimp only [U]
      split
      · exact hU2 i2 _
      · omega
  · intro k j
    dsimp only [V]
    split
    · exact hV1 _ j.1
    · exact hV2 _ j.2
  · intro i j
    rcases j with ⟨j1, j2⟩
    rw [sumFin_append]
    cases i with
    | inl i1 =>
      change S1 i1 j1 = _
      have hpart1 : sumFin (fun k : Fin r1 =>
          U (Sum.inl i1) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ *
          V ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ (j1, j2)) =
          sumFin (fun k : Fin r1 => U1 i1 k * V1 k j1) := by
        congr 1; funext k
        dsimp only [U, V]
        simp [k.isLt]
      have hpart2 : sumFin (fun k : Fin r2 =>
          U (Sum.inl i1) ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ *
          V ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ (j1, j2)) = 0 := by
        apply hsum_zero
        intro k
        dsimp only [U]
        have hnot : ¬ (r1 + k.val < r1) := by omega
        simp [hnot]
      rw [hpart1, hpart2, hS1 i1 j1]
      omega
    | inr i2 =>
      change S2 i2 j2 = _
      have hpart1 : sumFin (fun k : Fin r1 =>
          U (Sum.inr i2) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ *
          V ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right r1 r2)⟩ (j1, j2)) = 0 := by
        apply hsum_zero
        intro k
        dsimp only [U]
        have hnot : ¬ (r1 ≤ k.val) := by omega
        simp [hnot]
      have hpart2 : sumFin (fun k : Fin r2 =>
          U (Sum.inr i2) ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ *
          V ⟨r1 + k.val, Nat.add_lt_add_left k.isLt r1⟩ (j1, j2)) =
          sumFin (fun k : Fin r2 => U2 i2 k * V2 k j2) := by
        congr 1; funext k
        dsimp only [U, V]
        have hge : r1 ≤ r1 + k.val := by omega
        have hnot : ¬ (r1 + k.val < r1) := by omega
        simp only [hge, hnot, ↓reduceDIte]
        have hsub : (⟨r1 + k.val - r1, by omega⟩ : Fin r2) = k := by
          apply Fin.ext; dsimp; omega
        rw [hsub]
      rw [hpart1, hpart2, hS2 i2 j2]
      omega
