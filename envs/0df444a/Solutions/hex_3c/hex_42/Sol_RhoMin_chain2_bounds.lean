-- Prove2me | solution 1 for RhoMin.chain2_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T13:22:37.065953+00:00
-- url     : https://prove2.me/submissions/a331dbec-34c8-41d1-b98f-37b30715f8d9

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Theorems.hex_34.hex_cc.Thm_RhoMin_isChain_of_fits
import Theorems.hex_28.hex_49.Thm_RhoMin_chainR
import Theorems.hex_8f.hex_18.Thm_RhoMin_chainL
import Theorems.hex_d6.hex_95.Thm_RhoMin_chainM
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Inv

namespace RhoMin

namespace Pieces

theorem offs_zero (P : Pieces) : P.offs 0 = P.p := by simp [offs]

theorem offs_succ (P : Pieces) (j : ℕ) : P.offs (j + 1) = P.offs j + P.r j + 3 := by
  simp only [offs, Finset.sum_range_succ]; omega

end Pieces
end RhoMin

namespace RhoMin

section cp2
variable {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool}

theorem cp2_offs0 : (cp2 q a ga b gb eps).offs 0 = q := Pieces.offs_zero _
theorem cp2_offs1 : (cp2 q a ga b gb eps).offs 1 = q + (a + 3) := by
  rw [Pieces.offs_succ, Pieces.offs_zero]; simp [cp2]; omega
theorem cp2_offs2 : (cp2 q a ga b gb eps).offs 2 = q + (a + 3) + (b + 3) := by
  rw [Pieces.offs_succ, cp2_offs1]; simp [cp2]; omega

end cp2
end RhoMin

open RhoMin

theorem solution {f : ℕ → ℕ} {q a b : ℕ} {ga gb : ℕ → ℕ} {eps : Bool} {R L M n' cK : ℕ}
    (hF : Fits f (cp2 q a ga b gb eps))
    (Ha : Bnd f (Finset.Ico (q + 2) (q + 2 + a)) (q + 2) (q + 2 + a - 1) R L M)
    (Hb : Bnd f (Finset.Ico (q + (a + 3) + 2) (q + (a + 3) + 2 + b)) (q + (a + 3) + 2)
      (q + (a + 3) + 2 + b - 1) R L M)
    (hn' : n' = q + (a + 3) + (b + 3) + (if eps then 1 else 0)) (hcK : cK = q + (a + 3) + (b + 3)) :
    Bnd f (Finset.Ico q n') q cK (max (max R (M + 1)) (2 * 2 + 2 * L + 5)) (2 * 2 + L + 3)
      (2 * 2 + 2 * L + 7) := by
  set P := cp2 q a ga b gb eps
  have hC := isChain_of_fits hF
  have IH : ∀ j < P.toData.K, Bnd f (P.toData.I j) (P.toData.c j) (P.toData.w j) R L M := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by change j < 2 at hj; omega) with rfl | rfl
    · have e1 : P.toData.I 0 = Finset.Ico (q + 2) (q + 2 + a) := by
        show Finset.Ico (P.offs 0 + 2) (P.offs 0 + 2 + a) = _; rw [cp2_offs0]
      have e2 : P.toData.c 0 = q + 2 := by show P.offs 0 + 2 = _; rw [cp2_offs0]
      have e3 : P.toData.w 0 = q + 2 + a - 1 := by
        show P.offs 0 + a + 1 = _; rw [cp2_offs0]; omega
      rw [e1, e2, e3]; exact Ha
    · have e1 : P.toData.I 1 = Finset.Ico (q + (a + 3) + 2) (q + (a + 3) + 2 + b) := by
        show Finset.Ico (P.offs 1 + 2) (P.offs 1 + 2 + b) = _; rw [cp2_offs1]
      have e2 : P.toData.c 1 = q + (a + 3) + 2 := by show P.offs 1 + 2 = _; rw [cp2_offs1]
      have e3 : P.toData.w 1 = q + (a + 3) + 2 + b - 1 := by
        show P.offs 1 + b + 1 = _; rw [cp2_offs1]; omega
      rw [e1, e2, e3]; exact Hb
  have hR := chainR hC (fun j hj => (IH j hj).1) (fun j hj => (IH j hj).2.1)
    (fun j hj => (IH j hj).2.2)
  have hL := chainL hC (fun j hj => (IH j hj).2.1)
  have hM := chainM hC (fun j hj => (IH j hj).2.1)
  have hX : P.toData.X = Finset.Ico q n' := by
    show Finset.Ico q (P.offs 2 + if eps then 1 else 0) = _; rw [cp2_offs2, hn']
  have hz0 : P.toData.z 0 = q := cp2_offs0
  have hzK : P.toData.z P.toData.K = cK := by show P.offs 2 = _; rw [cp2_offs2, hcK]
  have hK : P.toData.K = 2 := rfl
  rw [hX, hK] at hR
  rw [hX, hz0, hzK, hK] at hL hM
  exact ⟨hR, hL, hM⟩
