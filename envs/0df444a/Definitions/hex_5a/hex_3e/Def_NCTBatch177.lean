-- Prove2me | Definitions.hex_5a.hex_3e.Def_NCTBatch177
-- name    : NCTBatch177
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:41:26.556798+00:00
-- url     : https://prove2.me/theorems/5a3e48b6-9f37-58aa-85a2-f2780301b69f
-- title:
--   Link clauses for a decoupled formula
-- statement:
--   The additional clauses force agreement between variables representing the same source value in different blocks. Their succinct description gives a decoupled formula with the intended consistency conditions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/CookLevin/Decoupled6.lean
--   Companion modules in the same revision include MIPRE.TM.CookLevin.Link, MIPRE.TM.CookLevin.Decoupled, MIPRE.TM.CookLevin.Link6, MIPRE.TM.CookLevin.DecoupledProg.

import Definitions.hex_1d.hex_56.Def_NCTBatch165
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_6e.hex_54.Def_NCTBatch083

/- MIPRE.TM.CookLevin.Link -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The link clauses of the decoupled describer

Rows 2 to 9 of the paper's circuit (`prop:explicit-succinct-deciders`): the clause families
that tie the two answer blocks `a, b` of a decoupled 5SAT instance to the first `4T`
variables of the three auxiliary blocks, pin the padding of `a` and `b` above `2T`, and force
the three auxiliary blocks to agree.

`Link` is the disjunction of the eight conditions on a decoded clause and `linkFml` the
formula that decides it on the `2ℓ + 3r + 5` input bits, with `eval_linkFml` their
equivalence. Every comparison is made at width `r`, with the two `ℓ`-bit answer indices
zero-padded: at width `ℓ` the constant `2T` is not representable when `T` is a power of two,
since then `2T = 2 ^ ℓ` exactly (`planning/decoupled-5sat.md`, A1b).

**The parities of rows 4 to 7 are a repair of the verification campaign.** Blocks are
`0`-indexed and the blank encodes as `10`, so the honest padding starts at the even index
`2T` and puts `1` at even indices and `0` at odd ones. The pre-repair text had it the other
way round, which is violated by the honest assignment and breaks completeness. Our
`tapeBits` past the end of a string is the blank cell, hence `true` at even and `false` at
odd positions, so it agrees with the repaired parity.
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## The input layout -/

section Layout

variable (ℓ r : ℕ)

/-- The offset of the five signs. -/
def sgOff : ℕ := 2 * ℓ + 3 * r

/-- The two answer indices, zero-padded to `r` bits, and the three auxiliary indices. -/
def j₁F : List Fml := padTo r (field 0 ℓ)
def j₂F : List Fml := padTo r (field ℓ ℓ)
def j₃F : List Fml := field (2 * ℓ) r
def j₄F : List Fml := field (2 * ℓ + r) r
def j₅F : List Fml := field (2 * ℓ + 2 * r) r

/-- The five signs. -/
def s₁F : Fml := inp (sgOff ℓ r)
def s₂F : Fml := inp (sgOff ℓ r + 1)
def s₃F : Fml := inp (sgOff ℓ r + 2)
def s₄F : Fml := inp (sgOff ℓ r + 3)
def s₅F : Fml := inp (sgOff ℓ r + 4)

theorem length_j₁F (h : ℓ ≤ r) : (j₁F ℓ r).length = r := by
  rw [j₁F, length_padTo _ _ (by rw [length_field]; exact h)]

theorem length_j₂F (h : ℓ ≤ r) : (j₂F ℓ r).length = r := by
  rw [j₂F, length_padTo _ _ (by rw [length_field]; exact h)]

@[simp] theorem length_j₃F : (j₃F ℓ r).length = r := length_field _ _
@[simp] theorem length_j₄F : (j₄F ℓ r).length = r := length_field _ _
@[simp] theorem length_j₅F : (j₅F ℓ r).length = r := length_field _ _

end Layout

/-! ## The eight conditions -/

variable (ℓ r T : ℕ)

/-- **The link conditions** on a decoupled clause: rows 2 to 9 of the paper's circuit. -/
def Link (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))) :
    Prop :=
  ((c.l₁.var : ℕ) < 2 * T ∧ (c.l₁.var : ℕ) = (c.l₃.var : ℕ) ∧ c.l₁.pos ≠ c.l₃.pos) ∨
  ((c.l₂.var : ℕ) < 2 * T ∧ (c.l₃.var : ℕ) = (c.l₂.var : ℕ) + 2 * T ∧ c.l₂.pos ≠ c.l₃.pos) ∨
  (¬ (c.l₁.var : ℕ) < 2 * T ∧ (c.l₁.var : ℕ) % 2 = 0 ∧ c.l₁.pos = true) ∨
  (¬ (c.l₁.var : ℕ) < 2 * T ∧ ¬ (c.l₁.var : ℕ) % 2 = 0 ∧ c.l₁.pos = false) ∨
  (¬ (c.l₂.var : ℕ) < 2 * T ∧ (c.l₂.var : ℕ) % 2 = 0 ∧ c.l₂.pos = true) ∨
  (¬ (c.l₂.var : ℕ) < 2 * T ∧ ¬ (c.l₂.var : ℕ) % 2 = 0 ∧ c.l₂.pos = false) ∨
  ((c.l₃.var : ℕ) = (c.l₄.var : ℕ) ∧ c.l₃.pos ≠ c.l₄.pos) ∨
  ((c.l₄.var : ℕ) = (c.l₅.var : ℕ) ∧ c.l₄.pos ≠ c.l₅.pos)

/-- The formula deciding `Link` on the `2ℓ + 3r + 5` input bits. -/
def linkFml : Fml :=
  orList [
    andList [ltConst (j₁F ℓ r) (nbits r (2 * T)), eqFields (j₁F ℓ r) (j₃F ℓ r),
      xor (s₁F ℓ r) (s₃F ℓ r)],
    andList [ltConst (j₂F ℓ r) (nbits r (2 * T)),
      addConstRel (j₂F ℓ r) (j₃F ℓ r) (nbits r (2 * T)), xor (s₂F ℓ r) (s₃F ℓ r)],
    andList [not (ltConst (j₁F ℓ r) (nbits r (2 * T))),
      not ((j₁F ℓ r).headD (const false)), s₁F ℓ r],
    andList [not (ltConst (j₁F ℓ r) (nbits r (2 * T))),
      (j₁F ℓ r).headD (const false), not (s₁F ℓ r)],
    andList [not (ltConst (j₂F ℓ r) (nbits r (2 * T))),
      not ((j₂F ℓ r).headD (const false)), s₂F ℓ r],
    andList [not (ltConst (j₂F ℓ r) (nbits r (2 * T))),
      (j₂F ℓ r).headD (const false), not (s₂F ℓ r)],
    andList [eqFields (j₃F ℓ r) (j₄F ℓ r), xor (s₃F ℓ r) (s₄F ℓ r)],
    andList [eqFields (j₄F ℓ r) (j₅F ℓ r), xor (s₄F ℓ r) (s₅F ℓ r)]]

theorem InputsLt.linkFml (h : ℓ ≤ r) : (linkFml ℓ r T).InputsLt (2 * ℓ + 3 * r + 5) := by
  have hj₁ : ∀ f ∈ j₁F ℓ r, f.InputsLt (2 * ℓ + 3 * r + 5) :=
    InputsLt.padTo (InputsLt.field (by omega))
  have hj₂ : ∀ f ∈ j₂F ℓ r, f.InputsLt (2 * ℓ + 3 * r + 5) :=
    InputsLt.padTo (InputsLt.field (by omega))
  have hj₃ : ∀ f ∈ j₃F ℓ r, f.InputsLt (2 * ℓ + 3 * r + 5) := InputsLt.field (by omega)
  have hj₄ : ∀ f ∈ j₄F ℓ r, f.InputsLt (2 * ℓ + 3 * r + 5) := InputsLt.field (by omega)
  have hj₅ : ∀ f ∈ j₅F ℓ r, f.InputsLt (2 * ℓ + 3 * r + 5) := InputsLt.field (by omega)
  have hs₁ : (s₁F ℓ r).InputsLt (2 * ℓ + 3 * r + 5) := by
    show sgOff ℓ r < 2 * ℓ + 3 * r + 5; unfold sgOff; omega
  have hs₂ : (s₂F ℓ r).InputsLt (2 * ℓ + 3 * r + 5) := by
    show sgOff ℓ r + 1 < 2 * ℓ + 3 * r + 5; unfold sgOff; omega
  have hs₃ : (s₃F ℓ r).InputsLt (2 * ℓ + 3 * r + 5) := by
    show sgOff ℓ r + 2 < 2 * ℓ + 3 * r + 5; unfold sgOff; omega
  have hs₄ : (s₄F ℓ r).InputsLt (2 * ℓ + 3 * r + 5) := by
    show sgOff ℓ r + 3 < 2 * ℓ + 3 * r + 5; unfold sgOff; omega
  have hs₅ : (s₅F ℓ r).InputsLt (2 * ℓ + 3 * r + 5) := by
    show sgOff ℓ r + 4 < 2 * ℓ + 3 * r + 5; unfold sgOff; omega
  have hh₁ := InputsLt.headD (n := 2 * ℓ + 3 * r + 5) hj₁
  have hh₂ := InputsLt.headD (n := 2 * ℓ + 3 * r + 5) hj₂
  refine InputsLt.orList _ ?_
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.ltConst _ hj₁)
      (InputsLt.list_cons (InputsLt.eqFields hj₁ hj₃)
      (InputsLt.list_cons (InputsLt.xor hs₁ hs₃) InputsLt.list_nil)))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.ltConst _ hj₂)
      (InputsLt.list_cons (InputsLt.addConstRel _ hj₂ hj₃)
      (InputsLt.list_cons (InputsLt.xor hs₂ hs₃) InputsLt.list_nil)))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.not' (InputsLt.ltConst _ hj₁))
      (InputsLt.list_cons (InputsLt.not' hh₁) (InputsLt.list_cons hs₁ InputsLt.list_nil)))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.not' (InputsLt.ltConst _ hj₁))
      (InputsLt.list_cons hh₁ (InputsLt.list_cons (InputsLt.not' hs₁) InputsLt.list_nil)))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.not' (InputsLt.ltConst _ hj₂))
      (InputsLt.list_cons (InputsLt.not' hh₂) (InputsLt.list_cons hs₂ InputsLt.list_nil)))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.not' (InputsLt.ltConst _ hj₂))
      (InputsLt.list_cons hh₂ (InputsLt.list_cons (InputsLt.not' hs₂) InputsLt.list_nil)))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.eqFields hj₃ hj₄)
      (InputsLt.list_cons (InputsLt.xor hs₃ hs₄) InputsLt.list_nil))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.eqFields hj₄ hj₅)
      (InputsLt.list_cons (InputsLt.xor hs₄ hs₅) InputsLt.list_nil))

/-! ## The slices of a clause's input -/

section Slices

variable {ℓ r : ℕ}
  (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r)))

/-- The five signs, as a list. -/
def sgList : BitStr := [c.l₁.pos, c.l₂.pos, c.l₃.pos, c.l₄.pos, c.l₅.pos]

theorem clauseInput5_eq : clauseInput5 ℓ r c =
    bitsOfNat ℓ c.l₁.var ++ (bitsOfNat ℓ c.l₂.var ++ (bitsOfNat r c.l₃.var ++
      (bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++ sgList c)))) := by
  simp only [clauseInput5, sgList, List.append_assoc]

theorem drop_two : (clauseInput5 ℓ r c).drop (2 * ℓ) =
    bitsOfNat r c.l₃.var ++ (bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++ sgList c)) := by
  have h : 2 * ℓ = ℓ + ℓ := by omega
  rw [h, ← List.drop_drop, clauseInput5_eq, List.drop_left' (by rw [length_bitsOfNat]),
    List.drop_left' (by rw [length_bitsOfNat])]

theorem drop_three : (clauseInput5 ℓ r c).drop (2 * ℓ + r) =
    bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++ sgList c) := by
  rw [← List.drop_drop, drop_two, List.drop_left' (by rw [length_bitsOfNat])]

theorem drop_four : (clauseInput5 ℓ r c).drop (2 * ℓ + 2 * r) =
    bitsOfNat r c.l₅.var ++ sgList c := by
  have h : 2 * ℓ + 2 * r = 2 * ℓ + r + r := by omega
  rw [h, ← List.drop_drop, drop_three, List.drop_left' (by rw [length_bitsOfNat])]

theorem drop_signs : (clauseInput5 ℓ r c).drop (sgOff ℓ r) = sgList c := by
  have h : sgOff ℓ r = 2 * ℓ + 2 * r + r := by unfold sgOff; omega
  rw [h, ← List.drop_drop, drop_four, List.drop_left' (by rw [length_bitsOfNat])]

theorem val_j₁F :
    val (j₁F ℓ r) (fun i => (clauseInput5 ℓ r c).getD i false) = (c.l₁.var : ℕ) := by
  rw [j₁F, val_padTo, val, bitsOf_field]
  show bitsVal (ibOf 0 ℓ _) = _
  rw [ibOf_getD _ 0 ℓ (by rw [length_clauseInput5]; omega), List.drop_zero, clauseInput5_eq,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₁.var.isLt]

theorem val_j₂F :
    val (j₂F ℓ r) (fun i => (clauseInput5 ℓ r c).getD i false) = (c.l₂.var : ℕ) := by
  rw [j₂F, val_padTo, val, bitsOf_field]
  show bitsVal (ibOf ℓ ℓ _) = _
  rw [ibOf_getD _ ℓ ℓ (by rw [length_clauseInput5]; omega), clauseInput5_eq,
    List.drop_left' (by rw [length_bitsOfNat]), List.take_left' (by rw [length_bitsOfNat]),
    bitsVal_bitsOfNat, Nat.mod_eq_of_lt c.l₂.var.isLt]

theorem val_j₃F : val (j₃F ℓ r) (fun i => (clauseInput5 ℓ r c).getD i false) =
    (c.l₃.var : ℕ) := by
  rw [j₃F, val, bitsOf_field]
  show bitsVal (ibOf (2 * ℓ) r _) = _
  rw [ibOf_getD _ (2 * ℓ) r (by rw [length_clauseInput5]; omega), drop_two,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₃.var.isLt]

theorem val_j₄F : val (j₄F ℓ r) (fun i => (clauseInput5 ℓ r c).getD i false) =
    (c.l₄.var : ℕ) := by
  rw [j₄F, val, bitsOf_field]
  show bitsVal (ibOf (2 * ℓ + r) r _) = _
  rw [ibOf_getD _ (2 * ℓ + r) r (by rw [length_clauseInput5]; omega), drop_three,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₄.var.isLt]

theorem val_j₅F : val (j₅F ℓ r) (fun i => (clauseInput5 ℓ r c).getD i false) =
    (c.l₅.var : ℕ) := by
  rw [j₅F, val, bitsOf_field]
  show bitsVal (ibOf (2 * ℓ + 2 * r) r _) = _
  rw [ibOf_getD _ (2 * ℓ + 2 * r) r (by rw [length_clauseInput5]; omega), drop_four,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₅.var.isLt]

theorem eval_sgF (k : ℕ) :
    (Fml.inp (sgOff ℓ r + k)).eval (fun i => (clauseInput5 ℓ r c).getD i false) =
      (sgList c).getD k false := by
  show (clauseInput5 ℓ r c).getD (sgOff ℓ r + k) false = _
  rw [← getD_drop_eq, drop_signs]

end Slices

/-! ## The formula decides the conditions -/

theorem eval_xor_iff (f g : Fml) (x : ℕ → Bool) :
    (xor f g).eval x = true ↔ f.eval x ≠ g.eval x := by
  rw [eval_xor]
  cases f.eval x <;> cases g.eval x <;> simp

theorem eval_headD_iff {fs : List Fml} (hne : fs ≠ []) (x : ℕ → Bool) :
    (fs.headD (const false)).eval x = true ↔ ¬ val fs x % 2 = 0 := by
  have h := headD_eval_toNat fs x hne
  cases hb : (fs.headD (const false)).eval x
  · rw [hb] at h; simp at h ⊢; omega
  · rw [hb] at h; simp at h ⊢; omega

/-- **The link formula decides the link conditions.** -/
theorem eval_linkFml {ℓ r T : ℕ} (hℓr : ℓ ≤ r) (hr : 1 ≤ r) (hT : 2 * T < 2 ^ r)
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))) :
    (linkFml ℓ r T).eval (fun i => (clauseInput5 ℓ r c).getD i false) = true ↔ Link ℓ r T c := by
  have h1 := length_j₁F ℓ r hℓr
  have h2 := length_j₂F ℓ r hℓr
  have hne₁ : j₁F ℓ r ≠ [] := by
    intro hcon; rw [hcon, List.length_nil] at h1; omega
  have hne₂ : j₂F ℓ r ≠ [] := by
    intro hcon; rw [hcon, List.length_nil] at h2; omega
  set x : ℕ → Bool := fun i => (clauseInput5 ℓ r c).getD i false with hx
  -- the five indices and the five signs
  have e₁ : val (j₁F ℓ r) x = (c.l₁.var : ℕ) := val_j₁F c
  have e₂ : val (j₂F ℓ r) x = (c.l₂.var : ℕ) := val_j₂F c
  have e₃ : val (j₃F ℓ r) x = (c.l₃.var : ℕ) := val_j₃F c
  have e₄ : val (j₄F ℓ r) x = (c.l₄.var : ℕ) := val_j₄F c
  have e₅ : val (j₅F ℓ r) x = (c.l₅.var : ℕ) := val_j₅F c
  have g₁ : (s₁F ℓ r).eval x = c.l₁.pos := eval_sgF c 0
  have g₂ : (s₂F ℓ r).eval x = c.l₂.pos := eval_sgF c 1
  have g₃ : (s₃F ℓ r).eval x = c.l₃.pos := eval_sgF c 2
  have g₄ : (s₄F ℓ r).eval x = c.l₄.pos := eval_sgF c 3
  have g₅ : (s₅F ℓ r).eval x = c.l₅.pos := eval_sgF c 4
  -- the tests
  have lt₁ : (ltConst (j₁F ℓ r) (nbits r (2 * T))).eval x = true ↔ (c.l₁.var : ℕ) < 2 * T := by
    rw [eval_ltN h1 hT, e₁]
  have lt₂ : (ltConst (j₂F ℓ r) (nbits r (2 * T))).eval x = true ↔ (c.l₂.var : ℕ) < 2 * T := by
    rw [eval_ltN h2 hT, e₂]
  have eq₁₃ : (eqFields (j₁F ℓ r) (j₃F ℓ r)).eval x = true ↔
      (c.l₁.var : ℕ) = (c.l₃.var : ℕ) := by
    rw [eval_eqF h1 (length_j₃F ℓ r), e₁, e₃]
  have add₂₃ : (addConstRel (j₂F ℓ r) (j₃F ℓ r) (nbits r (2 * T))).eval x = true ↔
      (c.l₃.var : ℕ) = (c.l₂.var : ℕ) + 2 * T := by
    rw [eval_addN h2 (length_j₃F ℓ r) hT, e₂, e₃]
  have eq₃₄ : (eqFields (j₃F ℓ r) (j₄F ℓ r)).eval x = true ↔
      (c.l₃.var : ℕ) = (c.l₄.var : ℕ) := by
    rw [eval_eqF (length_j₃F ℓ r) (length_j₄F ℓ r), e₃, e₄]
  have eq₄₅ : (eqFields (j₄F ℓ r) (j₅F ℓ r)).eval x = true ↔
      (c.l₄.var : ℕ) = (c.l₅.var : ℕ) := by
    rw [eval_eqF (length_j₄F ℓ r) (length_j₅F ℓ r), e₄, e₅]
  have par₁ : ((j₁F ℓ r).headD (const false)).eval x = true ↔ ¬ (c.l₁.var : ℕ) % 2 = 0 := by
    rw [eval_headD_iff hne₁, e₁]
  have par₂ : ((j₂F ℓ r).headD (const false)).eval x = true ↔ ¬ (c.l₂.var : ℕ) % 2 = 0 := by
    rw [eval_headD_iff hne₂, e₂]
  rw [linkFml, eval_orList_eq_true]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    eval_andList₃, eval_andList₂, eval_not_iff, eval_xor_iff, lt₁, lt₂, eq₁₃, add₂₃, eq₃₄, eq₄₅,
    par₁, par₂, g₁, g₂, g₃, g₄, g₅, Link]
  constructor
  · rintro (⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inl ⟨a, b, d⟩
    · exact Or.inr (Or.inl ⟨a, b, d⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using d⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, d⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using d⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b⟩))))))
  · rintro (⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b, d⟩ | ⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inl ⟨a, b, d⟩
    · exact Or.inr (Or.inl ⟨a, b, d⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, d⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using d⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, d⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, by simpa using d⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b⟩))))))

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Decoupled -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The decoupled describer, and the clauses it describes

The describer of `lem:decoupled-5sat`: the 3SAT describer of `thm:succinct-sat`, its inputs
renamed into the five-block layout, in disjunction with the link formula of `Link.lean`, all
flattened once to a circuit. `mem_formula5_iff` is the bridge — a clause is accepted exactly
when the 3-clause of its last three literals is accepted by the 3SAT describer, or the clause
satisfies one of the eight link conditions (`planning/decoupled-5sat.md`, A1c).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## Where the 3SAT describer's inputs go -/

/-- The renaming: the `3r` index bits of the 3SAT describer sit after the two answer
indices, and its three signs after the two answer signs. -/
def rho (ℓ r : ℕ) (k : ℕ) : ℕ := if k < 3 * r then k + 2 * ℓ else k + 2 * ℓ + 2

/-- The 3-clause of the last three literals of a decoupled clause. -/
def lastThree {ℓ r : ℕ}
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))) :
    Clause3 (Fin (2 ^ r)) := ⟨c.l₃, c.l₄, c.l₅⟩

/-! ## The renaming reads the right bits -/

theorem getD_append_right {α : Type*} (pre u : List α) (d : α) (t : ℕ) :
    (pre ++ u).getD (pre.length + t) d = u.getD t d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem drop_two' {ℓ r : ℕ}
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r))) :
    (clauseInput5 ℓ r c).drop (2 * ℓ) =
      (bitsOfNat r c.l₃.var ++ bitsOfNat r c.l₄.var ++ bitsOfNat r c.l₅.var) ++ sgList c := by
  rw [drop_two, List.append_assoc, List.append_assoc]

/-- **The renaming reads the 3SAT describer's clause off the five-block input.** -/
theorem getD_rho {ℓ r : ℕ}
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ r)) (Fin (2 ^ r)) (Fin (2 ^ r)))
    {k : ℕ} (hk : k < 3 * r + 3) :
    (clauseInput5 ℓ r c).getD (rho ℓ r k) false =
      (clauseInput r (lastThree c)).getD k false := by
  set pre : BitStr :=
    bitsOfNat r c.l₃.var ++ bitsOfNat r c.l₄.var ++ bitsOfNat r c.l₅.var with hpre
  have hlen : pre.length = 3 * r := by rw [hpre]; simp [length_bitsOfNat]; omega
  have h5 : clauseInput r (lastThree c) = pre ++ [c.l₃.pos, c.l₄.pos, c.l₅.pos] := by
    rw [clauseInput, hpre, lastThree]
  rcases lt_or_ge k (3 * r) with h | h
  · rw [rho, if_pos h, Nat.add_comm k (2 * ℓ), ← getD_drop_eq, drop_two',
      List.getD_append pre (sgList c) false _ (by rw [hlen]; exact h), h5,
      List.getD_append pre _ false _ (by rw [hlen]; exact h)]
  · obtain ⟨t, rfl⟩ : ∃ t, k = 3 * r + t := ⟨k - 3 * r, by omega⟩
    have ht : t < 3 := by omega
    have hL : (clauseInput5 ℓ r c).getD (rho ℓ r (3 * r + t)) false =
        (sgList c).getD (t + 2) false := by
      rw [rho, if_neg (by omega),
        show 3 * r + t + 2 * ℓ + 2 = sgOff ℓ r + (t + 2) from by unfold sgOff; omega]
      show (Fml.inp (sgOff ℓ r + (t + 2))).eval
        (fun i => (clauseInput5 ℓ r c).getD i false) = _
      exact eval_sgF c (t + 2)
    rw [hL, h5, show 3 * r + t = pre.length + t from by rw [hlen], getD_append_right]
    interval_cases t <;> rfl

/-! ## The shifted candidate

The 3SAT describer's inputs cannot be *renamed* into the five-block layout by a program: the
renaming is `k ↦ k + 2ℓ` below `3r` and `k ↦ k + 2ℓ + 2` above, and deciding which needs a
comparison of two binary numbers, which the ambient model does not have. So the describer is
rebuilt on the shifted layout instead — the candidate reads its three field records at the
bases `2ℓ`, `2ℓ + r`, `2ℓ + 2r` and its three signs at `2ℓ + 3r + 2, 3, 4`. That is cheaper
in both directions: every offset is unary, so the program is the one S3 already has, and the
correctness goes straight through `eval_tableauPlusF` instead of through the renaming. -/

/-- A slice of the five-block input at a shifted base is the 3SAT describer's own slice. -/
theorem ibOf_shift {ℓ m b : ℕ}
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ m)) (Fin (2 ^ m)) (Fin (2 ^ m)))
    (h : b + m ≤ 3 * m) :
    ibOf (2 * ℓ + b) m (fun i => (clauseInput5 ℓ m c).getD i false) =
      ibOf b m (fun i => (clauseInput m (lastThree c)).getD i false) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < m := by simpa using h1
  have hr := getD_rho c (k := b + i) (by omega)
  rw [rho, if_pos (by omega)] at hr
  simp only [ibOf, List.getElem_map, List.getElem_range']
  rw [show 2 * ℓ + b + 1 * i = b + i + 2 * ℓ from by omega, hr]
  congr 1
  omega

/-- The candidate of the decoupled describer: the three field records at the shifted bases and
the three auxiliary signs. -/
noncomputable def candOf5 (ℓ e T : ℕ) : CandF :=
  ⟨litFields e Gc T (2 * ℓ), inp (2 * ℓ + 3 * mOf e Gc + 2),
    litFields e Gc T (2 * ℓ + mOf e Gc), inp (2 * ℓ + 3 * mOf e Gc + 3),
    litFields e Gc T (2 * ℓ + 2 * mOf e Gc), inp (2 * ℓ + 3 * mOf e Gc + 4)⟩

theorem candOf5_lengths (ℓ e T : ℕ) : (candOf5 ℓ e T).Lengths e Gc :=
  ⟨litFields_lengths e Gc T _, litFields_lengths e Gc T _, litFields_lengths e Gc T _⟩

theorem candOf5_inputsLt (ℓ e T : ℕ) :
    (candOf5 ℓ e T).InputsLt (2 * ℓ + 3 * mOf e Gc + 5) where
  A₁ := litFields_inputsLt e Gc T _ _ (by omega)
  σ₁ := by show 2 * ℓ + 3 * mOf e Gc + 2 < 2 * ℓ + 3 * mOf e Gc + 5; omega
  A₂ := litFields_inputsLt e Gc T _ _ (by omega)
  σ₂ := by show 2 * ℓ + 3 * mOf e Gc + 3 < 2 * ℓ + 3 * mOf e Gc + 5; omega
  A₃ := litFields_inputsLt e Gc T _ _ (by omega)
  σ₃ := by show 2 * ℓ + 3 * mOf e Gc + 4 < 2 * ℓ + 3 * mOf e Gc + 5; omega

/-- **The shifted candidate reads the 3SAT describer's clause.** -/
theorem evalCand_candOf5 (ℓ e T : ℕ)
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ mOf e Gc)) (Fin (2 ^ mOf e Gc))
      (Fin (2 ^ mOf e Gc))) (hT : T ≤ Sof e) :
    evalCand (candOf5 ℓ e T) (fun i => (clauseInput5 ℓ (mOf e Gc) c).getD i false) =
      candOfClause e T (lastThree c) := by
  have hlf : ∀ b, b + mOf e Gc ≤ 3 * mOf e Gc →
      evalFields (litFields e Gc T (2 * ℓ + b))
          (fun i => (clauseInput5 ℓ (mOf e Gc) c).getD i false) =
        fieldsOf e Gc T (bitsOfNat (mOf e Gc) (lastThree c).l₁.var) ∨ True := fun _ _ => Or.inr trivial
  clear hlf
  have key : ∀ b, b + mOf e Gc ≤ 3 * mOf e Gc →
      evalFields (litFields e Gc T (2 * ℓ + b))
          (fun i => (clauseInput5 ℓ (mOf e Gc) c).getD i false) =
        fieldsOf e Gc T (ibOf b (mOf e Gc)
          (fun i => (clauseInput (mOf e Gc) (lastThree c)).getD i false)) := by
    intro b hb
    rw [evalFields_litFields e Gc T (2 * ℓ + b) _ hT, ibOf_shift c hb]
  have hs : ∀ t : ℕ, t < 3 →
      (Fml.inp (2 * ℓ + 3 * mOf e Gc + (t + 2))).eval
          (fun i => (clauseInput5 ℓ (mOf e Gc) c).getD i false) =
        (sgList c).getD (t + 2) false := by
    intro t _
    have := eval_sgF c (t + 2)
    rwa [show sgOff ℓ (mOf e Gc) + (t + 2) = 2 * ℓ + 3 * mOf e Gc + (t + 2) from by
      unfold sgOff; omega] at this
  have h0 := key 0 (by omega)
  have h1 := key (mOf e Gc) (by omega)
  have h2 := key (2 * mOf e Gc) (by omega)
  have g0 := hs 0 (by omega)
  have g1 := hs 1 (by omega)
  have g2 := hs 2 (by omega)
  simp only [evalCand, candOf5, candOfClause, lastThree]
  rw [show 2 * ℓ + 0 = 2 * ℓ from by omega] at h0
  rw [show 2 * ℓ + 3 * mOf e Gc + 2 = 2 * ℓ + 3 * mOf e Gc + (0 + 2) from by omega]
  rw [show 2 * ℓ + 3 * mOf e Gc + 3 = 2 * ℓ + 3 * mOf e Gc + (1 + 2) from by omega]
  rw [show 2 * ℓ + 3 * mOf e Gc + 4 = 2 * ℓ + 3 * mOf e Gc + (2 + 2) from by omega]
  rw [h0, h1, h2, g0, g1, g2, ibOf_clauseInput_zero, ibOf_clauseInput_one,
    ibOf_clauseInput_two]
  rfl

/-! ## The describer -/

/-- The tableau half of the describer's formula, on the shifted candidate. -/
noncomputable def descBody5 (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Fml :=
  tableauPlusF e Gc T (tabsOf e T D n x y (litFields e Gc T (2 * ℓ))) [5, 6]
    (tplsOf Gc chk) (candOf5 ℓ e T)

/-- The formula of the decoupled describer. -/
noncomputable def descFml5 (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Fml :=
  or (descBody5 ℓ T e D n x y) (linkFml ℓ (mOf e Gc) T)

/-- **The decoupled describer circuit**: the flattening of `descFml5` on `2ℓ + 3r + 5`
inputs. -/
noncomputable def descCirc5 (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Circuit :=
  (descFml5 ℓ T e D n x y).toCircuit (2 * ℓ + 3 * mOf e Gc + 5)

theorem descCirc5_inputs (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descCirc5 ℓ T e D n x y).inputs = 2 * ℓ + 3 * mOf e Gc + 5 := rfl

theorem descFml5_inputsLt (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)
    (hℓr : ℓ ≤ mOf e Gc) :
    (descFml5 ℓ T e D n x y).InputsLt (2 * ℓ + 3 * mOf e Gc + 5) :=
  InputsLt.or'
    (InputsLt.tableauPlusF e Gc T _
      (tabsOf_inputsLt e T D n x y (candOf5_inputsLt ℓ e T).A₁) _ _ (candOf5_inputsLt ℓ e T))
    (InputsLt.linkFml ℓ (mOf e Gc) T hℓr)

theorem descCirc5_wellFormed (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)
    (hℓr : ℓ ≤ mOf e Gc) : (descCirc5 ℓ T e D n x y).WellFormed :=
  Fml.toCircuit_wellFormed _ (descFml5_inputsLt ℓ T e D n x y hℓr)

/-- **What the decoupled describer accepts**: a clause is accepted exactly when the 3-clause
of its last three literals is accepted by the 3SAT describer, or the clause satisfies one of
the eight link conditions. -/
theorem mem_formula5_iff (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)
    (hℓr : ℓ ≤ mOf e Gc) (hr : 1 ≤ mOf e Gc) (hT2 : 2 * T < 2 ^ mOf e Gc)
    (hT : T ≤ Sof e) (hlen : FixedLen e D n T x y) (hTm : T + 3 < 2 ^ W e)
    (c : Clause5 (Fin (2 ^ ℓ)) (Fin (2 ^ ℓ)) (Fin (2 ^ mOf e Gc)) (Fin (2 ^ mOf e Gc))
      (Fin (2 ^ mOf e Gc))) :
    c ∈ (descCirc5 ℓ T e D n x y).formula5 ℓ (mOf e Gc) ↔
      lastThree c ∈ (descCirc e T D n x y).formula3 (mOf e Gc) ∨
        Link ℓ (mOf e Gc) T c := by
  have hbody := eval_tableauPlusF e T (candOf5_lengths ℓ e T)
    (fun i => (clauseInput5 ℓ (mOf e Gc) c).getD i false)
    (tapeSpec e T D n x y Gc (litFields_lengths e Gc T (2 * ℓ)) hT hlen) (freeSpec D n T x y)
    hTm
  rw [evalCand_candOf5 ℓ e T c hT] at hbody
  have h3 := mem_formula3_iff e T (lastThree c) D n x y hT hlen hTm
  show (descCirc5 ℓ T e D n x y).evalBits (clauseInput5 ℓ (mOf e Gc) c) = true ↔ _
  rw [descCirc5, Fml.evalBits_toCircuit, descFml5, eval_or_iff,
    eval_linkFml hℓr hr hT2 c, h3]
  exact or_congr hbody Iff.rfl

/-! ## What a satisfying five-tuple is

Following the paper: for a fixed triple of indices the three signs of the *other* blocks
range over all of `{0,1}³`, so a decoupled clause is satisfied exactly when the literals of
the blocks the condition constrains are. Rows 8 and 9 therefore read as equalities of whole
blocks, and rows 2 and 3 as equalities of single bits. -/

/-- The index `0` of a block. -/
def zeroIdx (k : ℕ) : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩

/-- A literal of a block that the given assignment falsifies. -/
def offLit {k : ℕ} (w : Fin (2 ^ k) → Bool) : Lit (Fin (2 ^ k)) :=
  ⟨zeroIdx k, !w (zeroIdx k)⟩

@[simp] theorem offLit_eval {k : ℕ} (w : Fin (2 ^ k) → Bool) : (offLit w).eval w = false := by
  cases hw : w (zeroIdx k) <;> simp [offLit, Lit.eval, hw]

/-- Two literals of opposite sign force the two bits to agree. -/
theorem eq_of_lit_or {V W : Type*} (u : V → Bool) (v : W → Bool) (i : V) (j : W)
    (h : ∀ o : Bool, ((Lit.mk i o).eval u || (Lit.mk j (!o)).eval v) = true) : u i = v j := by
  have h1 := h true
  have h2 := h false
  cases hu : u i
  · cases hv : v j
    · rfl
    · simp [Lit.eval, hu, hv] at h1
  · cases hv : v j
    · simp [Lit.eval, hu, hv] at h2
    · rfl

/-- One literal forced true. -/
theorem eq_of_lit {V : Type*} (u : V → Bool) (i : V) (o : Bool)
    (h : (Lit.mk i o).eval u = true) : u i = o := by
  cases o <;> cases hu : u i <;> simp [Lit.eval, hu] at h ⊢

/-- The three-block half: the described 3SAT formula on the three auxiliary blocks. -/
def Tri {r : ℕ} (φ : Cnf3 (Fin (2 ^ r))) (w₁ w₂ w₃ : Fin (2 ^ r) → Bool) : Prop :=
  ∀ c ∈ φ, (c.l₁.eval w₁ || c.l₂.eval w₂ || c.l₃.eval w₃) = true

/-- The link half: what rows 2 to 9 force. -/
structure LinkSat (ℓ r T : ℕ) (a b : Fin (2 ^ ℓ) → Bool) (w₁ w₂ w₃ : Fin (2 ^ r) → Bool) :
    Prop where
  aLow : ∀ (i : Fin (2 ^ ℓ)) (j : Fin (2 ^ r)), (i : ℕ) < 2 * T → (i : ℕ) = (j : ℕ) →
    a i = w₁ j
  bLow : ∀ (i : Fin (2 ^ ℓ)) (j : Fin (2 ^ r)), (i : ℕ) < 2 * T → (j : ℕ) = (i : ℕ) + 2 * T →
    b i = w₁ j
  aPad : ∀ i : Fin (2 ^ ℓ), ¬ (i : ℕ) < 2 * T → a i = decide ((i : ℕ) % 2 = 0)
  bPad : ∀ i : Fin (2 ^ ℓ), ¬ (i : ℕ) < 2 * T → b i = decide ((i : ℕ) % 2 = 0)
  w12 : ∀ i j : Fin (2 ^ r), (i : ℕ) = (j : ℕ) → w₁ i = w₂ j
  w23 : ∀ i j : Fin (2 ^ r), (i : ℕ) = (j : ℕ) → w₂ i = w₃ j

/-- **The two halves of satisfaction.** -/
theorem sat_formula5_iff (ℓ T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)
    (hℓr : ℓ ≤ mOf e Gc) (hr : 1 ≤ mOf e Gc) (hT2 : 2 * T < 2 ^ mOf e Gc)
    (hT : T ≤ Sof e) (hlen : FixedLen e D n T x y) (hTm : T + 3 < 2 ^ W e)
    (a b : Fin (2 ^ ℓ) → Bool) (w₁ w₂ w₃ : Fin (2 ^ mOf e Gc) → Bool) :
    ((descCirc5 ℓ T e D n x y).formula5 ℓ (mOf e Gc)).Sat a b w₁ w₂ w₃ ↔
      Tri ((descCirc e T D n x y).formula3 (mOf e Gc)) w₁ w₂ w₃ ∧
        LinkSat ℓ (mOf e Gc) T a b w₁ w₂ w₃ := by
  constructor
  · intro hsat
    have key : ∀ c, (lastThree c ∈ (descCirc e T D n x y).formula3 (mOf e Gc) ∨
        Link ℓ (mOf e Gc) T c) → Clause5.eval a b w₁ w₂ w₃ c = true := fun c hc =>
      hsat c ((mem_formula5_iff ℓ T e D n x y hℓr hr hT2 hT hlen hTm c).mpr hc)
    refine ⟨?_, ?_⟩
    · intro c₃ hc₃
      have h := key ⟨offLit a, offLit b, c₃.l₁, c₃.l₂, c₃.l₃⟩ (Or.inl hc₃)
      simpa [Clause5.eval] using h
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hi hij
        refine eq_of_lit_or a w₁ i j fun o => ?_
        have h := key ⟨⟨i, o⟩, offLit b, ⟨j, !o⟩, offLit w₂, offLit w₃⟩
          (Or.inr (Or.inl ⟨hi, hij, by simp⟩))
        simpa [Clause5.eval] using h
      · intro i j hi hij
        refine eq_of_lit_or b w₁ i j fun o => ?_
        have h := key ⟨offLit a, ⟨i, o⟩, ⟨j, !o⟩, offLit w₂, offLit w₃⟩
          (Or.inr (Or.inr (Or.inl ⟨hi, hij, by simp⟩)))
        simpa [Clause5.eval] using h
      · intro i hi
        rcases Nat.eq_zero_or_pos ((i : ℕ) % 2) with hp | hp
        · have h := key ⟨⟨i, true⟩, offLit b, offLit w₁, offLit w₂, offLit w₃⟩
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hp, rfl⟩))))
          have := eq_of_lit a i true (by simpa [Clause5.eval] using h)
          rw [this, hp]
          rfl
        · have hp' : ¬ (i : ℕ) % 2 = 0 := by omega
          have h := key ⟨⟨i, false⟩, offLit b, offLit w₁, offLit w₂, offLit w₃⟩
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hp', rfl⟩)))))
          have := eq_of_lit a i false (by simpa [Clause5.eval] using h)
          rw [this, decide_eq_false hp']
      · intro i hi
        rcases Nat.eq_zero_or_pos ((i : ℕ) % 2) with hp | hp
        · have h := key ⟨offLit a, ⟨i, true⟩, offLit w₁, offLit w₂, offLit w₃⟩
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hp, rfl⟩))))))
          have := eq_of_lit b i true (by simpa [Clause5.eval] using h)
          rw [this, hp]
          rfl
        · have hp' : ¬ (i : ℕ) % 2 = 0 := by omega
          have h := key ⟨offLit a, ⟨i, false⟩, offLit w₁, offLit w₂, offLit w₃⟩
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, hp', rfl⟩)))))))
          have := eq_of_lit b i false (by simpa [Clause5.eval] using h)
          rw [this, decide_eq_false hp']
      · intro i j hij
        refine eq_of_lit_or w₁ w₂ i j fun o => ?_
        have h := key ⟨offLit a, offLit b, ⟨i, o⟩, ⟨j, !o⟩, offLit w₃⟩
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, by simp⟩))))))))
        simpa [Clause5.eval] using h
      · intro i j hij
        refine eq_of_lit_or w₂ w₃ i j fun o => ?_
        have h := key ⟨offLit a, offLit b, offLit w₁, ⟨i, o⟩, ⟨j, !o⟩⟩
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hij, by simp⟩))))))))
        simpa [Clause5.eval] using h
  · rintro ⟨htri, hlink⟩ c hc
    rcases (mem_formula5_iff ℓ T e D n x y hℓr hr hT2 hT hlen hTm c).mp hc with h3 | hlk
    · have h := htri (lastThree c) h3
      simp only [lastThree, Bool.or_eq_true] at h
      simp only [Clause5.eval, Bool.or_eq_true]
      rcases h with (hc | hd) | he
      · exact Or.inl (Or.inl (Or.inr hc))
      · exact Or.inl (Or.inr hd)
      · exact Or.inr he
    · rcases hlk with ⟨hi, hij, ho⟩ | ⟨hi, hij, ho⟩ | ⟨hi, hp, ho⟩ | ⟨hi, hp, ho⟩ |
        ⟨hi, hp, ho⟩ | ⟨hi, hp, ho⟩ | ⟨hij, ho⟩ | ⟨hij, ho⟩
      · have h := hlink.aLow c.l₁.var c.l₃.var hi hij
        cases hp1 : c.l₁.pos <;> cases hp3 : c.l₃.pos <;> cases hv : w₁ c.l₃.var <;>
          simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.bLow c.l₂.var c.l₃.var hi hij
        cases hp2 : c.l₂.pos <;> cases hp3 : c.l₃.pos <;> cases hv : w₁ c.l₃.var <;>
          simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.aPad c.l₁.var hi
        simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.aPad c.l₁.var hi
        simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.bPad c.l₂.var hi
        simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.bPad c.l₂.var hi
        simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.w12 c.l₃.var c.l₄.var hij
        cases hp3 : c.l₃.pos <;> cases hp4 : c.l₄.pos <;> cases hv : w₂ c.l₄.var <;>
          simp_all [Clause5.eval, Lit.eval]
      · have h := hlink.w23 c.l₄.var c.l₅.var hij
        cases hp4 : c.l₄.pos <;> cases hp5 : c.l₅.pos <;> cases hv : w₃ c.l₅.var <;>
          simp_all [Clause5.eval, Lit.eval]

/-! ## The padding of an answer block -/

/-- Past twice the length of the string, a tape block is the blank cell `10`: `true` at even
positions and `false` at odd ones. This is the parity the audit campaign repaired, and it is
what rows 4 to 7 assert. -/
theorem tapeBits_of_ge {s : BitStr} {T p : ℕ} (hs : s.length ≤ T) (hp : 2 * T ≤ p) :
    tapeBits s p = decide (p % 2 = 0) := by
  have hnone : s[p / 2]? = none := List.getElem?_eq_none (by omega)
  rw [tapeBits, hnone]
  rcases Nat.eq_zero_or_pos (p % 2) with h | h
  · rw [if_pos h, decide_eq_true h]
    rfl
  · rw [if_neg (by omega), decide_eq_false (by omega)]
    rfl

/-! ## The describer describes the decider -/

/-- **The decoupled describer describes the decider** (`lem:decoupled-5sat`, the description
clause). -/
theorem describes5 (𝒟 : Decider) (ℓ T e : ℕ) (n : ℕ) (x y : BitStr)
    (hℓ : 2 * T ≤ 2 ^ ℓ) (hℓr : ℓ ≤ mOf e Gc) (hr : 1 ≤ mOf e Gc)
    (h4T : 4 * T ≤ 2 ^ mOf e Gc) (hTle : T ≤ Sof e)
    (hlen : FixedLen e 𝒟.prog n T x y) (hTm : T + 3 < 2 ^ W e)
    (hrb : ∀ ap bp : BitStr, ap.length ≤ T → bp.length ≤ T →
      runBound 𝒟.prog n x y ap bp T ≤ Sof e) :
    (descCirc5 ℓ T e 𝒟.prog n x y).DescribesDecider ℓ (mOf e Gc) 𝒟 n x y T := by
  have hT : 2 * T < 2 ^ mOf e Gc := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · simp
    · omega
  have hiff := extendsAnswers_iff 𝒟 n T x y e hTle hlen hTm hrb h4T
  intro a b
  constructor
  · rintro ⟨w₁, w₂, w₃, hsat⟩
    obtain ⟨htri, hlink⟩ :=
      (sat_formula5_iff ℓ T e 𝒟.prog n x y hℓr hr hT hTle hlen hTm a b w₁ w₂ w₃).mp hsat
    have h12 : ∀ i, w₁ i = w₂ i := fun i => hlink.w12 i i rfl
    have h23 : ∀ i, w₂ i = w₃ i := fun i => hlink.w23 i i rfl
    have e12 : w₁ = w₂ := funext h12
    have e23 : w₂ = w₃ := funext h23
    have hsat3 : ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc)).Sat w₁ := by
      intro c₃ hc₃
      have h := htri c₃ hc₃
      rw [← e23, ← e12] at h
      exact h
    have hext : ExtendsAnswers h4T ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc))
        (fun j : Fin (2 * T) => a ⟨j, by omega⟩) (fun j : Fin (2 * T) => b ⟨j, by omega⟩) := by
      refine ⟨w₁, fun j => ?_, fun j => ?_, hsat3⟩
      · exact (hlink.aLow ⟨j, by omega⟩ ⟨j, by omega⟩ j.isLt rfl).symm
      · exact (hlink.bLow ⟨j, by omega⟩ ⟨2 * T + j, by omega⟩ j.isLt (by simp; omega)).symm
    obtain ⟨ap, bp, hap, hbp, ha, hb, hacc⟩ := hiff _ _ |>.mp hext
    refine ⟨ap, bp, hap, hbp, fun j => ?_, fun j => ?_, hacc⟩
    · rcases lt_or_ge (j : ℕ) (2 * T) with hj | hj
      · exact ha ⟨j, hj⟩
      · rw [hlink.aPad j (by omega), tapeBits_of_ge hap hj]
    · rcases lt_or_ge (j : ℕ) (2 * T) with hj | hj
      · exact hb ⟨j, hj⟩
      · rw [hlink.bPad j (by omega), tapeBits_of_ge hbp hj]
  · rintro ⟨ap, bp, hap, hbp, ha, hb, hacc⟩
    obtain ⟨w, hw1, hw2, hsat3⟩ := hiff (fun j : Fin (2 * T) => a ⟨j, by omega⟩)
      (fun j : Fin (2 * T) => b ⟨j, by omega⟩) |>.mpr
      ⟨ap, bp, hap, hbp, fun j => by simpa using ha ⟨j, by omega⟩,
        fun j => by simpa using hb ⟨j, by omega⟩, hacc⟩
    refine ⟨w, w, w, ?_⟩
    rw [sat_formula5_iff ℓ T e 𝒟.prog n x y hℓr hr hT hTle hlen hTm a b w w w]
    refine ⟨fun c₃ hc₃ => hsat3 c₃ hc₃, ⟨?_, ?_, ?_, ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
    · intro i j hi hij
      have h := hw1 ⟨(i : ℕ), hi⟩
      calc a i = a ⟨(i : ℕ), by omega⟩ := rfl
        _ = w ⟨(i : ℕ), by omega⟩ := h.symm
        _ = w j := congrArg w (Fin.ext hij)
    · intro i j hi hij
      have h := hw2 ⟨(i : ℕ), hi⟩
      calc b i = b ⟨(i : ℕ), by omega⟩ := rfl
        _ = w ⟨2 * T + (i : ℕ), by omega⟩ := h.symm
        _ = w j := congrArg w (Fin.ext (by simp; omega))
    · intro i hi
      rw [ha i, tapeBits_of_ge hap (by omega)]
    · intro i hi
      rw [hb i, tapeBits_of_ge hbp (by omega)]
    · exact congrArg w (Fin.ext hij)
    · exact congrArg w (Fin.ext hij)

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Link6 -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The link clauses of the windowed describer

The windowed describer of `MIPRE.SAT.WindowDescriber` (slice P4g of the Aldous–Lyons track) ties
three input blocks to the first `4T` variables of three witness blocks, which carry the
tableau of `thm:succinct-sat`: the first and third blocks to the consecutive windows
`[0, 2^ℓa)` and `[2^ℓa, 2^ℓa + 2^ℓc)` of the tape encoding of the first answer, the second to
the window `[2T, 2T + 2^ℓb)` of that of the second, and it makes the three witness blocks
agree. There are five rows, the analogue of rows 2, 3, 8 and 9 of `Link.lean`; nothing pins the
tape outside the windows, which the decider's own checks of its input lengths do.

`Link6` is the disjunction of the five conditions on a decoded clause and `link6Fml` the formula
that decides it on the `ℓa + ℓb + ℓc + 3r + 6` input bits, with `eval_link6Fml` their
equivalence. Every comparison is made at width `r`, the window indices zero-padded.
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## The input layout -/

section Layout

variable (ℓa ℓb ℓc r : ℕ)

/-- The offset of the three witness indices. -/
def wOff : ℕ := ℓa + ℓb + ℓc

/-- The offset of the six signs. -/
def sgOff6 : ℕ := wOff ℓa ℓb ℓc + 3 * r

/-- The three window indices, zero-padded to `r` bits, and the three witness indices. -/
def k₁F : List Fml := padTo r (field 0 ℓa)
def k₂F : List Fml := padTo r (field ℓa ℓb)
def k₃F : List Fml := padTo r (field (ℓa + ℓb) ℓc)
def k₄F : List Fml := field (wOff ℓa ℓb ℓc) r
def k₅F : List Fml := field (wOff ℓa ℓb ℓc + r) r
def k₆F : List Fml := field (wOff ℓa ℓb ℓc + 2 * r) r

/-- The `k`-th of the six signs. -/
def t₀F (k : ℕ) : Fml := inp (sgOff6 ℓa ℓb ℓc r + k)

theorem length_k₁F (h : ℓa ≤ r) : (k₁F ℓa r).length = r := by
  rw [k₁F, length_padTo _ _ (by rw [length_field]; exact h)]

theorem length_k₂F (h : ℓb ≤ r) : (k₂F ℓa ℓb r).length = r := by
  rw [k₂F, length_padTo _ _ (by rw [length_field]; exact h)]

theorem length_k₃F (h : ℓc ≤ r) : (k₃F ℓa ℓb ℓc r).length = r := by
  rw [k₃F, length_padTo _ _ (by rw [length_field]; exact h)]

@[simp] theorem length_k₄F : (k₄F ℓa ℓb ℓc r).length = r := length_field _ _
@[simp] theorem length_k₅F : (k₅F ℓa ℓb ℓc r).length = r := length_field _ _
@[simp] theorem length_k₆F : (k₆F ℓa ℓb ℓc r).length = r := length_field _ _

end Layout

/-! ## The five conditions -/

variable (ℓa ℓb ℓc r T : ℕ)

/-- **The link conditions** on a decoupled clause of the windowed describer. -/
def Link6 (c : Clause6W ℓa ℓb ℓc r) : Prop :=
  ((c.l₄.var : ℕ) = (c.l₁.var : ℕ) ∧ c.l₁.pos ≠ c.l₄.pos) ∨
  ((c.l₄.var : ℕ) = (c.l₂.var : ℕ) + 2 * T ∧ c.l₂.pos ≠ c.l₄.pos) ∨
  ((c.l₄.var : ℕ) = (c.l₃.var : ℕ) + 2 ^ ℓa ∧ c.l₃.pos ≠ c.l₄.pos) ∨
  ((c.l₄.var : ℕ) = (c.l₅.var : ℕ) ∧ c.l₄.pos ≠ c.l₅.pos) ∨
  ((c.l₅.var : ℕ) = (c.l₆.var : ℕ) ∧ c.l₅.pos ≠ c.l₆.pos)

/-- The formula deciding `Link6` on the `ℓa + ℓb + ℓc + 3r + 6` input bits. -/
def link6Fml : Fml :=
  orList [
    andList [eqFields (k₁F ℓa r) (k₄F ℓa ℓb ℓc r), xor (t₀F ℓa ℓb ℓc r 0) (t₀F ℓa ℓb ℓc r 3)],
    andList [addConstRel (k₂F ℓa ℓb r) (k₄F ℓa ℓb ℓc r) (nbits r (2 * T)),
      xor (t₀F ℓa ℓb ℓc r 1) (t₀F ℓa ℓb ℓc r 3)],
    andList [addConstRel (k₃F ℓa ℓb ℓc r) (k₄F ℓa ℓb ℓc r) (nbits r (2 ^ ℓa)),
      xor (t₀F ℓa ℓb ℓc r 2) (t₀F ℓa ℓb ℓc r 3)],
    andList [eqFields (k₄F ℓa ℓb ℓc r) (k₅F ℓa ℓb ℓc r),
      xor (t₀F ℓa ℓb ℓc r 3) (t₀F ℓa ℓb ℓc r 4)],
    andList [eqFields (k₅F ℓa ℓb ℓc r) (k₆F ℓa ℓb ℓc r),
      xor (t₀F ℓa ℓb ℓc r 4) (t₀F ℓa ℓb ℓc r 5)]]

theorem InputsLt.link6Fml : (link6Fml ℓa ℓb ℓc r T).InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) := by
  have hk₁ : ∀ f ∈ k₁F ℓa r, f.InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) :=
    InputsLt.padTo (InputsLt.field (by omega))
  have hk₂ : ∀ f ∈ k₂F ℓa ℓb r, f.InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) :=
    InputsLt.padTo (InputsLt.field (by omega))
  have hk₃ : ∀ f ∈ k₃F ℓa ℓb ℓc r, f.InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) :=
    InputsLt.padTo (InputsLt.field (by omega))
  have hk₄ : ∀ f ∈ k₄F ℓa ℓb ℓc r, f.InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) :=
    InputsLt.field (by unfold wOff; omega)
  have hk₅ : ∀ f ∈ k₅F ℓa ℓb ℓc r, f.InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) :=
    InputsLt.field (by unfold wOff; omega)
  have hk₆ : ∀ f ∈ k₆F ℓa ℓb ℓc r, f.InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) :=
    InputsLt.field (by unfold wOff; omega)
  have ht : ∀ k, k < 6 → (t₀F ℓa ℓb ℓc r k).InputsLt (ℓa + ℓb + ℓc + 3 * r + 6) := by
    intro k hk
    show sgOff6 ℓa ℓb ℓc r + k < ℓa + ℓb + ℓc + 3 * r + 6
    unfold sgOff6 wOff; omega
  refine InputsLt.orList _ ?_
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.eqFields hk₁ hk₄)
      (InputsLt.list_cons (InputsLt.xor (ht 0 (by omega)) (ht 3 (by omega))) InputsLt.list_nil))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.addConstRel _ hk₂ hk₄)
      (InputsLt.list_cons (InputsLt.xor (ht 1 (by omega)) (ht 3 (by omega))) InputsLt.list_nil))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.addConstRel _ hk₃ hk₄)
      (InputsLt.list_cons (InputsLt.xor (ht 2 (by omega)) (ht 3 (by omega))) InputsLt.list_nil))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.eqFields hk₄ hk₅)
      (InputsLt.list_cons (InputsLt.xor (ht 3 (by omega)) (ht 4 (by omega))) InputsLt.list_nil))
  · exact InputsLt.andList _ (InputsLt.list_cons (InputsLt.eqFields hk₅ hk₆)
      (InputsLt.list_cons (InputsLt.xor (ht 4 (by omega)) (ht 5 (by omega))) InputsLt.list_nil))

/-! ## The slices of a clause's input -/

section Slices

variable {ℓa ℓb ℓc r : ℕ} (c : Clause6W ℓa ℓb ℓc r)

/-- The six signs, as a list. -/
def sgList6 : BitStr := [c.l₁.pos, c.l₂.pos, c.l₃.pos, c.l₄.pos, c.l₅.pos, c.l₆.pos]

theorem clauseInput6_eq : clauseInput6 ℓa ℓb ℓc r c =
    bitsOfNat ℓa c.l₁.var ++ (bitsOfNat ℓb c.l₂.var ++ (bitsOfNat ℓc c.l₃.var ++
      (bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++ (bitsOfNat r c.l₆.var ++
        sgList6 c))))) := by
  simp only [clauseInput6, sgList6, List.append_assoc]

theorem drop6_one : (clauseInput6 ℓa ℓb ℓc r c).drop ℓa =
    bitsOfNat ℓb c.l₂.var ++ (bitsOfNat ℓc c.l₃.var ++ (bitsOfNat r c.l₄.var ++
      (bitsOfNat r c.l₅.var ++ (bitsOfNat r c.l₆.var ++ sgList6 c)))) := by
  rw [clauseInput6_eq, List.drop_left' (by rw [length_bitsOfNat])]

theorem drop6_two : (clauseInput6 ℓa ℓb ℓc r c).drop (ℓa + ℓb) =
    bitsOfNat ℓc c.l₃.var ++ (bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++
      (bitsOfNat r c.l₆.var ++ sgList6 c))) := by
  rw [← List.drop_drop, drop6_one, List.drop_left' (by rw [length_bitsOfNat])]

theorem drop6_three : (clauseInput6 ℓa ℓb ℓc r c).drop (wOff ℓa ℓb ℓc) =
    bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++ (bitsOfNat r c.l₆.var ++ sgList6 c)) := by
  rw [wOff, ← List.drop_drop, drop6_two, List.drop_left' (by rw [length_bitsOfNat])]

theorem drop6_four : (clauseInput6 ℓa ℓb ℓc r c).drop (wOff ℓa ℓb ℓc + r) =
    bitsOfNat r c.l₅.var ++ (bitsOfNat r c.l₆.var ++ sgList6 c) := by
  rw [← List.drop_drop, drop6_three, List.drop_left' (by rw [length_bitsOfNat])]

theorem drop6_five : (clauseInput6 ℓa ℓb ℓc r c).drop (wOff ℓa ℓb ℓc + 2 * r) =
    bitsOfNat r c.l₆.var ++ sgList6 c := by
  rw [show wOff ℓa ℓb ℓc + 2 * r = wOff ℓa ℓb ℓc + r + r by omega, ← List.drop_drop, drop6_four,
    List.drop_left' (by rw [length_bitsOfNat])]

theorem drop6_signs : (clauseInput6 ℓa ℓb ℓc r c).drop (sgOff6 ℓa ℓb ℓc r) = sgList6 c := by
  rw [show sgOff6 ℓa ℓb ℓc r = wOff ℓa ℓb ℓc + 2 * r + r by unfold sgOff6; omega,
    ← List.drop_drop, drop6_five, List.drop_left' (by rw [length_bitsOfNat])]

theorem val_k₁F :
    val (k₁F ℓa r) (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) = (c.l₁.var : ℕ) := by
  rw [k₁F, val_padTo, val, bitsOf_field]
  show bitsVal (ibOf 0 ℓa _) = _
  rw [ibOf_getD _ 0 ℓa (by rw [length_clauseInput6]; omega), List.drop_zero, clauseInput6_eq,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₁.var.isLt]

theorem val_k₂F :
    val (k₂F ℓa ℓb r) (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) = (c.l₂.var : ℕ) := by
  rw [k₂F, val_padTo, val, bitsOf_field]
  show bitsVal (ibOf ℓa ℓb _) = _
  rw [ibOf_getD _ ℓa ℓb (by rw [length_clauseInput6]; omega), drop6_one,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₂.var.isLt]

theorem val_k₃F :
    val (k₃F ℓa ℓb ℓc r) (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) =
      (c.l₃.var : ℕ) := by
  rw [k₃F, val_padTo, val, bitsOf_field]
  show bitsVal (ibOf (ℓa + ℓb) ℓc _) = _
  rw [ibOf_getD _ (ℓa + ℓb) ℓc (by rw [length_clauseInput6]; omega), drop6_two,
    List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₃.var.isLt]

theorem val_k₄F :
    val (k₄F ℓa ℓb ℓc r) (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) =
      (c.l₄.var : ℕ) := by
  rw [k₄F, val, bitsOf_field]
  show bitsVal (ibOf (wOff ℓa ℓb ℓc) r _) = _
  rw [ibOf_getD _ (wOff ℓa ℓb ℓc) r (by rw [length_clauseInput6]; unfold wOff; omega),
    drop6_three, List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₄.var.isLt]

theorem val_k₅F :
    val (k₅F ℓa ℓb ℓc r) (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) =
      (c.l₅.var : ℕ) := by
  rw [k₅F, val, bitsOf_field]
  show bitsVal (ibOf (wOff ℓa ℓb ℓc + r) r _) = _
  rw [ibOf_getD _ (wOff ℓa ℓb ℓc + r) r (by rw [length_clauseInput6]; unfold wOff; omega),
    drop6_four, List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₅.var.isLt]

theorem val_k₆F :
    val (k₆F ℓa ℓb ℓc r) (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) =
      (c.l₆.var : ℕ) := by
  rw [k₆F, val, bitsOf_field]
  show bitsVal (ibOf (wOff ℓa ℓb ℓc + 2 * r) r _) = _
  rw [ibOf_getD _ (wOff ℓa ℓb ℓc + 2 * r) r (by rw [length_clauseInput6]; unfold wOff; omega),
    drop6_five, List.take_left' (by rw [length_bitsOfNat]), bitsVal_bitsOfNat,
    Nat.mod_eq_of_lt c.l₆.var.isLt]

theorem eval_t₀F (k : ℕ) :
    (t₀F ℓa ℓb ℓc r k).eval (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) =
      (sgList6 c).getD k false := by
  show (clauseInput6 ℓa ℓb ℓc r c).getD (sgOff6 ℓa ℓb ℓc r + k) false = _
  rw [← getD_drop_eq, drop6_signs]

end Slices

/-! ## The formula decides the conditions -/

/-- **The link formula decides the link conditions.** -/
theorem eval_link6Fml {ℓa ℓb ℓc r T : ℕ} (ha : ℓa ≤ r) (hb : ℓb ≤ r) (hc : ℓc ≤ r)
    (hT : 2 * T < 2 ^ r) (hTa : 2 ^ ℓa < 2 ^ r) (c : Clause6W ℓa ℓb ℓc r) :
    (link6Fml ℓa ℓb ℓc r T).eval (fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false) = true ↔
      Link6 ℓa ℓb ℓc r T c := by
  have h1 := length_k₁F ℓa r ha
  have h2 := length_k₂F ℓa ℓb r hb
  have h3 := length_k₃F ℓa ℓb ℓc r hc
  set x : ℕ → Bool := fun i => (clauseInput6 ℓa ℓb ℓc r c).getD i false with hx
  have e₁ : val (k₁F ℓa r) x = (c.l₁.var : ℕ) := val_k₁F c
  have e₂ : val (k₂F ℓa ℓb r) x = (c.l₂.var : ℕ) := val_k₂F c
  have e₃ : val (k₃F ℓa ℓb ℓc r) x = (c.l₃.var : ℕ) := val_k₃F c
  have e₄ : val (k₄F ℓa ℓb ℓc r) x = (c.l₄.var : ℕ) := val_k₄F c
  have e₅ : val (k₅F ℓa ℓb ℓc r) x = (c.l₅.var : ℕ) := val_k₅F c
  have e₆ : val (k₆F ℓa ℓb ℓc r) x = (c.l₆.var : ℕ) := val_k₆F c
  have g₁ : (t₀F ℓa ℓb ℓc r 0).eval x = c.l₁.pos := eval_t₀F c 0
  have g₂ : (t₀F ℓa ℓb ℓc r 1).eval x = c.l₂.pos := eval_t₀F c 1
  have g₃ : (t₀F ℓa ℓb ℓc r 2).eval x = c.l₃.pos := eval_t₀F c 2
  have g₄ : (t₀F ℓa ℓb ℓc r 3).eval x = c.l₄.pos := eval_t₀F c 3
  have g₅ : (t₀F ℓa ℓb ℓc r 4).eval x = c.l₅.pos := eval_t₀F c 4
  have g₆ : (t₀F ℓa ℓb ℓc r 5).eval x = c.l₆.pos := eval_t₀F c 5
  have eq₁₄ : (eqFields (k₁F ℓa r) (k₄F ℓa ℓb ℓc r)).eval x = true ↔
      (c.l₄.var : ℕ) = (c.l₁.var : ℕ) := by
    rw [eval_eqF h1 (length_k₄F ℓa ℓb ℓc r), e₁, e₄, eq_comm]
  have add₂₄ : (addConstRel (k₂F ℓa ℓb r) (k₄F ℓa ℓb ℓc r) (nbits r (2 * T))).eval x = true ↔
      (c.l₄.var : ℕ) = (c.l₂.var : ℕ) + 2 * T := by
    rw [eval_addN h2 (length_k₄F ℓa ℓb ℓc r) hT, e₂, e₄]
  have add₃₄ : (addConstRel (k₃F ℓa ℓb ℓc r) (k₄F ℓa ℓb ℓc r)
      (nbits r (2 ^ ℓa))).eval x = true ↔
      (c.l₄.var : ℕ) = (c.l₃.var : ℕ) + 2 ^ ℓa := by
    rw [eval_addN h3 (length_k₄F ℓa ℓb ℓc r) hTa, e₃, e₄]
  have eq₄₅ : (eqFields (k₄F ℓa ℓb ℓc r) (k₅F ℓa ℓb ℓc r)).eval x = true ↔
      (c.l₄.var : ℕ) = (c.l₅.var : ℕ) := by
    rw [eval_eqF (length_k₄F ℓa ℓb ℓc r) (length_k₅F ℓa ℓb ℓc r), e₄, e₅]
  have eq₅₆ : (eqFields (k₅F ℓa ℓb ℓc r) (k₆F ℓa ℓb ℓc r)).eval x = true ↔
      (c.l₅.var : ℕ) = (c.l₆.var : ℕ) := by
    rw [eval_eqF (length_k₅F ℓa ℓb ℓc r) (length_k₆F ℓa ℓb ℓc r), e₅, e₆]
  rw [link6Fml, eval_orList_eq_true]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    eval_andList₂, eval_xor_iff, eq₁₄, add₂₄, add₃₄, eq₄₅, eq₅₆, g₁, g₂, g₃, g₄, g₅, g₆, Link6]

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.DecoupledProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The decoupled describer as a program, and `ℓ₀`

`ℓ₀ = ⌈log 2T⌉` is pinned by its specification, `2T ≤ 2^{ℓ₀} < 4T` for `T ≥ 1`, so it cannot
be replaced by the cheaper `Nat.size T + 1`, which is right except at powers of two, where it
gives `4T` and violates the strict bound. Written with `Nat.size` it is one more than
`⌈log T⌉` unless `T` is a power of two, and *that* shows on the bits of `T` as every bit but
the top one being zero — which is a fold, so `ℓ₀` is a program
(`planning/decoupled-5sat.md`, A1e).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

/-! ## `ℓ₀`, the index length of the answer blocks -/

theorem bitsVal_append_singleton : ∀ (l : BitStr) (b : Bool),
    bitsVal (l ++ [b]) = bitsVal l + (if b then 2 ^ l.length else 0)
  | [], b => by cases b <;> simp [Nat.bit_val]
  | a :: l, b => by
    rw [List.cons_append, bitsVal_cons, bitsVal_append_singleton l b, bitsVal_cons,
      List.length_cons, Nat.bit_val, Nat.bit_val, pow_succ]
    cases b <;> cases a <;> simp <;> ring

/-- `⌈log 2T⌉`, read off the bits of `T`. -/
def lOf (T : ℕ) : ℕ :=
  if T.bits.dropLast.any id = false then Nat.size T else Nat.size T + 1

/-- **`ℓ₀` is the ceiling of the logarithm of `2T`.** -/
theorem lOf_spec (T : ℕ) (hT : 1 ≤ T) : 2 * T ≤ 2 ^ lOf T ∧ 2 ^ lOf T < 4 * T := by
  have hsz : 0 < Nat.size T := Nat.size_pos.2 hT
  have hk1 : Nat.size T = (Nat.size T - 1) + 1 := by omega
  have hlow : 2 ^ (Nat.size T - 1) ≤ T := Nat.lt_size.1 (by omega)
  have hhigh : T < 2 ^ ((Nat.size T - 1) + 1) := by rw [← hk1]; exact Nat.lt_size_self T
  have hlen : T.bits.length = (Nat.size T - 1) + 1 := by
    rw [Nat.size_eq_bits_len]; omega
  have hne : T.bits ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hdl : T.bits.dropLast.length = Nat.size T - 1 := by
    rw [List.length_dropLast, hlen]; omega
  have hdlt : bitsVal T.bits.dropLast < 2 ^ (Nat.size T - 1) := by
    rw [← hdl]; exact bitsVal_lt _
  have hval : T = bitsVal T.bits.dropLast +
      (if T.bits.getLast hne then 2 ^ (Nat.size T - 1) else 0) :=
    calc T = bitsVal T.bits := (bitsVal_bits T).symm
      _ = bitsVal (T.bits.dropLast ++ [T.bits.getLast hne]) := by
          rw [List.dropLast_append_getLast hne]
      _ = bitsVal T.bits.dropLast +
            (if T.bits.getLast hne then 2 ^ (Nat.size T - 1) else 0) := by
          rw [bitsVal_append_singleton, hdl]
  have hlast : T.bits.getLast hne = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    rw [hc, if_neg (by simp)] at hval
    omega
  rw [hlast, if_pos rfl] at hval
  rw [lOf]
  by_cases hany : T.bits.dropLast.any id = false
  · have hz : bitsVal T.bits.dropLast = 0 := (bitsVal_eq_zero_iff _).mpr hany
    rw [if_pos hany, hk1, pow_succ]
    omega
  · have hz : bitsVal T.bits.dropLast ≠ 0 := fun h =>
      hany ((bitsVal_eq_zero_iff _).mp h)
    rw [if_neg hany, hk1, pow_succ, pow_succ]
    omega

/-! ## `ℓ₀` as a program -/

noncomputable def orBoolP : PolyTimeFun (Bool × Bool) Bool :=
  PolyTimeFun.ite fst (const true) snd

@[simp] theorem orBoolP_apply (p : Bool × Bool) : orBoolP p = (p.1 || p.2) := by
  cases hp : p.1 <;> simp [orBoolP, hp]

theorem foldl_or_eq_any : ∀ (l : BitStr) (s : Bool),
    l.foldl (fun x a => x || a) s = (s || l.any id)
  | [], s => by simp
  | a :: l, s => by
    rw [List.foldl_cons, foldl_or_eq_any l, List.any_cons]
    cases s <;> cases a <;> simp

/-- Whether a bit string has a set bit. -/
noncomputable def anyTrueP : PolyTimeFun BitStr Bool :=
  PolyTimeFun.congr ((foldlAdd orBoolP (Polynomial.C 3) (by
      intro s a
      cases s <;> cases a <;> simp)).comp ((PolyTimeFun.id _).pair (const false)))
    (fun l => l.any id) (by
      intro l
      simp only [comp_apply, foldlAdd_apply, pair_apply, PolyTimeFun.id_apply, const_apply,
        orBoolP_apply]
      rw [foldl_or_eq_any l false]
      simp)

@[simp] theorem anyTrueP_apply (l : BitStr) : anyTrueP l = l.any id := rfl

theorem length_tail_unary (n : ℕ) : ((unary n).tail).length = n - 1 := by
  rw [List.length_tail, length_unary]

/-- Dropping the last entry of a list. -/
noncomputable def dropLastP {α : Type*} [SizedEncoding α] : PolyTimeFun (List α) (List α) :=
  PolyTimeFun.congr (ap₂ take (PolyTimeFun.id _) (ap₁ tail length)) List.dropLast (by
    intro l
    simp only [ap₂_apply, take_apply, PolyTimeFun.id_apply, ap₁_apply, tail_apply, length_apply,
      length_tail_unary]
    rw [List.dropLast_eq_take])

@[simp] theorem dropLastP_apply {α : Type*} [SizedEncoding α] (l : List α) :
    dropLastP l = l.dropLast := rfl

/-- `ℓ₀`, in unary. -/
noncomputable def lOfU : PolyTimeFun ℕ Unary :=
  PolyTimeFun.ite (anyTrueP.comp (dropLastP.comp PolyTimeFun.natBits))
    (ap₂ addU sizeU (const (unary 1))) sizeU

@[simp] theorem length_lOfU (T : ℕ) : (lOfU T).length = lOf T := by
  rw [lOfU, PolyTimeFun.ite_apply, lOf]
  have hc : (anyTrueP.comp (dropLastP.comp PolyTimeFun.natBits)) T = T.bits.dropLast.any id :=
    rfl
  rw [hc]
  cases h : T.bits.dropLast.any id
  · simp
  · simp

/-- `ℓ₀`. -/
noncomputable def lOfN : PolyTimeFun ℕ ℕ := ap₁ unaryToBin lOfU

@[simp] theorem lOfN_apply (T : ℕ) : lOfN T = lOf T := by
  rw [lOfN, ap₁_apply, unaryToBin_apply, length_lOfU]

/-! ## Padding a field, as a program -/

noncomputable def padToP : PolyTimeFun (Unary × List Fml) (List Fml) :=
  PolyTimeFun.congr (ap₂ append snd (ap₂ replicate (ap₂ drop fst (ap₁ length snd))
      (const (Fml.const false))))
    (fun p => Fml.padTo p.1.length p.2) (by
      rintro ⟨u, fs⟩
      simp only [ap₂_apply, ap₁_apply, append_apply, replicate_apply, drop_apply, snd_apply,
        fst_apply, length_apply, length_unary, List.length_drop, Fml.padTo, const_apply])

@[simp] theorem padToP_apply (p : Unary × List Fml) : padToP p = Fml.padTo p.1.length p.2 := rfl

/-! ## The link formula as a program -/

section Prog5

variable {ι : Type*} [SizedEncoding ι] (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ)
  (lu : PolyTimeFun ι Unary)

/-- `2 ℓ`, in unary. -/
noncomputable def twoLU : PolyTimeFun ι Unary := ap₁ (nsmulU 2) lu

@[simp] theorem length_twoLU (i : ι) : (twoLU lu i).length = 2 * (lu i).length := by
  rw [twoLU, ap₁_apply, length_nsmulU]

/-- The offset of the five signs, in unary. -/
noncomputable def sgOffU : PolyTimeFun ι Unary :=
  ap₂ addU (twoLU lu) (ap₁ (nsmulU 3) (mU eu))

@[simp] theorem length_sgOffU (i : ι) :
    (sgOffU eu lu i).length = sgOff (lu i).length (mOf (eu i).length Gc) := by
  rw [sgOffU, ap₂_apply, length_addU, length_twoLU, ap₁_apply, length_nsmulU, length_mU, sgOff]

/-- The `k`-th of the five signs. -/
noncomputable def sgR (k : ℕ) : PolyTimeFun ι Fml :=
  ap₁ Fml.inpF (ap₁ unaryToBin (ap₂ addU (sgOffU eu lu) (const (unary k))))

@[simp] theorem sgR_apply (k : ℕ) (i : ι) :
    sgR eu lu k i = Fml.inp (sgOff (lu i).length (mOf (eu i).length Gc) + k) := by
  rw [sgR, ap₁_apply, Fml.inpF_apply, ap₁_apply, unaryToBin_apply, ap₂_apply, length_addU,
    length_sgOffU, const_apply, length_unary]

/-- The two answer indices, zero-padded, and the three auxiliary indices. -/
noncomputable def jR₁ : PolyTimeFun ι (List Fml) :=
  ap₂ padToP (mU eu) (ap₂ fieldP (const 0) lu)
noncomputable def jR₂ : PolyTimeFun ι (List Fml) :=
  ap₂ padToP (mU eu) (ap₂ fieldP (ap₁ unaryToBin lu) lu)
noncomputable def jR₃ : PolyTimeFun ι (List Fml) :=
  ap₂ fieldP (ap₁ unaryToBin (twoLU lu)) (mU eu)
noncomputable def jR₄ : PolyTimeFun ι (List Fml) :=
  ap₂ fieldP (ap₁ unaryToBin (ap₂ addU (twoLU lu) (mU eu))) (mU eu)
noncomputable def jR₅ : PolyTimeFun ι (List Fml) :=
  ap₂ fieldP (ap₁ unaryToBin (ap₂ addU (twoLU lu) (ap₁ (nsmulU 2) (mU eu)))) (mU eu)

@[simp] theorem jR₁_apply (i : ι) :
    jR₁ eu lu i = j₁F (lu i).length (mOf (eu i).length Gc) := by
  rw [jR₁, ap₂_apply, padToP_apply, ap₂_apply, fieldP_apply, length_mU, const_apply, j₁F]

@[simp] theorem jR₂_apply (i : ι) :
    jR₂ eu lu i = j₂F (lu i).length (mOf (eu i).length Gc) := by
  rw [jR₂, ap₂_apply, padToP_apply, ap₂_apply, fieldP_apply, length_mU, ap₁_apply,
    unaryToBin_apply, j₂F]

@[simp] theorem jR₃_apply (i : ι) :
    jR₃ eu lu i = j₃F (lu i).length (mOf (eu i).length Gc) := by
  rw [jR₃, ap₂_apply, fieldP_apply, ap₁_apply, unaryToBin_apply, length_twoLU, length_mU, j₃F]

@[simp] theorem jR₄_apply (i : ι) :
    jR₄ eu lu i = j₄F (lu i).length (mOf (eu i).length Gc) := by
  rw [jR₄, ap₂_apply, fieldP_apply, ap₁_apply, unaryToBin_apply, ap₂_apply, length_addU,
    length_twoLU, length_mU, j₄F]

@[simp] theorem jR₅_apply (i : ι) :
    jR₅ eu lu i = j₅F (lu i).length (mOf (eu i).length Gc) := by
  rw [jR₅, ap₂_apply, fieldP_apply, ap₁_apply, unaryToBin_apply, ap₂_apply, length_addU,
    length_twoLU, ap₁_apply, length_nsmulU, length_mU, j₅F]

/-- `2T` on `r` bits. -/
noncomputable def twoTR : PolyTimeFun ι BitStr := nbitsR (mU eu) (dblR TR)

@[simp] theorem twoTR_apply (i : ι) :
    twoTR eu TR i = nbits (mOf (eu i).length Gc) (2 * TR i) := by
  rw [twoTR, nbitsR_apply _ (dblR_spec TR i), length_mU]

/-- `xor` of two readers. -/
noncomputable def xorR (f g : PolyTimeFun ι Fml) : PolyTimeFun ι Fml := ap₂ xorP f g

@[simp] theorem xorR_apply (f g : PolyTimeFun ι Fml) (i : ι) :
    xorR f g i = Fml.xor (f i) (g i) := rfl

/-- `linkFml`. -/
noncomputable def linkFmlR : PolyTimeFun ι Fml :=
  orR [
    andR [ltC (jR₁ eu lu) (twoTR eu TR), eqF (jR₁ eu lu) (jR₃ eu lu),
      xorR (sgR eu lu 0) (sgR eu lu 2)],
    andR [ltC (jR₂ eu lu) (twoTR eu TR), addRelR (jR₂ eu lu) (jR₃ eu lu) (twoTR eu TR),
      xorR (sgR eu lu 1) (sgR eu lu 2)],
    andR [notR (ltC (jR₁ eu lu) (twoTR eu TR)),
      notR (ap₁ (headD (Fml.const false)) (jR₁ eu lu)), sgR eu lu 0],
    andR [notR (ltC (jR₁ eu lu) (twoTR eu TR)),
      ap₁ (headD (Fml.const false)) (jR₁ eu lu), notR (sgR eu lu 0)],
    andR [notR (ltC (jR₂ eu lu) (twoTR eu TR)),
      notR (ap₁ (headD (Fml.const false)) (jR₂ eu lu)), sgR eu lu 1],
    andR [notR (ltC (jR₂ eu lu) (twoTR eu TR)),
      ap₁ (headD (Fml.const false)) (jR₂ eu lu), notR (sgR eu lu 1)],
    andR [eqF (jR₃ eu lu) (jR₄ eu lu), xorR (sgR eu lu 2) (sgR eu lu 3)],
    andR [eqF (jR₄ eu lu) (jR₅ eu lu), xorR (sgR eu lu 3) (sgR eu lu 4)]]

theorem linkFmlR_apply (i : ι) :
    linkFmlR eu TR lu i = linkFml (lu i).length (mOf (eu i).length Gc) (TR i) := by
  simp only [linkFmlR, linkFml, orR_apply, andR_apply, List.map_cons, List.map_nil, ltC_apply,
    eqF_apply, xorR_apply, notR_apply, ap₁_apply, headD_apply, addRelR_apply, jR₁_apply,
    jR₂_apply, jR₃_apply, jR₄_apply, jR₅_apply, twoTR_apply, sgR_apply, s₁F, s₂F, s₃F, s₄F,
    s₅F, Nat.add_zero]

/-! ## The candidate and the whole formula -/

/-- `candOf5`. -/
noncomputable def candR5 : CandR ι where
  A₁ := litFieldsR eu TR (twoLU lu)
  σ₁ := sgR eu lu 2
  A₂ := litFieldsR eu TR (ap₂ addU (twoLU lu) (mU eu))
  σ₂ := sgR eu lu 3
  A₃ := litFieldsR eu TR (ap₂ addU (twoLU lu) (ap₁ (nsmulU 2) (mU eu)))
  σ₃ := sgR eu lu 4

theorem candR5_ev (i : ι) :
    (candR5 eu TR lu).ev i = candOf5 (lu i).length (eu i).length (TR i) := by
  have h2 : sgR eu lu 2 i =
      Fml.inp (2 * (lu i).length + 3 * mOf (eu i).length Gc + 2) := by
    rw [sgR_apply]; unfold sgOff; rfl
  have h3 : sgR eu lu 3 i =
      Fml.inp (2 * (lu i).length + 3 * mOf (eu i).length Gc + 3) := by
    rw [sgR_apply]; unfold sgOff; rfl
  have h4 : sgR eu lu 4 i =
      Fml.inp (2 * (lu i).length + 3 * mOf (eu i).length Gc + 4) := by
    rw [sgR_apply]; unfold sgOff; rfl
  simp only [CandR.ev, candR5, candOf5, CandF.mk.injEq]
  refine ⟨?_, h2, ?_, h3, ?_, h4⟩
  · rw [litFieldsR_ev, length_twoLU]
  · rw [litFieldsR_ev, ap₂_apply, length_addU, length_twoLU, length_mU]
  · rw [litFieldsR_ev, ap₂_apply, length_addU, length_twoLU, ap₁_apply, length_nsmulU,
      length_mU]

/-- `descFml5`. -/
noncomputable def descFml5R (DR : PolyTimeFun ι Prog) (nR : PolyTimeFun ι ℕ)
    (xR yR : PolyTimeFun ι BitStr) : PolyTimeFun ι Fml :=
  orTwo (tableauPlusR eu TR (candR5 eu TR lu) (tabsR eu TR (twoLU lu) DR nR xR yR)
    (const [5, 6])) (linkFmlR eu TR lu)

theorem descFml5R_apply (DR : PolyTimeFun ι Prog) (nR : PolyTimeFun ι ℕ)
    (xR yR : PolyTimeFun ι BitStr) (i : ι) :
    descFml5R eu TR lu DR nR xR yR i =
      descFml5 (lu i).length (TR i) (eu i).length (DR i) (nR i) (xR i) (yR i) := by
  rw [descFml5R, orTwo_apply, tableauPlusR_apply, candR5_ev, tabsR_apply, length_twoLU,
    linkFmlR_apply, descFml5, descBody5, const_apply]

end Prog5

/-! ## The describer in the structure's argument order -/

noncomputable def dDR : PolyTimeFun DescInput Prog := ap₁ fst fst
noncomputable def dnR : PolyTimeFun DescInput ℕ := ap₁ fst (ap₁ snd fst)
noncomputable def dTR : PolyTimeFun DescInput ℕ := ap₁ fst (ap₁ snd (ap₁ snd fst))
noncomputable def dsR : PolyTimeFun DescInput ℕ := ap₁ snd (ap₁ snd (ap₁ snd (ap₁ snd fst)))
noncomputable def dxR : PolyTimeFun DescInput BitStr := ap₁ fst snd
noncomputable def dyR : PolyTimeFun DescInput BitStr := ap₁ snd snd

@[simp] theorem dDR_apply (p : DescInput) : dDR p = p.1.1 := rfl
@[simp] theorem dnR_apply (p : DescInput) : dnR p = p.1.2.1 := rfl
@[simp] theorem dTR_apply (p : DescInput) : dTR p = p.1.2.2.1 := rfl
@[simp] theorem dsR_apply (p : DescInput) : dsR p = p.1.2.2.2.2 := rfl
@[simp] theorem dxR_apply (p : DescInput) : dxR p = p.2.1 := rfl
@[simp] theorem dyR_apply (p : DescInput) : dyR p = p.2.2 := rfl

/-- `e`, in unary. -/
noncomputable def dEu : PolyTimeFun DescInput Unary := ap₁ eP (dTR.pair dsR)

/-- `ℓ₀`, in unary. -/
noncomputable def dLu : PolyTimeFun DescInput Unary := ap₁ lOfU dTR

@[simp] theorem length_dEu (p : DescInput) : (dEu p).length = eOf p.1.2.2.1 p.1.2.2.2.2 := by
  rw [dEu, ap₁_apply, length_eP, pair_apply, dTR_apply, dsR_apply]

@[simp] theorem length_dLu (p : DescInput) : (dLu p).length = lOf p.1.2.2.1 := by
  rw [dLu, ap₁_apply, length_lOfU, dTR_apply]

/-- **The decoupled describer, as a program** (item 4 of `lem:decoupled-5sat`). -/
noncomputable def describe5P : PolyTimeFun DescInput Circuit :=
  ap₂ Fml.toCircuitF
    (ap₁ unaryToBin (ap₂ addU (ap₂ addU (twoLU dLu) (ap₁ (nsmulU 3) (mU dEu)))
      (const (unary 5))))
    (descFml5R dEu dTR dLu dDR dnR dxR dyR)

theorem describe5P_apply (p : DescInput) :
    describe5P p = descCirc5 (lOf p.1.2.2.1) p.1.2.2.1 (eOf p.1.2.2.1 p.1.2.2.2.2) p.1.1 p.1.2.1
      p.2.1 p.2.2 := by
  rw [describe5P, ap₂_apply, Fml.toCircuitF_apply, descFml5R_apply, ap₁_apply, unaryToBin_apply,
    ap₂_apply, length_addU, ap₂_apply, length_addU, length_twoLU, ap₁_apply, length_nsmulU,
    length_mU, const_apply, length_unary, length_dEu, length_dLu, dTR_apply, dDR_apply,
    dnR_apply, dxR_apply, dyR_apply, descCirc5]

/-! ## The gate bound -/

theorem lOf_le_mOf (T σ : ℕ) : lOf T ≤ mOf (eOf T σ) Gc := by
  have h1 : lOf T ≤ Nat.size T + 1 := by rw [lOf]; split <;> omega
  have h2 := mParam_eq T σ
  show lOf T ≤ mParam T σ
  omega

theorem one_le_mOf (T σ : ℕ) : 1 ≤ mOf (eOf T σ) Gc := by
  have h2 := mParam_eq T σ
  show 1 ≤ mParam T σ
  omega

theorem esize_descInput_le (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D n T Q σ x y) :
    esize (((D, n, T, Q, σ), x, y) : DescInput) ≤ 25 * LOf n T Q σ + 12 := by
  have h : esize (((D, n, T, Q, σ), x, y) : DescInput) =
      esize D + esize n + esize T + esize Q + esize σ + esize x + esize y + 6 := by
    simp only [esize_prod]
    omega
  have hn := esize_nat_le n
  have hT := esize_nat_le T
  have hQ := esize_nat_le Q
  have hσ := esize_nat_le σ
  have hQ' := size_le_self Q
  have hσ' := size_le_self σ
  have hx := esize_bitStr_le x
  have hy := esize_bitStr_le y
  have h1 := hV.size_le
  have h2 := hV.x_le
  have h3 := hV.y_le
  unfold LOf
  omega

/-- The time bound of the decoupled describer at a linear majorant of its input size. -/
noncomputable def gatePoly5 : Polynomial ℕ :=
  describe5P.timeBound.comp (Polynomial.C 25 * Polynomial.X + Polynomial.C 12)

/-- **The decoupled describer is small** (item 3 of `lem:decoupled-5sat`). -/
theorem describe5P_size_le (D : Prog) (n T Q σ : ℕ) (x y : BitStr)
    (hV : Valid D n T Q σ x y) :
    (describe5P ((D, n, T, Q, σ), x, y)).size ≤ roundUp gatePoly5 n T Q σ := by
  have h1 : (describe5P ((D, n, T, Q, σ), x, y)).size ≤
      describe5P.timeBound.eval (esize (((D, n, T, Q, σ), x, y) : DescInput)) :=
    (size_le_esize _).trans (describe5P.esize_apply_le _)
  have h2 := polynomial_eval_mono describe5P.timeBound (esize_descInput_le D n T Q σ x y hV)
  have h3 : describe5P.timeBound.eval (25 * LOf n T Q σ + 12) =
      gatePoly5.eval (LOf n T Q σ) := by
    rw [gatePoly5, Polynomial.eval_comp]
    simp
  exact ((h1.trans h2).trans (le_of_eq h3)).trans (le_roundUp gatePoly5 n T Q σ)

/-! ## The parameters as programs -/

noncomputable def params5 : PolyTimeFun (ℕ × ℕ × ℕ × ℕ) (ℕ × ℕ × ℕ) :=
  (lOfN.comp (ap₁ fst snd)).pair
    ((describeM.comp ((ap₁ fst snd).pair (ap₁ snd (ap₁ snd snd)))).pair (roundUpProg gatePoly5))

theorem params5_apply (n T Q σ : ℕ) :
    params5 (n, T, Q, σ) = (lOf T, mParam T σ, roundUp gatePoly5 n T Q σ) := by
  rw [params5, pair_apply, pair_apply, comp_apply, comp_apply, lOfN_apply, describeM_apply,
    roundUpProg_apply]
  rfl

end MIPRE.TM.CookLevin.Desc

namespace MIPRE.SAT

open Cost TM.CookLevin.Desc

/-- **Explicit succinct decoupled descriptions of deciders** (blueprint `lem:decoupled-5sat`;
the paper's `prop:explicit-succinct-deciders`): the structure is inhabited. -/
noncomputable def decoupledDescriber : DecoupledDescriber where
  ℓ₀ := lOf
  r₀ := mParam
  s₀ := roundUp gatePoly5
  describe := describe5P
  params := params5
  params_eq n T Q σ := params5_apply n T Q σ
  ℓ₀_spec := lOf_spec
  r₀_le := ⟨431 + Qb + Gb Gc + 75, mParam_le⟩
  s₀_le := ⟨roundPoly gatePoly5, fun n T Q σ => roundUp_le gatePoly5 n T Q σ⟩
  inputs_eq D n T Q σ x y := by
    rw [describe5P_apply]
    exact descCirc5_inputs _ _ _ _ _ _ _
  wellFormed inp := by
    obtain ⟨⟨D, n, T, Q, σ⟩, x, y⟩ := inp
    rw [describe5P_apply]
    exact descCirc5_wellFormed _ _ _ _ _ _ _ (lOf_le_mOf T σ)
  size_le D n T Q σ x y hV := describe5P_size_le D n T Q σ x y hV
  describes 𝒟 n T Q σ x y hV := by
    rw [describe5P_apply]
    exact describes5 𝒟 (lOf T) T (eOf T σ) n x y
      (by rcases Nat.eq_zero_or_pos T with rfl | hT
          · simp [lOf]
          · exact (lOf_spec T hT).1)
      (lOf_le_mOf T σ) (one_le_mOf T σ) (four_T_le_m T σ) (T_le_Sof T σ)
      (fixedLen_of_valid 𝒟.prog n T Q σ x y hV) (T_add_three_lt T σ)
      (fun ap bp hap hbp => runBound_le_two_pow 𝒟.prog n T Q σ x y ap bp hV hap hbp)

end MIPRE.SAT

end

/- MIPRE.TM.CookLevin.Decoupled6 -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The windowed describer, and the clauses it describes

The describer of `MIPRE.SAT.WindowDescriber` (slice P4g of the Aldous–Lyons track): the 3SAT
describer of `thm:succinct-sat` rebuilt on the six-block layout — its three field records read
at the bases `P`, `P + r`, `P + 2r` with `P = ℓa + ℓb + ℓc`, its three signs after the three
window signs — in disjunction with the link formula of `Link6.lean`, all flattened once to a
circuit, exactly as `descCirc5` is built for two answer blocks (`Decoupled.lean`).
`mem_formula6_iff` is the bridge, `sat_formula6_iff` reads what a satisfying 6-tuple is, and
`describes6` is the description: three tables complete to a satisfying 6-tuple exactly when
they are the windows of the tape encodings of strings the decider accepts within `T`.
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## The 3SAT describer's clause inside a six-block clause -/

/-- The 3-clause of the last three literals of a six-block clause. -/
def lastThree6 {ℓa ℓb ℓc r : ℕ} (c : Clause6W ℓa ℓb ℓc r) : Clause3 (Fin (2 ^ r)) :=
  ⟨c.l₄, c.l₅, c.l₆⟩

theorem drop6_three' {ℓa ℓb ℓc r : ℕ} (c : Clause6W ℓa ℓb ℓc r) :
    (clauseInput6 ℓa ℓb ℓc r c).drop (wOff ℓa ℓb ℓc) =
      (bitsOfNat r c.l₄.var ++ bitsOfNat r c.l₅.var ++ bitsOfNat r c.l₆.var) ++ sgList6 c := by
  rw [drop6_three, List.append_assoc, List.append_assoc]

/-- **The six-block input at the witness offset reads the 3SAT describer's indices.** -/
theorem getD_shift6 {ℓa ℓb ℓc r : ℕ} (c : Clause6W ℓa ℓb ℓc r) {k : ℕ} (hk : k < 3 * r) :
    (clauseInput6 ℓa ℓb ℓc r c).getD (wOff ℓa ℓb ℓc + k) false =
      (clauseInput r (lastThree6 c)).getD k false := by
  set pre : BitStr :=
    bitsOfNat r c.l₄.var ++ bitsOfNat r c.l₅.var ++ bitsOfNat r c.l₆.var with hpre
  have hlen : pre.length = 3 * r := by rw [hpre]; simp [length_bitsOfNat]; omega
  have h3 : clauseInput r (lastThree6 c) = pre ++ [c.l₄.pos, c.l₅.pos, c.l₆.pos] := by
    rw [clauseInput, hpre, lastThree6]
  rw [← getD_drop_eq, drop6_three', List.getD_append pre (sgList6 c) false _ (by rw [hlen]; exact hk),
    h3, List.getD_append pre _ false _ (by rw [hlen]; exact hk)]

/-- A slice of the six-block input at a shifted base is the 3SAT describer's own slice. -/
theorem ibOf_shift6 {ℓa ℓb ℓc m b : ℕ} (c : Clause6W ℓa ℓb ℓc m) (h : b + m ≤ 3 * m) :
    ibOf (wOff ℓa ℓb ℓc + b) m (fun i => (clauseInput6 ℓa ℓb ℓc m c).getD i false) =
      ibOf b m (fun i => (clauseInput m (lastThree6 c)).getD i false) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < m := by simpa using h1
  have hr := getD_shift6 c (k := b + i) (by omega)
  simp only [ibOf, List.getElem_map, List.getElem_range']
  rw [show wOff ℓa ℓb ℓc + b + 1 * i = wOff ℓa ℓb ℓc + (b + i) from by omega, hr]
  congr 1
  omega

/-! ## The shifted candidate -/

/-- The candidate of the windowed describer: the three field records at the shifted bases and
the three witness signs. -/
noncomputable def candOf6 (P e T : ℕ) : CandF :=
  ⟨litFields e Gc T P, inp (P + 3 * mOf e Gc + 3),
    litFields e Gc T (P + mOf e Gc), inp (P + 3 * mOf e Gc + 4),
    litFields e Gc T (P + 2 * mOf e Gc), inp (P + 3 * mOf e Gc + 5)⟩

theorem candOf6_lengths (P e T : ℕ) : (candOf6 P e T).Lengths e Gc :=
  ⟨litFields_lengths e Gc T _, litFields_lengths e Gc T _, litFields_lengths e Gc T _⟩

theorem candOf6_inputsLt (P e T : ℕ) : (candOf6 P e T).InputsLt (P + 3 * mOf e Gc + 6) where
  A₁ := litFields_inputsLt e Gc T _ _ (by omega)
  σ₁ := by show P + 3 * mOf e Gc + 3 < P + 3 * mOf e Gc + 6; omega
  A₂ := litFields_inputsLt e Gc T _ _ (by omega)
  σ₂ := by show P + 3 * mOf e Gc + 4 < P + 3 * mOf e Gc + 6; omega
  A₃ := litFields_inputsLt e Gc T _ _ (by omega)
  σ₃ := by show P + 3 * mOf e Gc + 5 < P + 3 * mOf e Gc + 6; omega

/-- **The shifted candidate reads the 3SAT describer's clause.** -/
theorem evalCand_candOf6 (ℓa ℓb ℓc e T : ℕ) (c : Clause6W ℓa ℓb ℓc (mOf e Gc))
    (hT : T ≤ Sof e) :
    evalCand (candOf6 (wOff ℓa ℓb ℓc) e T)
        (fun i => (clauseInput6 ℓa ℓb ℓc (mOf e Gc) c).getD i false) =
      candOfClause e T (lastThree6 c) := by
  have key : ∀ b, b + mOf e Gc ≤ 3 * mOf e Gc →
      evalFields (litFields e Gc T (wOff ℓa ℓb ℓc + b))
          (fun i => (clauseInput6 ℓa ℓb ℓc (mOf e Gc) c).getD i false) =
        fieldsOf e Gc T (ibOf b (mOf e Gc)
          (fun i => (clauseInput (mOf e Gc) (lastThree6 c)).getD i false)) := by
    intro b hb
    rw [evalFields_litFields e Gc T (wOff ℓa ℓb ℓc + b) _ hT, ibOf_shift6 c hb]
  have hs : ∀ t : ℕ, t < 3 →
      (Fml.inp (wOff ℓa ℓb ℓc + 3 * mOf e Gc + (t + 3))).eval
          (fun i => (clauseInput6 ℓa ℓb ℓc (mOf e Gc) c).getD i false) =
        (sgList6 c).getD (t + 3) false := by
    intro t _
    have := eval_t₀F c (t + 3)
    unfold t₀F at this
    rwa [show sgOff6 ℓa ℓb ℓc (mOf e Gc) + (t + 3) = wOff ℓa ℓb ℓc + 3 * mOf e Gc + (t + 3) from by
      unfold sgOff6; omega] at this
  have h0 := key 0 (by omega)
  have h1 := key (mOf e Gc) (by omega)
  have h2 := key (2 * mOf e Gc) (by omega)
  have g0 := hs 0 (by omega)
  have g1 := hs 1 (by omega)
  have g2 := hs 2 (by omega)
  simp only [evalCand, candOf6, candOfClause, lastThree6]
  rw [show wOff ℓa ℓb ℓc + 0 = wOff ℓa ℓb ℓc from by omega] at h0
  rw [show wOff ℓa ℓb ℓc + 3 * mOf e Gc + 3 = wOff ℓa ℓb ℓc + 3 * mOf e Gc + (0 + 3) from by omega]
  rw [show wOff ℓa ℓb ℓc + 3 * mOf e Gc + 4 = wOff ℓa ℓb ℓc + 3 * mOf e Gc + (1 + 3) from by omega]
  rw [show wOff ℓa ℓb ℓc + 3 * mOf e Gc + 5 = wOff ℓa ℓb ℓc + 3 * mOf e Gc + (2 + 3) from by omega]
  rw [h0, h1, h2, g0, g1, g2, ibOf_clauseInput_zero, ibOf_clauseInput_one,
    ibOf_clauseInput_two]
  rfl

/-! ## The describer -/

/-- The tableau half of the windowed describer's formula, on the shifted candidate. -/
noncomputable def descBody6 (P T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Fml :=
  tableauPlusF e Gc T (tabsOf e T D n x y (litFields e Gc T P)) [5, 6]
    (tplsOf Gc chk) (candOf6 P e T)

/-- The formula of the windowed describer. -/
noncomputable def descFml6 (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Fml :=
  or (descBody6 (wOff ℓa ℓb ℓc) T e D n x y) (link6Fml ℓa ℓb ℓc (mOf e Gc) T)

/-- **The windowed describer circuit**: the flattening of `descFml6` on
`ℓa + ℓb + ℓc + 3r + 6` inputs. -/
noncomputable def descCirc6 (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Circuit :=
  (descFml6 ℓa ℓb ℓc T e D n x y).toCircuit (ℓa + ℓb + ℓc + 3 * mOf e Gc + 6)

theorem descCirc6_inputs (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descCirc6 ℓa ℓb ℓc T e D n x y).inputs = ℓa + ℓb + ℓc + 3 * mOf e Gc + 6 := rfl

theorem descFml6_inputsLt (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descFml6 ℓa ℓb ℓc T e D n x y).InputsLt (ℓa + ℓb + ℓc + 3 * mOf e Gc + 6) :=
  InputsLt.or'
    (InputsLt.tableauPlusF e Gc T _
      (tabsOf_inputsLt e T D n x y (candOf6_inputsLt (wOff ℓa ℓb ℓc) e T).A₁) _ _
      (candOf6_inputsLt (wOff ℓa ℓb ℓc) e T))
    (InputsLt.link6Fml ℓa ℓb ℓc (mOf e Gc) T)

theorem descCirc6_wellFormed (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descCirc6 ℓa ℓb ℓc T e D n x y).WellFormed :=
  Fml.toCircuit_wellFormed _ (descFml6_inputsLt ℓa ℓb ℓc T e D n x y)

/-- **What the windowed describer accepts**: a clause is accepted exactly when the 3-clause of
its last three literals is accepted by the 3SAT describer, or the clause satisfies one of the
five link conditions. -/
theorem mem_formula6_iff (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)
    (ha : ℓa ≤ mOf e Gc) (hb : ℓb ≤ mOf e Gc) (hc : ℓc ≤ mOf e Gc)
    (hT2 : 2 * T < 2 ^ mOf e Gc) (hTa : 2 ^ ℓa < 2 ^ mOf e Gc) (hT : T ≤ Sof e)
    (hlen : FixedLen e D n T x y) (hTm : T + 3 < 2 ^ W e) (c : Clause6W ℓa ℓb ℓc (mOf e Gc)) :
    c ∈ (descCirc6 ℓa ℓb ℓc T e D n x y).formula6 ℓa ℓb ℓc (mOf e Gc) ↔
      lastThree6 c ∈ (descCirc e T D n x y).formula3 (mOf e Gc) ∨
        Link6 ℓa ℓb ℓc (mOf e Gc) T c := by
  have hbody := eval_tableauPlusF e T (candOf6_lengths (wOff ℓa ℓb ℓc) e T)
    (fun i => (clauseInput6 ℓa ℓb ℓc (mOf e Gc) c).getD i false)
    (tapeSpec e T D n x y Gc (litFields_lengths e Gc T (wOff ℓa ℓb ℓc)) hT hlen)
    (freeSpec D n T x y) hTm
  rw [evalCand_candOf6 ℓa ℓb ℓc e T c hT] at hbody
  have h3 := mem_formula3_iff e T (lastThree6 c) D n x y hT hlen hTm
  show (descCirc6 ℓa ℓb ℓc T e D n x y).evalBits (clauseInput6 ℓa ℓb ℓc (mOf e Gc) c) = true ↔ _
  rw [descCirc6, Fml.evalBits_toCircuit, descFml6, eval_or_iff,
    eval_link6Fml ha hb hc hT2 hTa c, h3]
  exact or_congr hbody Iff.rfl

/-! ## What a satisfying 6-tuple is -/

/-- The link half: what the five rows force. -/
structure LinkSat6 (ℓa ℓb ℓc r T : ℕ) (A : Fin (2 ^ ℓa) → Bool) (B : Fin (2 ^ ℓb) → Bool)
    (C : Fin (2 ^ ℓc) → Bool) (w₁ w₂ w₃ : Fin (2 ^ r) → Bool) : Prop where
  aWin : ∀ (i : Fin (2 ^ ℓa)) (j : Fin (2 ^ r)), (j : ℕ) = (i : ℕ) → A i = w₁ j
  bWin : ∀ (i : Fin (2 ^ ℓb)) (j : Fin (2 ^ r)), (j : ℕ) = (i : ℕ) + 2 * T → B i = w₁ j
  cWin : ∀ (i : Fin (2 ^ ℓc)) (j : Fin (2 ^ r)), (j : ℕ) = (i : ℕ) + 2 ^ ℓa → C i = w₁ j
  w12 : ∀ i j : Fin (2 ^ r), (i : ℕ) = (j : ℕ) → w₁ i = w₂ j
  w23 : ∀ i j : Fin (2 ^ r), (i : ℕ) = (j : ℕ) → w₂ i = w₃ j

/-- **The two halves of satisfaction.** -/
theorem sat_formula6_iff (ℓa ℓb ℓc T e : ℕ) (D : Prog) (n : ℕ) (x y : BitStr)
    (ha : ℓa ≤ mOf e Gc) (hb : ℓb ≤ mOf e Gc) (hc : ℓc ≤ mOf e Gc)
    (hT2 : 2 * T < 2 ^ mOf e Gc) (hTa : 2 ^ ℓa < 2 ^ mOf e Gc) (hT : T ≤ Sof e)
    (hlen : FixedLen e D n T x y) (hTm : T + 3 < 2 ^ W e) (A : Fin (2 ^ ℓa) → Bool) (B : Fin (2 ^ ℓb) → Bool)
    (C : Fin (2 ^ ℓc) → Bool) (w₁ w₂ w₃ : Fin (2 ^ mOf e Gc) → Bool) :
    ((descCirc6 ℓa ℓb ℓc T e D n x y).formula6 ℓa ℓb ℓc (mOf e Gc)).Sat A B C w₁ w₂ w₃ ↔
      Tri ((descCirc e T D n x y).formula3 (mOf e Gc)) w₁ w₂ w₃ ∧
        LinkSat6 ℓa ℓb ℓc (mOf e Gc) T A B C w₁ w₂ w₃ := by
  have hmem := mem_formula6_iff ℓa ℓb ℓc T e D n x y ha hb hc hT2 hTa hT hlen hTm
  constructor
  · intro hsat
    have key : ∀ c, (lastThree6 c ∈ (descCirc e T D n x y).formula3 (mOf e Gc) ∨
        Link6 ℓa ℓb ℓc (mOf e Gc) T c) → Clause6.eval A B C w₁ w₂ w₃ c = true := fun c hc =>
      hsat c ((hmem c).mpr hc)
    refine ⟨?_, ?_⟩
    · intro c₃ hc₃
      have h := key ⟨offLit A, offLit B, offLit C, c₃.l₁, c₃.l₂, c₃.l₃⟩ (Or.inl hc₃)
      simpa [Clause6.eval] using h
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        refine eq_of_lit_or A w₁ i j fun o => ?_
        have h := key ⟨⟨i, o⟩, offLit B, offLit C, ⟨j, !o⟩, offLit w₂, offLit w₃⟩
          (Or.inr (Or.inl ⟨hij, by simp⟩))
        simpa [Clause6.eval] using h
      · intro i j hij
        refine eq_of_lit_or B w₁ i j fun o => ?_
        have h := key ⟨offLit A, ⟨i, o⟩, offLit C, ⟨j, !o⟩, offLit w₂, offLit w₃⟩
          (Or.inr (Or.inr (Or.inl ⟨hij, by simp⟩)))
        simpa [Clause6.eval] using h
      · intro i j hij
        refine eq_of_lit_or C w₁ i j fun o => ?_
        have h := key ⟨offLit A, offLit B, ⟨i, o⟩, ⟨j, !o⟩, offLit w₂, offLit w₃⟩
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, by simp⟩))))
        simpa [Clause6.eval] using h
      · intro i j hij
        refine eq_of_lit_or w₁ w₂ i j fun o => ?_
        have h := key ⟨offLit A, offLit B, offLit C, ⟨i, o⟩, ⟨j, !o⟩, offLit w₃⟩
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hij, by simp⟩)))))
        simpa [Clause6.eval] using h
      · intro i j hij
        refine eq_of_lit_or w₂ w₃ i j fun o => ?_
        have h := key ⟨offLit A, offLit B, offLit C, offLit w₁, ⟨i, o⟩, ⟨j, !o⟩⟩
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hij, by simp⟩)))))
        simpa [Clause6.eval] using h
  · rintro ⟨htri, hlink⟩ c hc
    rcases (hmem c).mp hc with h3 | hlk
    · have h := htri (lastThree6 c) h3
      simp only [lastThree6, Bool.or_eq_true] at h
      simp only [Clause6.eval, Bool.or_eq_true]
      rcases h with (hd | he) | hf
      · exact Or.inl (Or.inl (Or.inr hd))
      · exact Or.inl (Or.inr he)
      · exact Or.inr hf
    · rcases hlk with ⟨hij, ho⟩ | ⟨hij, ho⟩ | ⟨hij, ho⟩ | ⟨hij, ho⟩ | ⟨hij, ho⟩
      · have h := hlink.aWin c.l₁.var c.l₄.var hij
        cases hp1 : c.l₁.pos <;> cases hp4 : c.l₄.pos <;> cases hv : w₁ c.l₄.var <;>
          simp_all [Clause6.eval, Lit.eval]
      · have h := hlink.bWin c.l₂.var c.l₄.var hij
        cases hp2 : c.l₂.pos <;> cases hp4 : c.l₄.pos <;> cases hv : w₁ c.l₄.var <;>
          simp_all [Clause6.eval, Lit.eval]
      · have h := hlink.cWin c.l₃.var c.l₄.var hij
        cases hp3 : c.l₃.pos <;> cases hp4 : c.l₄.pos <;> cases hv : w₁ c.l₄.var <;>
          simp_all [Clause6.eval, Lit.eval]
      · have h := hlink.w12 c.l₄.var c.l₅.var hij
        cases hp4 : c.l₄.pos <;> cases hp5 : c.l₅.pos <;> cases hv : w₂ c.l₅.var <;>
          simp_all [Clause6.eval, Lit.eval]
      · have h := hlink.w23 c.l₅.var c.l₆.var hij
        cases hp5 : c.l₅.pos <;> cases hp6 : c.l₆.pos <;> cases hv : w₃ c.l₆.var <;>
          simp_all [Clause6.eval, Lit.eval]

/-! ## The describer describes the decider through the windows -/

/-- **The windowed describer describes the decider** (slice P4g, the description clause). -/
theorem describes6 (𝒟 : Decider) (ℓa ℓb ℓc T e : ℕ) (n : ℕ) (x y : BitStr)
    (hwac : 2 ^ ℓa + 2 ^ ℓc ≤ 2 * T) (hwb : 2 ^ ℓb ≤ 2 * T)
    (ha : ℓa ≤ mOf e Gc) (hb : ℓb ≤ mOf e Gc) (hc : ℓc ≤ mOf e Gc)
    (h4T : 4 * T ≤ 2 ^ mOf e Gc) (hTle : T ≤ Sof e)
    (hlen : FixedLen e 𝒟.prog n T x y) (hTm : T + 3 < 2 ^ W e)
    (hrb : ∀ ap bp : BitStr, ap.length ≤ T → bp.length ≤ T →
      runBound 𝒟.prog n x y ap bp T ≤ Sof e) :
    (descCirc6 ℓa ℓb ℓc T e 𝒟.prog n x y).DescribesWindows ℓa ℓb ℓc (mOf e Gc) 𝒟 n x y T := by
  have hcpos : 1 ≤ 2 ^ ℓc := Nat.one_le_two_pow
  have hmpos : 1 ≤ 2 ^ mOf e Gc := Nat.one_le_two_pow
  have hT2 : 2 * T < 2 ^ mOf e Gc := by omega
  have hTa : 2 ^ ℓa < 2 ^ mOf e Gc := by omega
  have hiff := extendsAnswers_iff 𝒟 n T x y e hTle hlen hTm hrb h4T
  intro A B C
  constructor
  · rintro ⟨w₁, w₂, w₃, hsat⟩
    obtain ⟨htri, hlink⟩ :=
      (sat_formula6_iff ℓa ℓb ℓc T e 𝒟.prog n x y ha hb hc hT2 hTa hTle hlen hTm A B C w₁ w₂
        w₃).mp hsat
    have e12 : w₁ = w₂ := funext fun i => hlink.w12 i i rfl
    have e23 : w₂ = w₃ := funext fun i => hlink.w23 i i rfl
    have hsat3 : ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc)).Sat w₁ := by
      intro c₃ hc₃
      have h := htri c₃ hc₃
      rw [← e23, ← e12] at h
      exact h
    have hext : ExtendsAnswers h4T ((descCirc e T 𝒟.prog n x y).formula3 (mOf e Gc))
        (fun j : Fin (2 * T) => w₁ ⟨j, by omega⟩)
        (fun j : Fin (2 * T) => w₁ ⟨2 * T + j, by omega⟩) :=
      ⟨w₁, fun _ => rfl, fun _ => rfl, hsat3⟩
    obtain ⟨ap, bp, hap, hbp, ha', hb', hacc⟩ := hiff _ _ |>.mp hext
    refine ⟨ap, bp, hap, hbp, fun j => ?_, fun j => ?_, fun j => ?_, hacc⟩
    · rw [hlink.aWin j ⟨j, by omega⟩ rfl]
      exact ha' ⟨j, by omega⟩
    · rw [hlink.bWin j ⟨(j : ℕ) + 2 * T, by omega⟩ rfl]
      exact (congrArg w₁ (Fin.ext (by simp; omega))).trans (hb' ⟨j, by omega⟩)
    · rw [hlink.cWin j ⟨(j : ℕ) + 2 ^ ℓa, by omega⟩ rfl]
      exact (congrArg w₁ (Fin.ext (by simp; omega))).trans (ha' ⟨2 ^ ℓa + j, by omega⟩)
  · rintro ⟨ap, bp, hap, hbp, ha', hb', hc', hacc⟩
    obtain ⟨w, hw1, hw2, hsat3⟩ := hiff (fun j : Fin (2 * T) => tapeBits ap j)
      (fun j : Fin (2 * T) => tapeBits bp j) |>.mpr
      ⟨ap, bp, hap, hbp, fun _ => rfl, fun _ => rfl, hacc⟩
    refine ⟨w, w, w, ?_⟩
    rw [sat_formula6_iff ℓa ℓb ℓc T e 𝒟.prog n x y ha hb hc hT2 hTa hTle hlen hTm A B C w w w]
    refine ⟨fun c₃ hc₃ => hsat3 c₃ hc₃, ⟨?_, ?_, ?_, fun i j hij => ?_, fun i j hij => ?_⟩⟩
    · intro i j hij
      have h := hw1 ⟨(i : ℕ), by omega⟩
      rw [ha' i]
      calc tapeBits ap i = w ⟨(i : ℕ), by omega⟩ := h.symm
        _ = w j := congrArg w (Fin.ext hij.symm)
    · intro i j hij
      have h := hw2 ⟨(i : ℕ), by omega⟩
      rw [hb' i]
      calc tapeBits bp i = w ⟨2 * T + (i : ℕ), by omega⟩ := h.symm
        _ = w j := congrArg w (Fin.ext (by simp; omega))
    · intro i j hij
      have h := hw1 ⟨2 ^ ℓa + (i : ℕ), by omega⟩
      rw [hc' i]
      calc tapeBits ap (2 ^ ℓa + i) = w ⟨2 ^ ℓa + (i : ℕ), by omega⟩ := h.symm
        _ = w j := congrArg w (Fin.ext (by simp; omega))
    · exact congrArg w (Fin.ext hij)
    · exact congrArg w (Fin.ext hij)

end MIPRE.TM.CookLevin.Desc

end


