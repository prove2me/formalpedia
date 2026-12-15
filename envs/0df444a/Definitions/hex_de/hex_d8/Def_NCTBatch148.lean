-- Prove2me | Definitions.hex_de.hex_d8.Def_NCTBatch148
-- name    : NCTBatch148
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:33:40.320479+00:00
-- url     : https://prove2.me/theorems/ded84ff5-5e35-536d-9fc0-c8ba33520beb
-- title:
--   Local proof slots and soundness of the polynomial checks
-- statement:
--   The prover's blocks are interpreted as individual polynomial slots. The verification inequalities compare the local checks with the consistency conditions of the full proof and account for the time needed to evaluate the output indicator.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/AnsRed/PcpComplete.lean
--   Companion modules in the same revision include MIPRE.Tailored.AnsRed.PcpSound, MIPRE.Tailored.AnsRed.Slots, MIPRE.Tailored.AnsRed.IndicatorCost.

import Mathlib.Data.List.GetD
import Definitions.hex_b4.hex_cd.Def_NCTBatch137
import Definitions.hex_f3.hex_79.Def_NCTBatch054
import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_eb.hex_62.Def_NCTBatch027
import Definitions.hex_6e.hex_dc.Def_NCTBatch134
import Definitions.hex_04.hex_c6.Def_NCTBatch048
import Definitions.hex_5a.hex_ca.Def_NCTBatch102

/- MIPRE.Tailored.AnsRed.PcpSound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The soundness of the PCP

The second step of the soundness of prop:completeness_and_soundness_of_PCP_for_V_n, and its
consequence cor:functional_viewpoint_final, clause 2. A PCP satisfying the thirteen checks
identically (`Pcp.Identities`, which `identities_of_dense` derives from passing often) has
assignments that are Boolean on the cube (`isAssignment_of_assignCheck`). Their tables (`res`,
the paper's `Res`) satisfy the system the table of `O` holds (`tableSat_of_identities`) and, read
through the windows, the decoupled 6SAT formula the circuit describes
(`formula6Sat_of_identities`). When the circuit describes the output indicator `L*` through the
windows, the readable tables are then the readable answers and the table of `O` of strings
`L*` accepts, and the linear tables make the game accept (`accepts_of_identities`,
`accepts_of_dense`).
-/

namespace MIPRE.Tailored.AnsRed

open MvPolynomial LowDegree SAT

variable {F : Type*} [Field F] {L : PcpDims}

/-! ## Tables on the Boolean cube -/

/-- The point of the Boolean cube in `F^k` at the binary digits of `c`, least significant first. -/
def bitPt (k c : ℕ) : Fin k → F := pt fun i : Fin k => c.testBit i

open Classical in
/-- **The table of a polynomial on the Boolean cube** (the paper's `Res`): `true` at `c` when the
polynomial is `1` at the binary digits of `c`. -/
noncomputable def res {k : ℕ} (g : MvPolynomial (Fin k) F) (c : ℕ) : Bool :=
  decide (eval (bitPt k c) g = 1)

/-- The table of `g`, as the string of its `2^k` values. -/
noncomputable def resStr {k : ℕ} (g : MvPolynomial (Fin k) F) : Cost.BitStr :=
  List.ofFn fun c : Fin (2 ^ k) => res g c

/-- The table of `g`, valued in `F₂`. -/
noncomputable def resZ {k : ℕ} (g : MvPolynomial (Fin k) F) (c : ℕ) : ZMod 2 := ofBool (res g c)

/-- The table of a window (`lem:ar-window-describer`): at the index whose lowest bit is the parity
and whose other bits are a cell, the tape encoding `π · g(cell)`. -/
noncomputable def winTbl {k : ℕ} (g : MvPolynomial (Fin k) F) (j : ℕ) : Bool :=
  j.testBit 0 && res g (j / 2)

/-- `g` is an **assignment** (Definition def:zero_on_subcube_and_assignments): `0` or `1` at every
point of the Boolean cube. -/
def IsAssignment {k : ℕ} (g : MvPolynomial (Fin k) F) : Prop :=
  ∀ y : Fin k → Bool, eval (pt y) g = 0 ∨ eval (pt y) g = 1

@[simp] theorem length_resStr {k : ℕ} (g : MvPolynomial (Fin k) F) :
    (resStr g).length = 2 ^ k := by
  simp [resStr]

theorem getElem_resStr {k : ℕ} (g : MvPolynomial (Fin k) F) {c : ℕ} (hc : c < (resStr g).length) :
    (resStr g)[c] = res g c := by
  simp [resStr]

theorem ofBool_mul_ofBool (a b : Bool) : (ofBool a : F) * ofBool b = ofBool (a && b) := by
  cases a <;> cases b <;> simp [ofBool]

theorem ofBool_inj {a b : Bool} : (ofBool a : F) = ofBool b ↔ a = b := by
  cases a <;> cases b <;> simp [ofBool]

theorem ofBool_mul_one_sub (b : Bool) : (ofBool b : F) * (1 - ofBool b) = 0 := by
  cases b <;> simp [ofBool]

/-- An assignment takes the value of its table at every point of the cube. -/
theorem eval_bitPt {k : ℕ} {g : MvPolynomial (Fin k) F} (hg : IsAssignment g) (c : ℕ) :
    eval (bitPt k c) g = ofBool (res g c) := by
  unfold res
  rcases hg (fun i : Fin k => c.testBit i) with h | h
  · rw [bitPt, h]; simp [ofBool]
  · rw [bitPt, h]; simp [ofBool]

/-- A certificate sum vanishes on the cube. -/
theorem certSum_pt_eq_zero {k : ℕ} (y : Fin k → Bool) (β : Fin k → MvPolynomial (Fin k) F) :
    ∑ i, pt y i * (1 - pt y i) * eval (pt y) (β i) = (0 : F) :=
  Finset.sum_eq_zero fun i _ => by rw [pt, ofBool_mul_one_sub, zero_mul]

/-- **An assignment check holding on the cube makes an assignment**
(eq:PCP_condition_1, eq:PCP_condition_2): `g (1 - g)` is the certificate sum, `0` on the cube. -/
theorem isAssignment_of_assignCheck {k : ℕ} {g : MvPolynomial (Fin k) F}
    {β : Fin k → MvPolynomial (Fin k) F} (h : ∀ y : Fin k → Bool, AssignCheck g β (pt y)) :
    IsAssignment g := by
  intro y
  have h0 := h y
  unfold AssignCheck at h0
  rw [certSum_pt_eq_zero, mul_eq_zero, sub_eq_zero] at h0
  exact h0.imp id Eq.symm

/-! ## The system -/

section system

theorem tableSize_two_pow (ℓ dm : ℕ) : tableSize (2 ^ ℓ) (2 ^ dm) = 2 ^ (ℓ + ℓ + 3 * dm + 6) := by
  unfold tableSize
  rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
  congr 1
  ring

theorem tableSize_eq_oW (L : PcpDims) : tableSize (2 ^ L.ℓ) (2 ^ L.dm) = 2 ^ L.oW :=
  tableSize_two_pow _ _

theorem div_two_pow_div_two_pow (u a b : ℕ) : u / 2 ^ a / 2 ^ b = u / 2 ^ (a + b) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem bitPt_comp_oA (u : ℕ) :
    (bitPt L.oW u : Fin L.oW → F) ∘ L.oA = bitPt L.ℓ (idxA (2 ^ L.ℓ) u) := by
  funext j
  simp [bitPt, pt, PcpDims.oA, idxA, Nat.testBit_mod_two_pow, j.2]

theorem bitPt_comp_oB (u : ℕ) :
    (bitPt L.oW u : Fin L.oW → F) ∘ L.oB = bitPt L.ℓ (idxB (2 ^ L.ℓ) u) := by
  funext j
  simp only [Function.comp_apply, bitPt, pt, PcpDims.oB, idxB, Nat.testBit_mod_two_pow, j.2,
    decide_true, Bool.true_and, Nat.testBit_div_two_pow]
  rw [Nat.add_comm]

theorem bitPt_comp_oL₀ (u : ℕ) :
    (bitPt L.oW u : Fin L.oW → F) ∘ L.oL 0 = bitPt L.dm (idx₁ (2 ^ L.ℓ) (2 ^ L.dm) u) := by
  funext j
  simp only [Function.comp_apply, bitPt, pt, PcpDims.oL, idx₁, Nat.testBit_mod_two_pow, j.2,
    decide_true, Bool.true_and, div_two_pow_div_two_pow, Nat.testBit_div_two_pow]
  congr 2
  simp; omega

theorem bitPt_comp_oL₁ (u : ℕ) :
    (bitPt L.oW u : Fin L.oW → F) ∘ L.oL 1 = bitPt L.dm (idx₂ (2 ^ L.ℓ) (2 ^ L.dm) u) := by
  funext j
  simp only [Function.comp_apply, bitPt, pt, PcpDims.oL, idx₂, Nat.testBit_mod_two_pow, j.2,
    decide_true, Bool.true_and, div_two_pow_div_two_pow, Nat.testBit_div_two_pow]
  congr 2
  simp; omega

theorem bitPt_comp_oL₂ (u : ℕ) :
    (bitPt L.oW u : Fin L.oW → F) ∘ L.oL 2 = bitPt L.dm (idx₃ (2 ^ L.ℓ) (2 ^ L.dm) u) := by
  funext j
  simp only [Function.comp_apply, bitPt, pt, PcpDims.oL, idx₃, Nat.testBit_mod_two_pow, j.2,
    decide_true, Bool.true_and, div_two_pow_div_two_pow, Nat.testBit_div_two_pow]
  congr 2
  simp; omega

theorem bitPt_oSgn (u : ℕ) (k : Fin 6) :
    (bitPt L.oW u : Fin L.oW → F) (L.oSgn k) =
      ofBool ((idxS (2 ^ L.ℓ) (2 ^ L.dm) u).testBit k) := by
  simp only [bitPt, pt, PcpDims.oSgn, idxS, div_two_pow_div_two_pow, Nat.testBit_div_two_pow]
  congr 2
  omega

theorem castHom_ofBool [CharP F 2] (b : Bool) :
    ZMod.castHom (dvd_refl 2) F (ofBool b) = ofBool b := by
  cases b <;> simp [ofBool]

theorem val_two_add_castLE (k : Fin 3) :
    (((2 : Fin 6) + Fin.castLE (by omega : 3 ≤ 6) k : Fin 6) : ℕ) = 2 + k := by
  fin_cases k <;> rfl

theorem val_three_add_castLE (k : Fin 3) :
    (((3 : Fin 6) + Fin.castLE (by omega : 3 ≤ 6) k : Fin 6) : ℕ) = 3 + k := by
  fin_cases k <;> rfl

/-- **The system the table of `O` holds is satisfied by the linear tables**
(eq:induced_system_is_satisfied, eq:system_is_satisfied, Observation obs:satisfiability_vs_PCP):
at an index where `O` is `1`, the system check on the cube makes the equation hold in `F`, hence
in `F₂`. -/
theorem tableSat_of_identities [CharP F 2] {T : MvPolynomial (Fin L.m) F} {P : Pcp L F}
    (h : P.Identities T) :
    TableSat (2 ^ L.ℓ) (2 ^ L.dm) (resStr P.gO) (resZ P.gLa) (resZ P.gLb) (resZ (P.gL 0))
      (resZ (P.gL 1)) (resZ (P.gL 2)) := by
  obtain ⟨-, hsys, -, -, hO, -, hLa, hLb, hL⟩ := h
  have aO := isAssignment_of_assignCheck fun y => hO (pt y)
  have aLa := isAssignment_of_assignCheck fun y => hLa (pt y)
  have aLb := isAssignment_of_assignCheck fun y => hLb (pt y)
  have aL := fun k => isAssignment_of_assignCheck fun y => hL k (pt y)
  intro u hu hOu
  rw [tableSize_eq_oW] at hu
  have hres : res P.gO u = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hu)] at hOu
    simpa [getElem_resStr] using hOu
  have hs := hsys (bitPt L.oW u)
  unfold SystemCheck at hs
  rw [show (bitPt L.oW u : Fin L.oW → F) = pt fun i : Fin L.oW => u.testBit i from rfl,
    certSum_pt_eq_zero, ← show (bitPt L.oW u : Fin L.oW → F) = pt fun i : Fin L.oW => u.testBit i
      from rfl, eval_bitPt aO, hres] at hs
  simp only [ofBool, ite_true, one_mul, sub_eq_zero, Fin.sum_univ_three] at hs
  rw [bitPt_comp_oA, bitPt_comp_oB, bitPt_comp_oL₀, bitPt_comp_oL₁, bitPt_comp_oL₂,
    eval_bitPt aLa, eval_bitPt aLb, eval_bitPt (aL 0), eval_bitPt (aL 1), eval_bitPt (aL 2),
    bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, bitPt_oSgn] at hs
  have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  have h30 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h31 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h32 : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [val_two_add_castLE, h5, h30, h31, h32, Fin.val_zero, Fin.val_one] at hs
  apply ZMod.castHom_injective F
  simp only [sgn, resZ, map_add, map_mul, castHom_ofBool]
  linear_combination hs

end system

/-! ## The formula -/

section clauseInput

variable {ℓa ℓb ℓc r : ℕ} (c : Clause6W ℓa ℓb ℓc r)

theorem getD_bitsOfNat_append {m v t : ℕ} (l : List Bool) (ht : t < m) :
    (bitsOfNat m v ++ l).getD t false = v.testBit t := by
  rw [List.getD_append _ _ _ _ (by rw [length_bitsOfNat]; exact ht),
    List.getD_eq_getElem _ _ (by rw [length_bitsOfNat]; exact ht)]
  simp [bitsOfNat]

theorem getD_bitsOfNat_append_right {m v : ℕ} (l : List Bool) (t : ℕ) :
    (bitsOfNat m v ++ l).getD (m + t) false = l.getD t false := by
  rw [List.getD_append_right _ _ _ _ (by rw [length_bitsOfNat]; omega), length_bitsOfNat,
    Nat.add_sub_cancel_left]

/-- The six signs of a clause. -/
def sgns6 : List Bool := [c.l₁.pos, c.l₂.pos, c.l₃.pos, c.l₄.pos, c.l₅.pos, c.l₆.pos]

theorem clauseInput6_assoc : clauseInput6 ℓa ℓb ℓc r c =
    bitsOfNat ℓa c.l₁.var ++ (bitsOfNat ℓb c.l₂.var ++ (bitsOfNat ℓc c.l₃.var ++
      (bitsOfNat r c.l₄.var ++ (bitsOfNat r c.l₅.var ++ (bitsOfNat r c.l₆.var ++ sgns6 c))))) := by
  simp only [clauseInput6, sgns6, List.append_assoc]

theorem getD_clauseInput6_one {t : ℕ} (ht : t < ℓa) :
    (clauseInput6 ℓa ℓb ℓc r c).getD t false = (c.l₁.var : ℕ).testBit t := by
  rw [clauseInput6_assoc, getD_bitsOfNat_append _ ht]

theorem getD_clauseInput6_two {i t : ℕ} (hi : i = ℓa + t) (ht : t < ℓb) :
    (clauseInput6 ℓa ℓb ℓc r c).getD i false = (c.l₂.var : ℕ).testBit t := by
  rw [clauseInput6_assoc, hi, getD_bitsOfNat_append_right, getD_bitsOfNat_append _ ht]

theorem getD_clauseInput6_three {i t : ℕ} (hi : i = ℓa + ℓb + t) (ht : t < ℓc) :
    (clauseInput6 ℓa ℓb ℓc r c).getD i false = (c.l₃.var : ℕ).testBit t := by
  rw [clauseInput6_assoc, hi, Nat.add_assoc, getD_bitsOfNat_append_right,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append _ ht]

theorem getD_clauseInput6_four {i t : ℕ} (hi : i = ℓa + ℓb + ℓc + t) (ht : t < r) :
    (clauseInput6 ℓa ℓb ℓc r c).getD i false = (c.l₄.var : ℕ).testBit t := by
  rw [clauseInput6_assoc, hi, Nat.add_assoc, Nat.add_assoc, getD_bitsOfNat_append_right,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append_right, getD_bitsOfNat_append _ ht]

theorem getD_clauseInput6_five {i t : ℕ} (hi : i = ℓa + ℓb + ℓc + r + t) (ht : t < r) :
    (clauseInput6 ℓa ℓb ℓc r c).getD i false = (c.l₅.var : ℕ).testBit t := by
  rw [clauseInput6_assoc, hi, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append_right, getD_bitsOfNat_append_right,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append _ ht]

theorem getD_clauseInput6_six {i t : ℕ} (hi : i = ℓa + ℓb + ℓc + r + r + t) (ht : t < r) :
    (clauseInput6 ℓa ℓb ℓc r c).getD i false = (c.l₆.var : ℕ).testBit t := by
  rw [clauseInput6_assoc, hi, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append_right, getD_bitsOfNat_append_right,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append_right, getD_bitsOfNat_append _ ht]

theorem getD_clauseInput6_sgn {i k : ℕ} (hi : i = ℓa + ℓb + ℓc + r + r + r + k) :
    (clauseInput6 ℓa ℓb ℓc r c).getD i false = (sgns6 c).getD k false := by
  rw [clauseInput6_assoc, hi, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc, Nat.add_assoc,
    Nat.add_assoc, getD_bitsOfNat_append_right, getD_bitsOfNat_append_right,
    getD_bitsOfNat_append_right, getD_bitsOfNat_append_right, getD_bitsOfNat_append_right,
    getD_bitsOfNat_append_right]

end clauseInput

theorem lit_eval_eq_true_iff {V : Type*} (w : V → Bool) (l : Lit V) :
    l.eval w = true ↔ w l.var = l.pos := by
  unfold Lit.eval
  cases l.pos <;> cases w l.var <;> simp

section formula

variable (L) in
/-- The clauses of the PCP's formula: three windows of index lengths `ℓ + 1, ℓ + 1, |S₀| + 1` and
three witness blocks of index length `r`. -/
abbrev PcpClause : Type := Clause6W (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r

/-- The input wires of the Boolean point `y` hold the clause input of `c`. -/
def InputsAt (y : Fin L.m → Bool) (c : PcpClause L) : Prop :=
  ∀ w : Fin L.m, w.val < L.nIn →
    y w = (clauseInput6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r c).getD w false

variable {y : Fin L.m → Bool} {c : PcpClause L}

theorem nIn_eq (L : PcpDims) :
    L.nIn = (L.ℓ + 1) + (L.ℓ + 1) + (L.oW + 1) + L.r + L.r + L.r + 6 := by
  unfold PcpDims.nIn; omega

theorem pt_πA (hy : InputsAt y c) : (pt y L.πA : F) = ofBool ((c.l₁.var : ℕ).testBit 0) := by
  rw [pt, hy _ (by rw [PcpDims.val_πA, nIn_eq]; omega), PcpDims.val_πA]
  exact congrArg ofBool (getD_clauseInput6_one c (by omega))

theorem pt_comp_vA (hy : InputsAt y c) :
    (pt y : Fin L.m → F) ∘ L.vA = bitPt L.ℓ ((c.l₁.var : ℕ) / 2) := by
  funext t
  have ht := t.2
  simp only [Function.comp_apply, pt, bitPt, Nat.testBit_div_two]
  rw [hy _ (by rw [PcpDims.val_vA, nIn_eq]; omega), PcpDims.val_vA,
    getD_clauseInput6_one c (by omega), Nat.add_comm 1 (t : ℕ)]

theorem pt_πB (hy : InputsAt y c) : (pt y L.πB : F) = ofBool ((c.l₂.var : ℕ).testBit 0) := by
  rw [pt, hy _ (by rw [PcpDims.val_πB, nIn_eq]; omega), PcpDims.val_πB]
  exact congrArg ofBool (getD_clauseInput6_two c rfl (by omega))

theorem pt_comp_vB (hy : InputsAt y c) :
    (pt y : Fin L.m → F) ∘ L.vB = bitPt L.ℓ ((c.l₂.var : ℕ) / 2) := by
  funext t
  have ht := t.2
  simp only [Function.comp_apply, pt, bitPt, Nat.testBit_div_two]
  rw [hy _ (by rw [PcpDims.val_vB, nIn_eq]; omega), PcpDims.val_vB,
    getD_clauseInput6_two c (t := t + 1) (by omega) (by omega)]

theorem pt_πC (hy : InputsAt y c) : (pt y L.πC : F) = ofBool ((c.l₃.var : ℕ).testBit 0) := by
  rw [pt, hy _ (by rw [PcpDims.val_πC, nIn_eq]; omega), PcpDims.val_πC]
  exact congrArg ofBool (getD_clauseInput6_three c rfl (by omega))

theorem pt_comp_vO (hy : InputsAt y c) :
    (pt y : Fin L.m → F) ∘ L.vO = bitPt L.oW ((c.l₃.var : ℕ) / 2) := by
  funext t
  have ht := t.2
  simp only [Function.comp_apply, pt, bitPt, Nat.testBit_div_two]
  rw [hy _ (by rw [PcpDims.val_vO, nIn_eq]; omega), PcpDims.val_vO,
    getD_clauseInput6_three c (t := t + 1) (by omega) (by omega)]

/-- The index of the `k`-th witness literal of a clause. -/
def wVar (c : PcpClause L) (k : Fin 3) : ℕ := ![(c.l₄.var : ℕ), c.l₅.var, c.l₆.var] k

/-- The sign of the `k`-th witness literal of a clause. -/
def wPos (c : PcpClause L) (k : Fin 3) : Bool := ![c.l₄.pos, c.l₅.pos, c.l₆.pos] k

theorem pt_comp_vW (hy : InputsAt y c) (k : Fin 3) :
    (pt y : Fin L.m → F) ∘ L.vW k = bitPt L.r (wVar c k) := by
  funext t
  have ht := t.2
  have hk := k.2
  have hkr : k * L.r + t < 3 * L.r := by nlinarith
  simp only [Function.comp_apply, pt, bitPt]
  rw [hy _ (by rw [PcpDims.val_vW, nIn_eq]; omega), PcpDims.val_vW]
  refine congrArg ofBool ?_
  fin_cases k
  · exact getD_clauseInput6_four c (by simp) ht
  · exact getD_clauseInput6_five c (by simp) ht
  · exact getD_clauseInput6_six c (by simp; omega) ht

theorem pt_sgn (hy : InputsAt y c) (k : Fin 6) :
    (pt y (L.sgn k) : F) = ofBool ((sgns6 c).getD k false) := by
  have hk := k.2
  rw [pt, hy _ (by rw [PcpDims.val_sgn, nIn_eq]; omega), PcpDims.val_sgn]
  exact congrArg ofBool (getD_clauseInput6_sgn c (by omega))

/-- A literal factor of the formula check vanishing at a Boolean point makes its literal true. -/
theorem eq_of_ofBool_sub_eq_zero {a b : Bool} (h : (ofBool a : F) - ofBool b = 0) : a = b :=
  ofBool_inj.1 (sub_eq_zero.1 h)

/-- **The formula the circuit describes is satisfied by the tables**
(eq:Tseitin_satisfiable_induced, eq:formula_is_satisfied, Observation obs:satisfiability_vs_PCP):
for a clause the circuit accepts, the Tseitin polynomial is `1` at the Boolean point holding the
clause's input and the gates' values, so a literal factor vanishes there — the window literal
`π · g(u)` is the table's value at the window's index, and equal to the literal's sign. -/
theorem formula6Sat_of_identities [CharP F 2] {Cc : Circuit} (hWF : Cc.WellFormed)
    (hin : Cc.inputs = L.nIn) (hm : Cc.inputs + Cc.size = L.m) {P : Pcp L F}
    (h : P.Identities (rename (Fin.cast hm) Cc.finiteArith)) :
    (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => winTbl P.gA j)
      (fun j => winTbl P.gB j) (fun j => winTbl P.gO j) (fun j => res (P.gW 0) j)
      (fun j => res (P.gW 1) j) (fun j => res (P.gW 2) j) := by
  obtain ⟨hform, -, hA, hB, hO, hW, -⟩ := h
  have aA := isAssignment_of_assignCheck fun y => hA (pt y)
  have aB := isAssignment_of_assignCheck fun y => hB (pt y)
  have aO := isAssignment_of_assignCheck fun y => hO (pt y)
  have aW := fun k => isAssignment_of_assignCheck fun y => hW k (pt y)
  intro c hc
  have hc' : Cc.eval (fun i => (clauseInput6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r c).getD i
      false) = true := hc
  obtain ⟨z, hz, hT⟩ := (Circuit.eval_iff_exists_finiteArith (F := F) Cc hWF _).1 hc'
  let y : Fin L.m → Bool := fun w => z (Fin.cast hm.symm w)
  have hy : InputsAt y c := fun w hw => by
    have := hz ⟨w.val, by omega⟩
    exact (congrArg z (Fin.ext rfl)).trans this
  have hTy : eval (pt y : Fin L.m → F) (rename (Fin.cast hm) Cc.finiteArith) = 1 := by
    rw [eval_rename]
    exact (congrArg (fun f => eval f Cc.finiteArith) (funext fun i => rfl)).trans hT
  have hf := hform (pt y)
  unfold FormulaCheck at hf
  rw [hTy, certSum_pt_eq_zero, one_mul] at hf
  rw [pt_πA hy, pt_comp_vA hy, pt_πB hy, pt_comp_vB hy, pt_πC hy, pt_comp_vO hy,
    pt_sgn hy, pt_sgn hy, pt_sgn hy, eval_bitPt aA, eval_bitPt aB, eval_bitPt aO,
    ofBool_mul_ofBool, ofBool_mul_ofBool, ofBool_mul_ofBool] at hf
  simp only [Clause6.eval, Bool.or_eq_true, lit_eval_eq_true_iff]
  rcases mul_eq_zero.1 hf with hf | hW3
  · rcases mul_eq_zero.1 hf with hf | hC
    · rcases mul_eq_zero.1 hf with hA' | hB'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (eq_of_ofBool_sub_eq_zero hA')))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (eq_of_ofBool_sub_eq_zero hB')))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (eq_of_ofBool_sub_eq_zero hC))))
  · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 hW3
    rw [pt_comp_vW hy, eval_bitPt (aW k), pt_sgn hy] at hk
    have hk' := eq_of_ofBool_sub_eq_zero hk
    fin_cases k
    · exact Or.inl (Or.inl (Or.inr hk'))
    · exact Or.inl (Or.inr hk')
    · exact Or.inr hk'

end formula

/-! ## The game accepts the decoded answers -/

section accept

open Cost

theorem tapeBits_odd (s : BitStr) {c : ℕ} (hc : c < s.length) : tapeBits s (2 * c + 1) = s[c] := by
  unfold tapeBits
  rw [if_neg (by omega), show (2 * c + 1) / 2 = c by omega, List.getElem?_eq_getElem hc]
  cases s[c] <;> rfl

theorem winTbl_odd {k : ℕ} (g : MvPolynomial (Fin k) F) (c : ℕ) :
    winTbl g (2 * c + 1) = res g c := by
  unfold winTbl
  rw [show (2 * c + 1) / 2 = c by omega, Nat.testBit_zero,
    decide_eq_true (show (2 * c + 1) % 2 = 1 by omega), Bool.true_and]

theorem lenOf_eq_of_lenIs {ℓV : ℕ} (V : TailoredVerifier ℓV) {n : ℕ} {x : BitStr} {κ : Bool}
    {k : ℕ} (h : LenIs V.len n x κ k) : V.lenOf n x κ = k := by
  have hex : ∃ k, LenIs V.len n x κ k := ⟨k, h⟩
  unfold TailoredVerifier.lenOf
  rw [dif_pos hex]
  exact hex.choose_spec.unique h

/-- **The game accepts the decoded answers of a PCP satisfying the checks identically**
(cor:functional_viewpoint_final, clause 2, from the identities): when the circuit describes the
output indicator `L*` of `𝒱` through the windows, the tables of the PCP satisfy the formula, so
there are strings `a, b` that `L*` accepts whose tape encodings the windows hold; the readable
tables are the readable answers, the table of `gO` is the table `O` that `L*` compared, and
the linear tables, which satisfy the system that table holds, complete the readable answers to
answers the game accepts. -/
theorem accepts_of_identities [CharP F 2] (prm : PolyTimeFun ℕ (Unary × Unary)) {ℓV : ℕ}
    (V : TailoredVerifier ℓV) {n : ℕ} (xq yq : V.Questions n)
    (hℓ : (prm n).1.length = L.ℓ) (hdm : (prm n).2.length = L.dm) {Cc : Circuit} {Tt : ℕ}
    (hWF : Cc.WellFormed) (hin : Cc.inputs = L.nIn) (hm : Cc.inputs + Cc.size = L.m)
    (hdesc : Cc.DescribesWindows (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r (lstar prm V) n
      (CL.toBits xq) (CL.toBits yq) Tt)
    {P : Pcp L F} (h : P.Identities (rename (Fin.cast hm) Cc.finiteArith)) :
    (V.tgame n).Accepts xq yq
      ((resStr P.gA).take ((V.tgame n).lenR xq) ++ readBlock ((V.tgame n).lenL xq) (resZ P.gLa))
      ((resStr P.gB).take ((V.tgame n).lenR yq) ++
        readBlock ((V.tgame n).lenL yq) (resZ P.gLb)) := by
  have hsat := formula6Sat_of_identities hWF hin hm h
  have htab := tableSat_of_identities h
  obtain ⟨ap, bp, -, -, hA, hB, hC, hacc⟩ := (hdesc _ _ _).1 ⟨_, _, _, hsat⟩
  obtain ⟨lRx, lLx, lRy, lLy, cs, hRx, hLx, hRy, hLy, hcs, hok⟩ :=
    (lstar_accepts_iff prm V n _ _ ap bp).1 hacc.accepts
  rw [hℓ, hdm] at hok
  have hok' := hok
  obtain ⟨hRxN, -, hRyN, -, hbl, hal, -, -⟩ := hok'
  rw [tableSize_eq_oW] at hal
  have hNpos : 0 < 2 ^ L.ℓ := Nat.two_pow_pos _
  have hpow : 2 ^ (L.ℓ + 1) = 2 * 2 ^ L.ℓ := by rw [pow_succ]; ring
  have hpowO : 2 ^ (L.oW + 1) = 2 * 2 ^ L.oW := by rw [pow_succ]; ring
  -- the windows' odd positions hold the tables
  have hapA : ∀ c (hc : c < 2 ^ L.ℓ), ap[c]'(by omega) = res P.gA c := fun c hc => by
    have := hA ⟨2 * c + 1, by omega⟩
    simp only at this
    rw [winTbl_odd, tapeBits_odd _ (by omega)] at this
    exact this.symm
  have hbpB : ∀ c (hc : c < 2 ^ L.ℓ), bp[c]'(by omega) = res P.gB c := fun c hc => by
    have := hB ⟨2 * c + 1, by omega⟩
    simp only at this
    rw [winTbl_odd, tapeBits_odd _ (by omega)] at this
    exact this.symm
  have hapC : ∀ c (hc : c < 2 ^ L.oW), ap[2 ^ L.ℓ + c]'(by omega) = res P.gO c := fun c hc => by
    have := hC ⟨2 * c + 1, by omega⟩
    simp only at this
    rw [winTbl_odd, show 2 ^ (L.ℓ + 1) + (2 * c + 1) = 2 * (2 ^ L.ℓ + c) + 1 by omega,
      tapeBits_odd _ (by omega)] at this
    exact this.symm
  have hdrop : ap.drop (2 ^ L.ℓ) = resStr P.gO := by
    apply List.ext_getElem (by simp; omega)
    intro c h1 h2
    rw [List.getElem_drop, hapC c (by simpa using h2), getElem_resStr]
  have htakeA : ap.take lRx = (resStr P.gA).take lRx := by
    apply List.ext_getElem (by simp; omega)
    intro c h1 h2
    simp only [List.length_take] at h1 h2
    rw [List.getElem_take, List.getElem_take, hapA c (by omega), getElem_resStr]
  have htakeB : bp.take lRy = (resStr P.gB).take lRy := by
    apply List.ext_getElem (by simp; omega)
    intro c h1 h2
    simp only [List.length_take] at h1 h2
    rw [List.getElem_take, List.getElem_take, hbpB c (by omega), getElem_resStr]
  -- the game's lengths and constraints are those `L*` read
  have eRx : (V.tgame n).lenR xq = lRx := lenOf_eq_of_lenIs V hRx
  have eLx : (V.tgame n).lenL xq = lLx := lenOf_eq_of_lenIs V hLx
  have eRy : (V.tgame n).lenR yq = lRy := lenOf_eq_of_lenIs V hRy
  have eLy : (V.tgame n).lenL yq = lLy := lenOf_eq_of_lenIs V hLy
  have hx : V.LenDefined n (CL.toBits xq) := fun κ => by
    cases κ
    · exact ⟨_, hRx⟩
    · exact ⟨_, hLx⟩
  have hy : V.LenDefined n (CL.toBits yq) := fun κ => by
    cases κ
    · exact ⟨_, hRy⟩
    · exact ⟨_, hLy⟩
  have ecs : (V.tgame n).cons xq yq (ap.take lRx) (bp.take lRy) = cs :=
    V.consOf_eq_of hx hy hcs
  rw [← hdrop] at htab
  have hfin := accepts_of_lstarOK (V.tgame n) eRx eLx eRy eLy ecs hNpos hok htab
  rw [htakeA, htakeB] at hfin
  rw [eRx, eLx, eRy, eLy]
  exact hfin

/-- **The soundness of the PCP for the output indicator**
(prop:completeness_and_soundness_of_PCP_for_V_n and cor:functional_viewpoint_final, clause 2): a
PCP of degree `d` passing the thirteen checks on a set of points of density more than
`m · (5 + 6(d + 1)) / q` has decoded answers that the game accepts. -/
theorem accepts_of_dense [CharP F 2] [Fintype F] [DecidableEq F]
    (prm : PolyTimeFun ℕ (Unary × Unary)) {ℓV : ℕ} (V : TailoredVerifier ℓV) {n : ℕ}
    (xq yq : V.Questions n) (hℓ : (prm n).1.length = L.ℓ) (hdm : (prm n).2.length = L.dm)
    {Cc : Circuit} {Tt : ℕ} (hWF : Cc.WellFormed) (hin : Cc.inputs = L.nIn)
    (hm : Cc.inputs + Cc.size = L.m)
    (hdesc : Cc.DescribesWindows (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r (lstar prm V) n
      (CL.toBits xq) (CL.toBits yq) Tt)
    {P : Pcp L F} {d : ℕ} (hP : P.IndDeg d) (S : Finset (Fin L.m → F))
    (hS : ∀ p ∈ S, P.Passes (rename (Fin.cast hm) Cc.finiteArith) p)
    (hdens : (L.m : ℝ) * chkDeg 5 d / Fintype.card F <
      (S.card : ℝ) / (Fintype.card F : ℝ) ^ L.m) :
    (V.tgame n).Accepts xq yq
      ((resStr P.gA).take ((V.tgame n).lenR xq) ++ readBlock ((V.tgame n).lenL xq) (resZ P.gLa))
      ((resStr P.gB).take ((V.tgame n).lenR yq) ++
        readBlock ((V.tgame n).lenL yq) (resZ P.gLb)) := by
  have hT : ∀ i, (rename (Fin.cast hm) (Cc.finiteArith (F := F))).degreeOf i ≤ 5 :=
    degreeOf_rename_le_of_injective (Fin.cast_injective hm) (Circuit.degreeOf_finiteArith_le Cc hWF)
  exact accepts_of_identities prm V xq yq hℓ hdm hWF hin hm hdesc
    (identities_of_dense hT hP S hS hdens)

end accept

end MIPRE.Tailored.AnsRed

end

/- MIPRE.Tailored.AnsRed.Slots -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The polynomials of a PCP, slot by slot

The answer-reduced game (`defn:combi_ans_red`, II:10285) asks the oracle for a PCP evaluated at a
point or restricted to a line, and the isolated players for two of its polynomials: Alice for the
two assignments `g_A, g_{La}` of the first answer, Bob for those of the second (Table
tab:Answer_Lengths_combinatorial_ans_red). This file names the polynomials of a PCP (`Pcp`), so
that the game can list them as codewords and compare them across players.

* `Slot L`: one slot for each polynomial of a PCP of layout `L`, with its readability
  (`Slot.readable`), the number of its variables (`Slot.size`) and their place among the PCP's
  (`Slot.emb`, the blocks of Definition defn:blocks_of_vars_circuit).
* The codewords of a role (`slotsOf`), readable first: the oracle's are all the slots
  (`oSlots`, `heartsuit = ♥^R + ♥^L` of eq:def_heartsuit), an isolated player's the two of its
  answer.
* A PCP's polynomial in a slot (`Pcp.slot`), its value at a point (`Pcp.slotEval`), and the
  thirteen checks on slot values (`PassesV`), which are the checks of `Pcp.Passes`
  (`passes_iff_passesV`), split into the part on readable values (`PassesR`) and the part the
  linear values enter (`PassesL`).
* From polynomials on more variables that each depend only on their slot's block — what the
  game's indifference check guarantees — the PCP they are (`Pcp.ofPolys`): its slots, renamed
  back, are the given polynomials (`rename_ofPolys_slot`), so its values are theirs.
-/

namespace MIPRE.Tailored.AnsRed

open MvPolynomial

variable {L : PcpDims}

/-- **The slots of a PCP** (Definition defn:PCP_of_V_n_satisfied): one for each polynomial, the
readable ones first. -/
inductive Slot (L : PcpDims)
  | gA
  | gB
  | gO
  | gW (k : Fin 3)
  | αR (X : Fin L.m)
  | βA (i : Fin L.ℓ)
  | βB (i : Fin L.ℓ)
  | βO (i : Fin L.oW)
  | βW (k : Fin 3) (i : Fin L.r)
  | gLa
  | gLb
  | gL (k : Fin 3)
  | αL (X : Fin L.oW)
  | βLa (i : Fin L.ℓ)
  | βLb (i : Fin L.ℓ)
  | βL (k : Fin 3) (i : Fin L.dm)
  deriving DecidableEq

namespace Slot

/-- Whether a slot is readable: the paper's `Π^R`. -/
def readable : Slot L → Bool
  | gA | gB | gO | gW _ | αR _ | βA _ | βB _ | βO _ | βW _ _ => true
  | gLa | gLb | gL _ | αL _ | βLa _ | βLb _ | βL _ _ => false

/-- The number of variables of a slot's polynomial. -/
def size : Slot L → ℕ
  | gA | βA _ | gB | βB _ | gLa | βLa _ | gLb | βLb _ => L.ℓ
  | gO | βO _ | αL _ => L.oW
  | gW _ | βW _ _ => L.r
  | αR _ => L.m
  | gL _ | βL _ _ => L.dm

/-- **The block of a slot**: where its variables sit among the PCP's. -/
def emb : (s : Slot L) → Fin s.size → Fin L.m
  | gA | βA _ => L.vA
  | gB | βB _ => L.vB
  | gO | βO _ | αL _ => L.vO
  | gW k | βW k _ => L.vW k
  | αR _ => id
  | gLa | βLa _ => L.vO ∘ L.oA
  | gLb | βLb _ => L.vO ∘ L.oB
  | gL k | βL k _ => L.vO ∘ L.oL k

theorem emb_injective : ∀ s : Slot L, Function.Injective s.emb
  | gA | βA _ => L.vA_injective
  | gB | βB _ => L.vB_injective
  | gO | βO _ | αL _ => L.vO_injective
  | gW k | βW k _ => L.vW_injective k
  | αR _ => Function.injective_id
  | gLa | βLa _ => L.vO_injective.comp L.oA_injective
  | gLb | βLb _ => L.vO_injective.comp L.oB_injective
  | gL k | βL k _ => L.vO_injective.comp (L.oL_injective k)

end Slot

/-! ## The codewords of the roles -/

variable (L) in
/-- The readable slots, in the order of the oracle's codewords. -/
def rSlots : List (Slot L) :=
  [.gA, .gB, .gO] ++ List.ofFn Slot.gW ++ List.ofFn Slot.αR ++ List.ofFn Slot.βA ++
    List.ofFn Slot.βB ++ List.ofFn Slot.βO ++
      (List.finRange 3).flatMap fun k => List.ofFn (Slot.βW k)

variable (L) in
/-- The linear slots, in the order of the oracle's codewords. -/
def lSlots : List (Slot L) :=
  [.gLa, .gLb] ++ List.ofFn Slot.gL ++ List.ofFn Slot.αL ++ List.ofFn Slot.βLa ++
    List.ofFn Slot.βLb ++ (List.finRange 3).flatMap fun k => List.ofFn (Slot.βL k)

variable (L) in
/-- **The readable codewords of a role**: all the readable slots for the oracle, `g_A` for Alice
and `g_B` for Bob. -/
def rOf : Role → List (Slot L)
  | .oracle => rSlots L
  | .alice => [.gA]
  | .bob => [.gB]

variable (L) in
/-- **The linear codewords of a role**: all the linear slots for the oracle, `g_{La}` for Alice
and `g_{Lb}` for Bob. -/
def lOf : Role → List (Slot L)
  | .oracle => lSlots L
  | .alice => [.gLa]
  | .bob => [.gLb]

variable (L) in
/-- **The codewords of a role**, readable first. -/
def slotsOf (r : Role) : List (Slot L) := rOf L r ++ lOf L r

theorem readable_of_mem_rSlots {s : Slot L} (h : s ∈ rSlots L) : s.readable = true := by
  simp only [rSlots, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_ofFn', Set.mem_range, List.mem_flatMap, List.mem_finRange, true_and] at h
  rcases h with rfl | rfl | rfl |
    (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) <;> rfl

theorem not_readable_of_mem_lSlots {s : Slot L} (h : s ∈ lSlots L) : s.readable = false := by
  simp only [lSlots, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_ofFn', Set.mem_range, List.mem_flatMap, List.mem_finRange, true_and] at h
  rcases h with rfl | rfl | ((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) <;> rfl

theorem readable_of_mem_rOf {r : Role} {s : Slot L} (h : s ∈ rOf L r) : s.readable = true := by
  cases r
  · exact readable_of_mem_rSlots h
  · simp only [rOf, List.mem_singleton] at h; subst h; rfl
  · simp only [rOf, List.mem_singleton] at h; subst h; rfl

theorem not_readable_of_mem_lOf {r : Role} {s : Slot L} (h : s ∈ lOf L r) :
    s.readable = false := by
  cases r
  · exact not_readable_of_mem_lSlots h
  · simp only [lOf, List.mem_singleton] at h; subst h; rfl
  · simp only [lOf, List.mem_singleton] at h; subst h; rfl

/-- **Every slot is a codeword of the oracle.** -/
theorem mem_slotsOf_oracle (s : Slot L) : s ∈ slotsOf L .oracle := by
  simp only [slotsOf, rOf, lOf, rSlots, lSlots, List.cons_append, List.nil_append,
    List.mem_cons, List.mem_append, List.mem_ofFn', Set.mem_range, List.mem_flatMap,
    List.mem_finRange, true_and]
  cases s <;> simp

theorem mem_rSlots_of_readable {s : Slot L} (h : s.readable = true) : s ∈ rSlots L := by
  have hm := mem_slotsOf_oracle s
  simp only [slotsOf, rOf, lOf, List.mem_append] at hm
  rcases hm with hm | hm
  · exact hm
  · rw [not_readable_of_mem_lSlots hm] at h
    exact absurd h (by simp)

/-! ## Positions among the oracle's codewords -/

/-- **The position of a slot among the oracle's codewords.** -/
def idxO (s : Slot L) : ℕ := (slotsOf L .oracle).idxOf s

theorem idxO_lt (s : Slot L) : idxO s < (slotsOf L .oracle).length :=
  List.idxOf_lt_length_of_mem (mem_slotsOf_oracle s)

theorem getElem_idxO (s : Slot L) : (slotsOf L .oracle)[idxO s]'(idxO_lt s) = s :=
  List.getElem_idxOf (idxO_lt s)

/-- **A readable slot sits among the oracle's readable codewords.** -/
theorem idxO_lt_of_readable {s : Slot L} (h : s.readable = true) :
    idxO s < (rSlots L).length := by
  have hm := mem_rSlots_of_readable h
  rw [idxO, slotsOf, rOf, List.idxOf_append_of_mem hm]
  exact List.idxOf_lt_length_of_mem hm

/-- A codeword of a role is readable exactly when it is among the role's readable ones. -/
theorem readable_getElem_slotsOf (r : Role) {c : ℕ} (hc : c < (slotsOf L r).length) :
    ((slotsOf L r)[c]).readable = true ↔ c < (rOf L r).length := by
  simp only [slotsOf] at hc ⊢
  by_cases h : c < (rOf L r).length
  · rw [List.getElem_append_left h]
    exact iff_of_true (readable_of_mem_rOf (List.getElem_mem _)) h
  · rw [List.getElem_append_right (by omega)]
    rw [not_readable_of_mem_lOf (List.getElem_mem _)]
    exact iff_of_false (by simp) h

theorem length_rSlots : (rSlots L).length = 6 + L.m + L.ℓ + L.ℓ + L.oW + 3 * L.r := by
  simp only [rSlots, List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    List.length_flatMap, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

theorem length_lSlots : (lSlots L).length = 5 + L.oW + L.ℓ + L.ℓ + 3 * L.dm := by
  simp only [lSlots, List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    List.length_flatMap, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]

/-! ## A PCP's slots -/

section Values

variable {F : Type*} [CommRing F]

/-- **A PCP's polynomial in a slot**, on the slot's variables. -/
def Pcp.slot (P : Pcp L F) : (s : Slot L) → MvPolynomial (Fin s.size) F
  | .gA => P.gA
  | .gB => P.gB
  | .gO => P.gO
  | .gW k => P.gW k
  | .αR X => P.αR X
  | .βA i => P.βA i
  | .βB i => P.βB i
  | .βO i => P.βO i
  | .βW k i => P.βW k i
  | .gLa => P.gLa
  | .gLb => P.gLb
  | .gL k => P.gL k
  | .αL X => P.αL X
  | .βLa i => P.βLa i
  | .βLb i => P.βLb i
  | .βL k i => P.βL k i

/-- **A PCP's value in a slot** at a point of the PCP's variables. -/
noncomputable def Pcp.slotEval (P : Pcp L F) (p : Fin L.m → F) (s : Slot L) : F := eval (p ∘ s.emb) (P.slot s)

/-- A PCP's polynomial in a slot, on all the PCP's variables. -/
noncomputable def Pcp.slotPoly (P : Pcp L F) (s : Slot L) : MvPolynomial (Fin L.m) F :=
  rename s.emb (P.slot s)

theorem Pcp.eval_slotPoly (P : Pcp L F) (p : Fin L.m → F) (s : Slot L) :
    eval p (P.slotPoly s) = P.slotEval p s := by
  rw [slotPoly, eval_rename, slotEval]

/-- The formula check on the values of the slots at a point. -/
def FormulaCheckV (T : MvPolynomial (Fin L.m) F) (w : Slot L → F) (p : Fin L.m → F) : Prop :=
  eval p T * (p L.πA * w .gA - p (L.sgn 0)) * (p L.πB * w .gB - p (L.sgn 1)) *
      (p L.πC * w .gO - p (L.sgn 2)) *
      ∏ k : Fin 3, (w (.gW k) - p (L.sgn (3 + k.castLE (by omega)))) =
    ∑ X, p X * (1 - p X) * w (.αR X)

/-- The system check on the values of the slots at a point of the index space of `O`. -/
def SystemCheckV (w : Slot L → F) (x : Fin L.oW → F) : Prop :=
  w .gO * (x (L.oSgn 0) * w .gLa + x (L.oSgn 1) * w .gLb +
      ∑ k : Fin 3, x (L.oSgn (2 + k.castLE (by omega))) * w (.gL k) - x (L.oSgn 5)) =
    ∑ X, x X * (1 - x X) * w (.αL X)

/-- An assignment check on values: `g (1 - g)` is the certificate sum at `x`. -/
def AssignCheckV {k : ℕ} (g : F) (β : Fin k → F) (x : Fin k → F) : Prop :=
  g * (1 - g) = ∑ i, x i * (1 - x i) * β i

/-- **The thirteen checks on the values of the slots** at a point, in the order of
`Pcp.Passes`. -/
def PassesV (T : MvPolynomial (Fin L.m) F) (w : Slot L → F) (p : Fin L.m → F) : Prop :=
  FormulaCheckV T w p ∧ SystemCheckV w (p ∘ L.vO) ∧
    AssignCheckV (w .gA) (fun i => w (.βA i)) (p ∘ L.vA) ∧
    AssignCheckV (w .gB) (fun i => w (.βB i)) (p ∘ L.vB) ∧
    AssignCheckV (w .gO) (fun i => w (.βO i)) (p ∘ L.vO) ∧
    (∀ k, AssignCheckV (w (.gW k)) (fun i => w (.βW k i)) (p ∘ L.vW k)) ∧
    AssignCheckV (w .gLa) (fun i => w (.βLa i)) (p ∘ L.vO ∘ L.oA) ∧
    AssignCheckV (w .gLb) (fun i => w (.βLb i)) (p ∘ L.vO ∘ L.oB) ∧
    ∀ k, AssignCheckV (w (.gL k)) (fun i => w (.βL k i)) (p ∘ L.vO ∘ L.oL k)

/-- **The checks of a PCP at a point are the checks on its values there.** -/
theorem passes_iff_passesV (T : MvPolynomial (Fin L.m) F) (P : Pcp L F) (p : Fin L.m → F) :
    P.Passes T p ↔ PassesV T (P.slotEval p) p := Iff.rfl

/-- The checks on the readable values: the formula check and the readable assignment checks. -/
def PassesR (T : MvPolynomial (Fin L.m) F) (w : Slot L → F) (p : Fin L.m → F) : Prop :=
  FormulaCheckV T w p ∧
    AssignCheckV (w .gA) (fun i => w (.βA i)) (p ∘ L.vA) ∧
    AssignCheckV (w .gB) (fun i => w (.βB i)) (p ∘ L.vB) ∧
    AssignCheckV (w .gO) (fun i => w (.βO i)) (p ∘ L.vO) ∧
    ∀ k, AssignCheckV (w (.gW k)) (fun i => w (.βW k i)) (p ∘ L.vW k)

/-- The checks the linear values enter: the system check and the linear assignment checks. -/
def PassesL (w : Slot L → F) (p : Fin L.m → F) : Prop :=
  SystemCheckV w (p ∘ L.vO) ∧
    AssignCheckV (w .gLa) (fun i => w (.βLa i)) (p ∘ L.vO ∘ L.oA) ∧
    AssignCheckV (w .gLb) (fun i => w (.βLb i)) (p ∘ L.vO ∘ L.oB) ∧
    ∀ k, AssignCheckV (w (.gL k)) (fun i => w (.βL k i)) (p ∘ L.vO ∘ L.oL k)

noncomputable instance [DecidableEq F] (T : MvPolynomial (Fin L.m) F) (w : Slot L → F)
    (p : Fin L.m → F) : Decidable (PassesR T w p) := by
  unfold PassesR FormulaCheckV AssignCheckV
  infer_instance

theorem passesV_iff (T : MvPolynomial (Fin L.m) F) (w : Slot L → F) (p : Fin L.m → F) :
    PassesV T w p ↔ PassesR T w p ∧ PassesL w p := by
  unfold PassesV PassesR PassesL
  tauto

/-- **The readable checks read only readable values.** -/
theorem passesR_congr (T : MvPolynomial (Fin L.m) F) {w w' : Slot L → F} (p : Fin L.m → F)
    (h : ∀ s, s.readable = true → w s = w' s) : PassesR T w p ↔ PassesR T w' p := by
  have e : ∀ s, s.readable = true → w s = w' s := h
  unfold PassesR FormulaCheckV AssignCheckV
  rw [e .gA rfl, e .gB rfl, e .gO rfl]
  simp only [e (.gW _) rfl, e (.αR _) rfl, e (.βA _) rfl, e (.βB _) rfl, e (.βO _) rfl,
    e (.βW _ _) rfl]

end Values

/-! ## The PCP of block-local polynomials -/

section OfPolys

variable {F : Type*} [CommRing F] {N : ℕ} (ι : Fin L.m → Fin N) (hι : Function.Injective ι)

/-- The polynomial on a slot's variables that a polynomial on `N` variables is, when it depends
only on the slot's block (placed among the `N` variables by `ι`). -/
noncomputable def slotOf (s : Slot L) (g : MvPolynomial (Fin N) F) : MvPolynomial (Fin s.size) F :=
  killCompl (hι.comp s.emb_injective) g

/-- **The PCP of a family of polynomials on `N` variables**, one per slot, each read on its
slot's block. -/
noncomputable def Pcp.ofPolys (f : Slot L → MvPolynomial (Fin N) F) : Pcp L F where
  gA := slotOf ι hι .gA (f .gA)
  gB := slotOf ι hι .gB (f .gB)
  gO := slotOf ι hι .gO (f .gO)
  gW k := slotOf ι hι (.gW k) (f (.gW k))
  gLa := slotOf ι hι .gLa (f .gLa)
  gLb := slotOf ι hι .gLb (f .gLb)
  gL k := slotOf ι hι (.gL k) (f (.gL k))
  αR X := slotOf ι hι (.αR X) (f (.αR X))
  αL X := slotOf ι hι (.αL X) (f (.αL X))
  βA i := slotOf ι hι (.βA i) (f (.βA i))
  βB i := slotOf ι hι (.βB i) (f (.βB i))
  βO i := slotOf ι hι (.βO i) (f (.βO i))
  βW k i := slotOf ι hι (.βW k i) (f (.βW k i))
  βLa i := slotOf ι hι (.βLa i) (f (.βLa i))
  βLb i := slotOf ι hι (.βLb i) (f (.βLb i))
  βL k i := slotOf ι hι (.βL k i) (f (.βL k i))

theorem Pcp.slot_ofPolys (f : Slot L → MvPolynomial (Fin N) F) (s : Slot L) :
    (Pcp.ofPolys ι hι f).slot s = slotOf ι hι s (f s) := by
  cases s <;> rfl

/-- A polynomial that depends only on a slot's block is the renaming of its reading there. -/
theorem rename_slotOf {s : Slot L} {g : MvPolynomial (Fin N) F}
    (hg : ↑g.vars ⊆ Set.range (ι ∘ s.emb)) : rename (ι ∘ s.emb) (slotOf ι hι s g) = g := by
  obtain ⟨q, rfl⟩ := exists_rename_eq_of_vars_subset_range g _ (hι.comp s.emb_injective) hg
  rw [slotOf, killCompl_rename_app]

/-- **The slots of the PCP of block-local polynomials, renamed back, are the polynomials.** -/
theorem rename_ofPolys_slot {f : Slot L → MvPolynomial (Fin N) F}
    (hf : ∀ s, ↑(f s).vars ⊆ Set.range (ι ∘ s.emb)) (s : Slot L) :
    rename (ι ∘ s.emb) ((Pcp.ofPolys ι hι f).slot s) = f s := by
  rw [Pcp.slot_ofPolys, rename_slotOf ι hι (hf s)]

/-- **The values of the PCP of block-local polynomials are theirs.** -/
theorem slotEval_ofPolys {f : Slot L → MvPolynomial (Fin N) F}
    (hf : ∀ s, ↑(f s).vars ⊆ Set.range (ι ∘ s.emb)) (u : Fin N → F) (s : Slot L) :
    (Pcp.ofPolys ι hι f).slotEval (u ∘ ι) s = eval u (f s) := by
  conv_rhs => rw [← rename_ofPolys_slot ι hι hf s]
  rw [eval_rename, Pcp.slotEval]
  rfl

/-- **The PCP of block-local polynomials of individual degree at most `d` has degree at most
`d`.** -/
theorem indDeg_ofPolys {f : Slot L → MvPolynomial (Fin N) F}
    (hf : ∀ s, ↑(f s).vars ⊆ Set.range (ι ∘ s.emb)) {d : ℕ}
    (hd : ∀ s i, (f s).degreeOf i ≤ d) : (Pcp.ofPolys ι hι f).IndDeg d := by
  have key : ∀ s (i : Fin s.size), ((Pcp.ofPolys ι hι f).slot s).degreeOf i ≤ d := by
    intro s i
    have h := hd s ((ι ∘ s.emb) i)
    rw [← rename_ofPolys_slot ι hι hf s,
      degreeOf_rename_of_injective (hι.comp s.emb_injective)] at h
    exact h
  exact ⟨key .gA, key .gB, key .gO, fun k => key (.gW k), key .gLa, key .gLb,
    fun k => key (.gL k), fun X => key (.αR X), fun X => key (.αL X), fun i => key (.βA i),
    fun i => key (.βB i), fun i => key (.βO i), fun k i => key (.βW k i), fun i => key (.βLa i),
    fun i => key (.βLb i), fun k i => key (.βL k i)⟩

end OfPolys

end MIPRE.Tailored.AnsRed

end

/- MIPRE.Tailored.AnsRed.IndicatorCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The running time of the output indicator

The time bound of `L*` (eq:time_bound_L*, II:8516) in the relative-cost reading: on an encoded
input `(n, x, y, a, b)`, the output indicator `lstarProg prm L LP` halts within `lstarBound`, an
explicit function of the time `T (|d| + 1)^k` of the calls of `L` and `LP` on inputs `(n, d)`, of
the size of the input, and of the time bound of the check, polynomial in the size of the state it
reads (`lstarProg_halts`). So it accepts what it accepts within that bound
(`lstar_acceptsWithin`), the form in which the describer of `lem:ar-window-describer` reads it.
The check is polynomial in its input and its input holds the answers `a` and `b`, so the bound is
polynomial in their lengths: on the honest answers, in `2^ℓ` and `2^◇`.
-/

namespace MIPRE.Tailored.AnsRed

open Cost Cost.PolyTimeFun Cost.Data

/-- The explicit bound on the running time of the output indicator on an encoded input of size
`S`, from the time `T Z^k` of a call whose argument has size less than `Z`. -/
noncomputable def lstarBound (prm : PolyTimeFun ℕ (Unary × Unary)) (T k S Z : ℕ) : ℕ :=
  let Y := T * Z ^ k
  let A1 := Y + S + 1
  let A2 := Y + A1 + 1
  let A3 := Y + A2 + 1
  let A4 := Y + A3 + 1
  let A5 := Y + A4 + 1
  (2 * canonIn₁.timeBound.eval S + 2 * Y + S + 8) +
    (2 * canonIn₂.timeBound.eval A1 + 2 * Y + A1 + 8) +
    (2 * canonIn₃.timeBound.eval A2 + 2 * Y + A2 + 8) +
    (2 * canonIn₄.timeBound.eval A3 + 2 * Y + A3 + 8) +
    (2 * canonIn₅.timeBound.eval A4 + 2 * Y + A4 + 8) +
    (lstarFinal prm).timeBound.eval A5 + 5

/-- **The output indicator halts within `lstarBound`** on an encoded input of index `n`, when `L`
and `LP` halt within `T (|d| + 1)^k` on every input `(n, d)`: every call's argument is a
component of the input, of size at most twice its size. -/
theorem lstarProg_halts (prm : PolyTimeFun ℕ (Unary × Unary)) {L P : Prog}
    (hL : L.WellScoped 1) (hP : P.WellScoped 1) {n T k : ℕ}
    (hLt : ∀ d : Data, HaltsWithin L (.cons (encode n) d) (T * (d.size + 1) ^ k))
    (hPt : ∀ d : Data, HaltsWithin P (.cons (encode n) d) (T * (d.size + 1) ^ k)) (i : DIn)
    (hi : i.1 = n) :
    HaltsWithin (lstarProg prm L P) (encode i)
      (lstarBound prm T k (esize i) (2 * esize i + 2)) := by
  obtain ⟨n', x, y, a, b⟩ := i
  subst hi
  have hb := esize_bool_le' false
  have hb' := esize_bool_le' true
  have hS : esize ((n', x, y, a, b) : DIn) =
      esize n' + esize x + esize y + esize a + esize b + 4 := by
    simp only [esize_prod]; omega
  obtain ⟨r₁, t₁, h₁, hr₁, ht₁⟩ := step_runs canonIn₁ hL hLt (n', x, y, a, b) rfl
    (Z := 2 * esize ((n', x, y, a, b) : DIn) + 2) (by simp only [canonIn₁_apply, esize_prod]; omega)
  obtain ⟨r₂, t₂, h₂, hr₂, ht₂⟩ := step_runs canonIn₂ hL hLt (r₁, (n', x, y, a, b)) rfl
    (Z := 2 * esize ((n', x, y, a, b) : DIn) + 2) (by simp only [canonIn₂_apply, esize_prod]; omega)
  obtain ⟨r₃, t₃, h₃, hr₃, ht₃⟩ := step_runs canonIn₃ hL hLt (r₂, r₁, (n', x, y, a, b)) rfl
    (Z := 2 * esize ((n', x, y, a, b) : DIn) + 2) (by simp only [canonIn₃_apply, esize_prod]; omega)
  obtain ⟨r₄, t₄, h₄, hr₄, ht₄⟩ := step_runs canonIn₄ hL hLt (r₃, r₂, r₁, (n', x, y, a, b)) rfl
    (Z := 2 * esize ((n', x, y, a, b) : DIn) + 2) (by simp only [canonIn₄_apply, esize_prod]; omega)
  obtain ⟨r₀, t₅, h₅, hr₀, ht₅⟩ := step_runs canonIn₅ hP hPt (r₄, r₃, r₂, r₁, (n', x, y, a, b))
    rfl (Z := 2 * esize ((n', x, y, a, b) : DIn) + 2) (by
      simp only [canonIn₅_apply, esize_prod]
      have ha : esize (a.take (spineList r₁).length) ≤ esize a := RepProg.esize_take_le a _
      have hb₂ : esize (b.take (spineList r₃).length) ≤ esize b := RepProg.esize_take_le b _
      omega)
  obtain ⟨tf, htf, hf⟩ := (lstarFinal prm).computes (r₀, r₄, r₃, r₂, r₁, (n', x, y, a, b))
  have c₄ := seqProg_runs (lstarFinal prm).closed h₅ hf
  have c₃ := seqProg_runs (lstarTail₄_wellScoped prm hP) h₄ c₄
  have c₂ := seqProg_runs (lstarTail₃_wellScoped prm hL hP) h₃ c₃
  have c₁ := seqProg_runs (lstarTail₂_wellScoped prm hL hP) h₂ c₂
  have c₀ := seqProg_runs (lstarTail₁_wellScoped prm hL hP) h₁ c₁
  refine ⟨_, _, ?_, c₀⟩
  unfold lstarBound
  dsimp only
  generalize hY : T * (2 * esize ((n', x, y, a, b) : DIn) + 2) ^ k = Y at *
  set S := esize ((n', x, y, a, b) : DIn) with hS'
  have a1 : esize (r₁, ((n', x, y, a, b) : DIn)) ≤ Y + S + 1 := by
    rw [esize_prod, esize_data]; omega
  have a2 : esize (r₂, r₁, ((n', x, y, a, b) : DIn)) ≤ Y + (Y + S + 1) + 1 := by
    rw [esize_prod, esize_data]; omega
  have a3 : esize (r₃, r₂, r₁, ((n', x, y, a, b) : DIn)) ≤ Y + (Y + (Y + S + 1) + 1) + 1 := by
    rw [esize_prod, esize_data]; omega
  have a4 : esize (r₄, r₃, r₂, r₁, ((n', x, y, a, b) : DIn)) ≤
      Y + (Y + (Y + (Y + S + 1) + 1) + 1) + 1 := by
    rw [esize_prod, esize_data]; omega
  have a5 : esize (r₀, r₄, r₃, r₂, r₁, ((n', x, y, a, b) : DIn)) ≤
      Y + (Y + (Y + (Y + (Y + S + 1) + 1) + 1) + 1) + 1 := by
    rw [esize_prod, esize_data]; omega
  have m2 := polynomial_eval_mono canonIn₂.timeBound a1
  have m3 := polynomial_eval_mono canonIn₃.timeBound a2
  have m4 := polynomial_eval_mono canonIn₄.timeBound a3
  have m5 := polynomial_eval_mono canonIn₅.timeBound a4
  have mf := polynomial_eval_mono (lstarFinal prm).timeBound a5
  omega

/-- **The output indicator accepts within `lstarBound`** whatever it accepts, on a tailored
verifier whose two programs halt within `T (|d| + 1)^k` on every input `(n, d)`. -/
theorem lstar_acceptsWithin (prm : PolyTimeFun ℕ (Unary × Unary)) {ℓ : ℕ}
    (V : TailoredVerifier ℓ) {n T k : ℕ} (hLt : V.len.TimeBoundAt n T k)
    (hPt : V.lp.TimeBoundAt n T k) {x y a b : BitStr}
    (h : (lstar prm V).Accepts n x y a b) :
    (lstar prm V).AcceptsWithin n x y a b
      (lstarBound prm T k (esize ((n, x, y, a, b) : DIn))
        (2 * esize ((n, x, y, a, b) : DIn) + 2)) := by
  obtain ⟨r, t, ht, hrun⟩ := lstarProg_halts prm V.len.closed V.lp.closed hLt hPt
    (n, x, y, a, b) rfl
  obtain ⟨t', h'⟩ := h
  obtain ⟨rfl, rfl⟩ := Eval.deterministic hrun h'
  exact ⟨t, ht, hrun⟩

end MIPRE.Tailored.AnsRed

end

/- MIPRE.Tailored.AnsRed.PcpComplete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The completeness of the PCP

The completeness half of prop:completeness_and_soundness_of_PCP_for_V_n. `induce` is the
paper's `Induce_C` (Definition defn:inducing_to_a_PCP, II:9081): from Boolean readable tables
(the cells of the two readable answers, the table `O`, the three witness blocks) and
`F₂`-valued linear tables (the cells of the two linear answers, the three copies), the
assignments are the low-degree encodings of the tables (`encTbl`, the paper's `Ind`) and the
helpers are linear certificates (`MIPRE.LowDegree.cert`) of the polynomials the checks compare
with certificate sums.

* The assignment checks hold identically, always (`assignChecks_induce`).
* The formula check holds identically when the window tables satisfy the formula the circuit
  describes (`formulaCheck_induce`): at a Boolean point where the circuit polynomial is `1`, the
  circuit accepts the clause the point's inputs hold, and a literal of it is true.
* The system check holds identically when the linear tables satisfy the system the table of `O`
  holds (`systemCheck_induce`).
* The PCP has degree `17` (`indDeg_induce`), its readable part depends only on the readable
  tables (`readable_induce`), and its linear part is `F₂`-affine in the linear tables
  (`linear_induce_add`): the encodings are linear, the system polynomial affine, and
  `g ↦ g (1 - g)` additive in characteristic `2`, all composed with the linear `cert`.

The certificate degrees are crude bounds (each factor counted separately): `17` for the formula
polynomial, `3` for the system polynomial, `2` for an assignment.
-/

namespace MIPRE.Tailored.AnsRed

open MvPolynomial LowDegree SAT

variable {F : Type*} [Field F] {L : PcpDims}

/-! ## Encoding tables -/

/-- **The low-degree encoding of a table** on `ℕ` (the paper's `Ind`): the multilinear polynomial
whose value at the binary digits of `c < 2^k` is the table's value at `c`. -/
noncomputable def encTbl (k : ℕ) (t : ℕ → F) : MvPolynomial (Fin k) F :=
  ldEnc fun y => t (cubeIndex y)

/-- The encoding of a Boolean table. -/
noncomputable def encB (k : ℕ) (t : ℕ → Bool) : MvPolynomial (Fin k) F :=
  encTbl k fun c => ofBool (t c)

/-- The encoding of an `F₂`-valued table. -/
noncomputable def encZ [CharP F 2] (k : ℕ) (f : ℕ → ZMod 2) : MvPolynomial (Fin k) F :=
  encTbl k fun c => ZMod.castHom (dvd_refl 2) F (f c)

theorem eval_pt_encTbl {k : ℕ} (t : ℕ → F) (y : Fin k → Bool) :
    eval (pt y) (encTbl k t) = t (cubeIndex y) :=
  eval_ldEnc _ y

theorem eval_bitPt_encTbl {k : ℕ} (t : ℕ → F) {c : ℕ} (hc : c < 2 ^ k) :
    eval (bitPt k c) (encTbl k t) = t c := by
  have : (bitPt k c : Fin k → F) = pt (indexCube (⟨c, hc⟩ : Fin (2 ^ k))) := rfl
  rw [this, eval_pt_encTbl, cubeIndex_indexCube]

theorem degreeOf_encTbl_le {k : ℕ} (t : ℕ → F) (i : Fin k) : (encTbl k t).degreeOf i ≤ 1 :=
  degreeOf_ldEnc_le _ i

theorem encTbl_add {k : ℕ} (t₁ t₂ : ℕ → F) :
    encTbl k (fun c => t₁ c + t₂ c) = encTbl k t₁ + encTbl k t₂ := by
  simp only [encTbl, ldEnc, map_add, add_mul, Finset.sum_add_distrib]

theorem isAssignment_encB {k : ℕ} (t : ℕ → Bool) :
    IsAssignment (encB k t : MvPolynomial (Fin k) F) := by
  intro y
  rw [encB, eval_pt_encTbl]
  cases t (cubeIndex y) <;> simp [ofBool]

theorem isAssignment_encZ [CharP F 2] {k : ℕ} (f : ℕ → ZMod 2) :
    IsAssignment (encZ k f : MvPolynomial (Fin k) F) := by
  intro y
  rw [encZ, eval_pt_encTbl]
  generalize f (cubeIndex y) = z
  fin_cases z
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

/-- The table of the encoding of a Boolean table is the table. -/
theorem res_encB {k : ℕ} (t : ℕ → Bool) {c : ℕ} (hc : c < 2 ^ k) :
    res (encB k t : MvPolynomial (Fin k) F) c = t c := by
  unfold res
  rw [encB, eval_bitPt_encTbl _ hc]
  cases t c <;> simp [ofBool]

/-- The `F₂`-table of the encoding of an `F₂`-valued table is the table. -/
theorem resZ_encZ [CharP F 2] {k : ℕ} (f : ℕ → ZMod 2) {c : ℕ} (hc : c < 2 ^ k) :
    resZ (encZ k f : MvPolynomial (Fin k) F) c = f c := by
  unfold resZ res
  rw [encZ, eval_bitPt_encTbl _ hc]
  generalize f c = z
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with rfl | rfl
  · simp [ofBool]
  · simp [ofBool]

theorem encZ_add [CharP F 2] {k : ℕ} (f₁ f₂ : ℕ → ZMod 2) :
    (encZ k (f₁ + f₂) : MvPolynomial (Fin k) F) = encZ k f₁ + encZ k f₂ := by
  simp only [encZ, Pi.add_apply, map_add]
  exact encTbl_add _ _

theorem testBit_cubeIndex {k : ℕ} (f : Fin k → Bool) {t : ℕ} (ht : t < k) :
    (cubeIndex f : ℕ).testBit t = f ⟨t, ht⟩ :=
  congrFun (indexCube_cubeIndex f) ⟨t, ht⟩

theorem pt_eq_bitPt_cubeIndex {k : ℕ} (y : Fin k → Bool) :
    (pt y : Fin k → F) = bitPt k (cubeIndex y) := by
  conv_lhs => rw [← indexCube_cubeIndex y]
  rfl

/-! ## Certificates of assignments -/

theorem degreeOf_mul_one_sub_le {k : ℕ} {g : MvPolynomial (Fin k) F}
    (hg : ∀ i, g.degreeOf i ≤ 1) (i : Fin k) : (g * (1 - g)).degreeOf i ≤ 2 := by
  have h1 := degreeOf_mul_le i g (1 - g)
  have h2 := (degreeOf_one_sub_le g i).trans (hg i)
  have h3 := hg i
  omega

/-- The certificates of an assignment: linear certificates of `g (1 - g)`. -/
noncomputable def assignCert {k : ℕ} (g : MvPolynomial (Fin k) F) :
    Fin k → MvPolynomial (Fin k) F :=
  cert k 2 (g * (1 - g))

theorem eval_certSum_eq {k d : ℕ} {f : MvPolynomial (Fin k) F} (hf : f ∈ cubeVanishing k d)
    (x : Fin k → F) : ∑ i, x i * (1 - x i) * eval x (cert k d f i) = eval x f := by
  have h := congrArg (eval x) (cert_sum hf)
  simp only [map_sum, map_mul, cubeZero, map_sub, map_one, eval_X] at h
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The assignment check of an assignment of degree at most `1` holds identically** with its
linear certificates (the Combinatorial Nullstellensatz, claim:combi_null). -/
theorem assignCheck_assignCert {k : ℕ} {g : MvPolynomial (Fin k) F} (hg : IsAssignment g)
    (hd : ∀ i, g.degreeOf i ≤ 1) (x : Fin k → F) : AssignCheck g (assignCert g) x := by
  have hmem : g * (1 - g) ∈ cubeVanishing k 2 := by
    refine mem_cubeVanishing.2 ⟨degreeOf_mul_one_sub_le hd, fun y => ?_⟩
    rw [map_mul, map_sub, map_one]
    rcases hg y with h | h <;> rw [h] <;> ring
  unfold AssignCheck assignCert
  rw [eval_certSum_eq hmem, map_mul, map_sub, map_one]

theorem assignCert_add [CharP F 2] {k : ℕ} (g₁ g₂ : MvPolynomial (Fin k) F) :
    assignCert (g₁ + g₂) = assignCert g₁ + assignCert g₂ := by
  have h2 : (2 : MvPolynomial (Fin k) F) = 0 := CharTwo.two_eq_zero
  have : (g₁ + g₂) * (1 - (g₁ + g₂)) = g₁ * (1 - g₁) + g₂ * (1 - g₂) := by
    linear_combination (-(g₁ * g₂)) * h2
  unfold assignCert
  rw [this, map_add]

/-! ## The polynomials the checks compare with certificate sums -/

/-- The formula polynomial: the circuit polynomial times the six literal factors. -/
noncomputable def formulaPoly (T : MvPolynomial (Fin L.m) F) (gA gB : MvPolynomial (Fin L.ℓ) F)
    (gO : MvPolynomial (Fin L.oW) F) (gW : Fin 3 → MvPolynomial (Fin L.r) F) :
    MvPolynomial (Fin L.m) F :=
  T * (X L.πA * rename L.vA gA - X (L.sgn 0)) * (X L.πB * rename L.vB gB - X (L.sgn 1)) *
    (X L.πC * rename L.vO gO - X (L.sgn 2)) *
    ∏ k : Fin 3, (rename (L.vW k) (gW k) - X (L.sgn (3 + k.castLE (by omega))))

/-- The system polynomial: the table `O` times the equation. -/
noncomputable def systemPoly (gO : MvPolynomial (Fin L.oW) F) (gLa gLb : MvPolynomial (Fin L.ℓ) F)
    (gL : Fin 3 → MvPolynomial (Fin L.dm) F) : MvPolynomial (Fin L.oW) F :=
  gO * (X (L.oSgn 0) * rename L.oA gLa + X (L.oSgn 1) * rename L.oB gLb +
    ∑ k : Fin 3, X (L.oSgn (2 + k.castLE (by omega))) * rename (L.oL k) (gL k) - X (L.oSgn 5))

theorem formulaCheck_iff_formulaPoly (T : MvPolynomial (Fin L.m) F) (P : Pcp L F)
    (p : Fin L.m → F) :
    FormulaCheck T P p ↔
      eval p (formulaPoly T P.gA P.gB P.gO P.gW) = ∑ X, p X * (1 - p X) * eval p (P.αR X) := by
  simp only [FormulaCheck, formulaPoly, eval_rename, map_sub, map_mul, map_prod, eval_X]

theorem systemCheck_iff_systemPoly (P : Pcp L F) (x : Fin L.oW → F) :
    SystemCheck P x ↔
      eval x (systemPoly P.gO P.gLa P.gLb P.gL) = ∑ X, x X * (1 - x X) * eval x (P.αL X) := by
  simp only [SystemCheck, systemPoly, eval_rename, map_sub, map_mul, map_add, map_sum, eval_X]

theorem degreeOf_formulaPoly_le {T : MvPolynomial (Fin L.m) F} (hT : ∀ i, T.degreeOf i ≤ 5)
    {gA gB : MvPolynomial (Fin L.ℓ) F} {gO : MvPolynomial (Fin L.oW) F}
    {gW : Fin 3 → MvPolynomial (Fin L.r) F} (hA : ∀ i, gA.degreeOf i ≤ 1)
    (hB : ∀ i, gB.degreeOf i ≤ 1) (hO : ∀ i, gO.degreeOf i ≤ 1) (hW : ∀ k i, (gW k).degreeOf i ≤ 1)
    (i : Fin L.m) : (formulaPoly T gA gB gO gW).degreeOf i ≤ 17 := by
  unfold formulaPoly
  have fA := (degreeOf_litFactor_le L.vA_injective hA L.πA (L.sgn 0) i).1
  have fB := (degreeOf_litFactor_le L.vB_injective hB L.πB (L.sgn 1) i).1
  have fO := (degreeOf_litFactor_le L.vO_injective hO L.πC (L.sgn 2) i).1
  have fW : (∏ k : Fin 3, (rename (L.vW k) (gW k) - X (L.sgn (3 + k.castLE (by omega)))) :
      MvPolynomial (Fin L.m) F).degreeOf i ≤ 3 * 2 := by
    refine (degreeOf_prod_le i _ _).trans ?_
    calc ∑ k : Fin 3, (rename (L.vW k) (gW k) -
          X (L.sgn (3 + k.castLE (by omega))) : MvPolynomial (Fin L.m) F).degreeOf i
        ≤ ∑ _k : Fin 3, 2 := Finset.sum_le_sum fun k _ =>
          (degreeOf_litFactor_le (L.vW_injective k) (hW k) L.πA _ i).2
      _ = 3 * 2 := by simp
  have m1 := degreeOf_mul_le i T (X L.πA * rename L.vA gA - X (L.sgn 0))
  have m2 := degreeOf_mul_le i (T * (X L.πA * rename L.vA gA - X (L.sgn 0)))
    (X L.πB * rename L.vB gB - X (L.sgn 1))
  have m3 := degreeOf_mul_le i (T * (X L.πA * rename L.vA gA - X (L.sgn 0)) *
    (X L.πB * rename L.vB gB - X (L.sgn 1))) (X L.πC * rename L.vO gO - X (L.sgn 2))
  refine (degreeOf_mul_le i _ _).trans ?_
  have := hT i
  omega

theorem degreeOf_systemPoly_le {gO : MvPolynomial (Fin L.oW) F}
    {gLa gLb : MvPolynomial (Fin L.ℓ) F} {gL : Fin 3 → MvPolynomial (Fin L.dm) F}
    (hO : ∀ i, gO.degreeOf i ≤ 1) (hLa : ∀ i, gLa.degreeOf i ≤ 1) (hLb : ∀ i, gLb.degreeOf i ≤ 1)
    (hL : ∀ k i, (gL k).degreeOf i ≤ 1) (i : Fin L.oW) :
    (systemPoly gO gLa gLb gL).degreeOf i ≤ 3 := by
  unfold systemPoly
  refine (degreeOf_mul_le i _ _).trans ?_
  have hO' := hO i
  have hlin : (X (L.oSgn 0) * rename L.oA gLa + X (L.oSgn 1) * rename L.oB gLb +
      ∑ k : Fin 3, X (L.oSgn (2 + k.castLE (by omega))) * rename (L.oL k) (gL k) -
      X (L.oSgn 5) : MvPolynomial (Fin L.oW) F).degreeOf i ≤ 2 := by
    refine (degreeOf_sub_le i _ _).trans (max_le ?_ ((degreeOf_X_le _ i).trans (by omega)))
    refine (degreeOf_add_le i _ _).trans (max_le ((degreeOf_add_le i _ _).trans
      (max_le ?_ ?_)) ?_)
    · refine (degreeOf_mul_le i _ _).trans ?_
      have := degreeOf_X_le (F := F) (L.oSgn 0) i
      have := degreeOf_rename_le_of_injective L.oA_injective hLa i
      omega
    · refine (degreeOf_mul_le i _ _).trans ?_
      have := degreeOf_X_le (F := F) (L.oSgn 1) i
      have := degreeOf_rename_le_of_injective L.oB_injective hLb i
      omega
    · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (degreeOf_mul_le i _ _).trans ?_
      have := degreeOf_X_le (F := F) (L.oSgn (2 + k.castLE (by omega))) i
      have := degreeOf_rename_le_of_injective (L.oL_injective k) (hL k) i
      omega
  omega

/-! ## The clause a Boolean point holds -/

section clause

theorem lt_m_of_lt_nIn {w : ℕ} (h : w < L.nIn) : w < L.m := lt_of_lt_of_le h L.nIn_le_m

variable (L) in
/-- The clause whose input the Boolean point `y` holds on its input wires. -/
def clauseOf (y : Fin L.m → Bool) : PcpClause L where
  l₁ := ⟨cubeIndex fun t : Fin (L.ℓ + 1) =>
    y ⟨t, lt_m_of_lt_nIn (by have := t.2; rw [nIn_eq]; omega)⟩, y (L.sgn 0)⟩
  l₂ := ⟨cubeIndex fun t : Fin (L.ℓ + 1) =>
    y ⟨L.ℓ + 1 + t, lt_m_of_lt_nIn (by have := t.2; rw [nIn_eq]; omega)⟩, y (L.sgn 1)⟩
  l₃ := ⟨cubeIndex fun t : Fin (L.oW + 1) =>
    y ⟨L.ℓ + 1 + (L.ℓ + 1) + t, lt_m_of_lt_nIn (by have := t.2; rw [nIn_eq]; omega)⟩, y (L.sgn 2)⟩
  l₄ := ⟨cubeIndex fun t : Fin L.r => y (L.vW 0 t), y (L.sgn 3)⟩
  l₅ := ⟨cubeIndex fun t : Fin L.r => y (L.vW 1 t), y (L.sgn 4)⟩
  l₆ := ⟨cubeIndex fun t : Fin L.r => y (L.vW 2 t), y (L.sgn 5)⟩

/-- **A Boolean point holds the input of the clause read off its input wires.** -/
theorem inputsAt_clauseOf (y : Fin L.m → Bool) : InputsAt y (clauseOf L y) := by
  intro w hw
  rw [nIn_eq] at hw
  by_cases h1 : (w : ℕ) < L.ℓ + 1
  · rw [getD_clauseInput6_one _ h1]
    simp only [clauseOf]
    rw [testBit_cubeIndex _ h1]
  by_cases h2 : (w : ℕ) < L.ℓ + 1 + (L.ℓ + 1)
  · rw [getD_clauseInput6_two _ (t := w - (L.ℓ + 1)) (by omega) (by omega)]
    simp only [clauseOf]
    rw [testBit_cubeIndex _ (by omega)]
    exact congrArg y (Fin.ext (by simp only; omega))
  by_cases h3 : (w : ℕ) < L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1)
  · rw [getD_clauseInput6_three _ (t := w - (L.ℓ + 1 + (L.ℓ + 1))) (by omega) (by omega)]
    simp only [clauseOf]
    rw [testBit_cubeIndex _ (by omega)]
    exact congrArg y (Fin.ext (by simp only; omega))
  by_cases h4 : (w : ℕ) < L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r
  · rw [getD_clauseInput6_four _ (t := w - (L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1))) (by omega)
      (by omega)]
    simp only [clauseOf]
    rw [testBit_cubeIndex _ (by omega)]
    exact congrArg y (Fin.ext (by simp only [PcpDims.val_vW]; simp; omega))
  by_cases h5 : (w : ℕ) < L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r + L.r
  · rw [getD_clauseInput6_five _ (t := w - (L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r)) (by omega)
      (by omega)]
    simp only [clauseOf]
    rw [testBit_cubeIndex _ (by omega)]
    exact congrArg y (Fin.ext (by simp only [PcpDims.val_vW]; simp; omega))
  by_cases h6 : (w : ℕ) < L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r + L.r + L.r
  · rw [getD_clauseInput6_six _
      (t := w - (L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r + L.r)) (by omega) (by omega)]
    simp only [clauseOf]
    rw [testBit_cubeIndex _ (by omega)]
    exact congrArg y (Fin.ext (by simp only [PcpDims.val_vW]; simp; omega))
  obtain ⟨k, hk, hwk⟩ : ∃ k, k < 6 ∧
      (w : ℕ) = L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r + L.r + L.r + k :=
    ⟨w - (L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + L.r + L.r + L.r), by omega, by omega⟩
  rw [getD_clauseInput6_sgn _ hwk]
  have hw' : w = L.sgn ⟨k, hk⟩ := Fin.ext (by rw [PcpDims.val_sgn]; simp only; omega)
  rw [hw']
  interval_cases k <;> rfl

end clause

/-! ## The honest PCP -/

/-- The readable tables of the honest PCP: the cells of the two readable answers, the table `O`
and the three witness blocks. -/
structure RTables where
  tA : ℕ → Bool
  tB : ℕ → Bool
  tO : ℕ → Bool
  tW : Fin 3 → ℕ → Bool

/-- The linear tables of the honest PCP, valued in `F₂`: the cells of the two linear answers and
the three copies. -/
structure LTables where
  fLa : ℕ → ZMod 2
  fLb : ℕ → ZMod 2
  fL : Fin 3 → ℕ → ZMod 2

instance : Add LTables := ⟨fun a b => ⟨a.fLa + b.fLa, a.fLb + b.fLb, a.fL + b.fL⟩⟩

instance : Zero LTables := ⟨⟨0, 0, 0⟩⟩

/-- The window table of a table of cells: the tape encoding, `π · t(cell)` at the index of
parity `π`. -/
def winOf (t : ℕ → Bool) (j : ℕ) : Bool := j.testBit 0 && t (j / 2)

/-- The table of a string of `2^k` bits. -/
def tblStr (k : ℕ) (t : ℕ → Bool) : Cost.BitStr := List.ofFn fun c : Fin (2 ^ k) => t c

variable [CharP F 2]

variable (L) in
/-- **The honest PCP** (`Induce_C`, Definition defn:inducing_to_a_PCP) of the circuit polynomial
`T`: the encodings of the tables, and linear certificates of the formula polynomial, of the
system polynomial and of the assignments. -/
noncomputable def induce (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt : LTables) : Pcp L F where
  gA := encB L.ℓ R.tA
  gB := encB L.ℓ R.tB
  gO := encB L.oW R.tO
  gW k := encB L.r (R.tW k)
  gLa := encZ L.ℓ Lt.fLa
  gLb := encZ L.ℓ Lt.fLb
  gL k := encZ L.dm (Lt.fL k)
  αR := cert L.m 17 (formulaPoly T (encB L.ℓ R.tA) (encB L.ℓ R.tB) (encB L.oW R.tO)
    fun k => encB L.r (R.tW k))
  αL := cert L.oW 3 (systemPoly (encB L.oW R.tO) (encZ L.ℓ Lt.fLa) (encZ L.ℓ Lt.fLb)
    fun k => encZ L.dm (Lt.fL k))
  βA := assignCert (encB L.ℓ R.tA)
  βB := assignCert (encB L.ℓ R.tB)
  βO := assignCert (encB L.oW R.tO)
  βW k := assignCert (encB L.r (R.tW k))
  βLa := assignCert (encZ L.ℓ Lt.fLa)
  βLb := assignCert (encZ L.ℓ Lt.fLb)
  βL k := assignCert (encZ L.dm (Lt.fL k))

section proj

variable (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt : LTables)

@[simp] theorem induce_gA : (induce L T R Lt).gA = encB L.ℓ R.tA := rfl
@[simp] theorem induce_gB : (induce L T R Lt).gB = encB L.ℓ R.tB := rfl
@[simp] theorem induce_gO : (induce L T R Lt).gO = encB L.oW R.tO := rfl
@[simp] theorem induce_gW : (induce L T R Lt).gW = fun k => encB L.r (R.tW k) := rfl
@[simp] theorem induce_gLa : (induce L T R Lt).gLa = encZ L.ℓ Lt.fLa := rfl
@[simp] theorem induce_gLb : (induce L T R Lt).gLb = encZ L.ℓ Lt.fLb := rfl
@[simp] theorem induce_gL : (induce L T R Lt).gL = fun k => encZ L.dm (Lt.fL k) := rfl
@[simp] theorem induce_αR : (induce L T R Lt).αR = cert L.m 17 (formulaPoly T (encB L.ℓ R.tA)
    (encB L.ℓ R.tB) (encB L.oW R.tO) fun k => encB L.r (R.tW k)) := rfl
@[simp] theorem induce_αL : (induce L T R Lt).αL = cert L.oW 3 (systemPoly (encB L.oW R.tO)
    (encZ L.ℓ Lt.fLa) (encZ L.ℓ Lt.fLb) fun k => encZ L.dm (Lt.fL k)) := rfl
@[simp] theorem induce_βA : (induce L T R Lt).βA = assignCert (encB L.ℓ R.tA) := rfl
@[simp] theorem induce_βB : (induce L T R Lt).βB = assignCert (encB L.ℓ R.tB) := rfl
@[simp] theorem induce_βO : (induce L T R Lt).βO = assignCert (encB L.oW R.tO) := rfl
@[simp] theorem induce_βW :
    (induce L T R Lt).βW = fun k => assignCert (encB L.r (R.tW k)) := rfl
@[simp] theorem induce_βLa : (induce L T R Lt).βLa = assignCert (encZ L.ℓ Lt.fLa) := rfl
@[simp] theorem induce_βLb : (induce L T R Lt).βLb = assignCert (encZ L.ℓ Lt.fLb) := rfl
@[simp] theorem induce_βL :
    (induce L T R Lt).βL = fun k => assignCert (encZ L.dm (Lt.fL k)) := rfl

end proj

omit [CharP F 2] in
theorem degreeOf_encB_le {k : ℕ} (t : ℕ → Bool) (i : Fin k) :
    (encB k t : MvPolynomial (Fin k) F).degreeOf i ≤ 17 :=
  (degreeOf_encTbl_le _ i).trans (by norm_num)

theorem degreeOf_encZ_le {k : ℕ} (f : ℕ → ZMod 2) (i : Fin k) :
    (encZ k f : MvPolynomial (Fin k) F).degreeOf i ≤ 17 :=
  (degreeOf_encTbl_le _ i).trans (by norm_num)

omit [CharP F 2] in
theorem degreeOf_assignCert_le {k : ℕ} (g : MvPolynomial (Fin k) F) (j i : Fin k) :
    (assignCert g j).degreeOf i ≤ 17 :=
  (degreeOf_cert_le _ j i).trans (by norm_num)

/-- **The honest PCP has degree `17`.** -/
theorem indDeg_induce (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt : LTables) :
    (induce L T R Lt).IndDeg 17 := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun k i => ?_, fun i => ?_, fun i => ?_,
    fun k i => ?_, fun j i => ?_, fun j i => ?_, fun j i => ?_, fun j i => ?_, fun j i => ?_,
    fun k j i => ?_, fun j i => ?_, fun j i => ?_, fun k j i => ?_⟩
  · rw [induce_gA]; exact degreeOf_encB_le _ i
  · rw [induce_gB]; exact degreeOf_encB_le _ i
  · rw [induce_gO]; exact degreeOf_encB_le _ i
  · simp only [induce_gW]; exact degreeOf_encB_le _ i
  · rw [induce_gLa]; exact degreeOf_encZ_le _ i
  · rw [induce_gLb]; exact degreeOf_encZ_le _ i
  · simp only [induce_gL]; exact degreeOf_encZ_le _ i
  · rw [induce_αR]; exact degreeOf_cert_le _ j i
  · rw [induce_αL]; exact (degreeOf_cert_le _ j i).trans (by norm_num)
  · rw [induce_βA]; exact degreeOf_assignCert_le _ j i
  · rw [induce_βB]; exact degreeOf_assignCert_le _ j i
  · rw [induce_βO]; exact degreeOf_assignCert_le _ j i
  · simp only [induce_βW]; exact degreeOf_assignCert_le _ j i
  · rw [induce_βLa]; exact degreeOf_assignCert_le _ j i
  · rw [induce_βLb]; exact degreeOf_assignCert_le _ j i
  · simp only [induce_βL]; exact degreeOf_assignCert_le _ j i

/-- **The assignment checks of the honest PCP hold identically**, whatever the tables
(eq:PCP_condition_1, eq:PCP_condition_2). -/
theorem assignChecks_induce (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt : LTables) :
    (∀ x, AssignCheck (induce L T R Lt).gA (induce L T R Lt).βA x) ∧
      (∀ x, AssignCheck (induce L T R Lt).gB (induce L T R Lt).βB x) ∧
      (∀ x, AssignCheck (induce L T R Lt).gO (induce L T R Lt).βO x) ∧
      (∀ k x, AssignCheck ((induce L T R Lt).gW k) ((induce L T R Lt).βW k) x) ∧
      (∀ x, AssignCheck (induce L T R Lt).gLa (induce L T R Lt).βLa x) ∧
      (∀ x, AssignCheck (induce L T R Lt).gLb (induce L T R Lt).βLb x) ∧
      ∀ k x, AssignCheck ((induce L T R Lt).gL k) ((induce L T R Lt).βL k) x := by
  simp only [induce_gA, induce_gB, induce_gO, induce_gW, induce_gLa, induce_gLb, induce_gL,
    induce_βA, induce_βB, induce_βO, induce_βW, induce_βLa, induce_βLb, induce_βL]
  exact ⟨assignCheck_assignCert (isAssignment_encB _) (degreeOf_encTbl_le _),
    assignCheck_assignCert (isAssignment_encB _) (degreeOf_encTbl_le _),
    assignCheck_assignCert (isAssignment_encB _) (degreeOf_encTbl_le _),
    fun _ => assignCheck_assignCert (isAssignment_encB _) (degreeOf_encTbl_le _),
    assignCheck_assignCert (isAssignment_encZ _) (degreeOf_encTbl_le _),
    assignCheck_assignCert (isAssignment_encZ _) (degreeOf_encTbl_le _),
    fun _ => assignCheck_assignCert (isAssignment_encZ _) (degreeOf_encTbl_le _)⟩

/-! ## The formula and the system checks -/

/-- **The formula polynomial vanishes on the Boolean cube** when the window tables satisfy the
formula the circuit describes: where the circuit polynomial is `1`, the circuit accepts the clause
the point holds on its input wires, and the factor of a true literal of it vanishes. -/
theorem eval_formulaPoly_eq_zero {Cc : Circuit} (hWF : Cc.WellFormed) (hin : Cc.inputs = L.nIn)
    (hm : Cc.inputs + Cc.size = L.m) (R : RTables)
    (hsat : (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => winOf R.tA j)
      (fun j => winOf R.tB j) (fun j => winOf R.tO j) (fun j => R.tW 0 j)
      (fun j => R.tW 1 j) (fun j => R.tW 2 j)) (y : Fin L.m → Bool) :
    eval (pt y : Fin L.m → F) (formulaPoly (rename (Fin.cast hm) Cc.finiteArith)
      (encB L.ℓ R.tA) (encB L.ℓ R.tB) (encB L.oW R.tO) fun k => encB L.r (R.tW k)) = 0 := by
  let z : Fin (Cc.inputs + Cc.size) → Bool := fun i => y (Fin.cast hm i)
  have hTz : eval (pt y : Fin L.m → F) (rename (Fin.cast hm) Cc.finiteArith) =
      eval (fun i => (ofBool (z i) : F)) Cc.finiteArith := by
    rw [eval_rename]; rfl
  unfold formulaPoly
  simp only [map_mul]
  rcases Circuit.eval_finiteArith_bool (F := F) Cc hWF z with h0 | h1
  · rw [hTz, h0]; ring
  have hacc : Cc.eval (Cc.inputPart z) = true :=
    (Circuit.eval_iff_exists_finiteArith (F := F) Cc hWF _).2
      ⟨z, fun i => by simp only [Circuit.inputPart, dif_pos i.2], h1⟩
  have hy : InputsAt y (clauseOf L y) := inputsAt_clauseOf y
  have hc : clauseOf L y ∈ Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r := by
    show Cc.evalBits _ = true
    unfold Circuit.evalBits
    rw [Cc.eval_congr hWF.inputsLt _ (Cc.inputPart z) fun i hi => ?_]
    · exact hacc
    · refine (hy ⟨i, by omega⟩ (by simp only; omega)).symm.trans ?_
      simp only [Circuit.inputPart, dif_pos hi]
      exact congrArg y (Fin.ext rfl)
  have hlit := hsat _ hc
  simp only [Clause6.eval, Bool.or_eq_true, lit_eval_eq_true_iff] at hlit
  set c := clauseOf L y
  have hcell : ∀ {k : ℕ} (j : Fin (2 ^ (k + 1))), (j : ℕ) / 2 < 2 ^ k := fun j =>
    (Nat.div_lt_iff_lt_mul two_pos).2 (lt_of_lt_of_eq j.2 (pow_succ _ _))
  have fac : ∀ {a b : Bool}, a = b → (ofBool a : F) - ofBool b = 0 := fun h => by
    rw [h, sub_self]
  rcases hlit with ((((hA | hB) | hC) | h₄) | h₅) | h₆
  · have h : eval (pt y : Fin L.m → F)
        (X L.πA * rename L.vA (encB L.ℓ R.tA) - X (L.sgn 0)) = 0 := by
      rw [map_sub, map_mul, eval_X, eval_X, eval_rename, pt_πA hy, pt_comp_vA hy, pt_sgn hy, encB,
        eval_bitPt_encTbl _ (hcell c.l₁.var), ofBool_mul_ofBool]
      exact fac hA
    rw [h]; ring
  · have h : eval (pt y : Fin L.m → F)
        (X L.πB * rename L.vB (encB L.ℓ R.tB) - X (L.sgn 1)) = 0 := by
      rw [map_sub, map_mul, eval_X, eval_X, eval_rename, pt_πB hy, pt_comp_vB hy, pt_sgn hy, encB,
        eval_bitPt_encTbl _ (hcell c.l₂.var), ofBool_mul_ofBool]
      exact fac hB
    rw [h]; ring
  · have h : eval (pt y : Fin L.m → F)
        (X L.πC * rename L.vO (encB L.oW R.tO) - X (L.sgn 2)) = 0 := by
      rw [map_sub, map_mul, eval_X, eval_X, eval_rename, pt_πC hy, pt_comp_vO hy, pt_sgn hy, encB,
        eval_bitPt_encTbl _ (hcell c.l₃.var), ofBool_mul_ofBool]
      exact fac hC
    rw [h]; ring
  all_goals
    rw [map_prod]
    apply mul_eq_zero_of_right
  · refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
    rw [map_sub, eval_X, eval_rename, pt_comp_vW hy, pt_sgn hy, encB,
      eval_bitPt_encTbl (c := wVar c 0) _ c.l₄.var.2]
    exact fac h₄
  · refine Finset.prod_eq_zero (Finset.mem_univ 1) ?_
    rw [map_sub, eval_X, eval_rename, pt_comp_vW hy, pt_sgn hy, encB,
      eval_bitPt_encTbl (c := wVar c 1) _ c.l₅.var.2]
    exact fac h₅
  · refine Finset.prod_eq_zero (Finset.mem_univ 2) ?_
    rw [map_sub, eval_X, eval_rename, pt_comp_vW hy, pt_sgn hy, encB,
      eval_bitPt_encTbl (c := wVar c 2) _ c.l₆.var.2]
    exact fac h₆

/-- **The formula check of the honest PCP holds identically** when the window tables satisfy the
formula the circuit describes (eq:Tseitin_satisfiable_induced): the formula polynomial, of
individual degree at most `17` and zero on the cube, is the sum of its linear certificates. -/
theorem formulaCheck_induce {Cc : Circuit} (hWF : Cc.WellFormed) (hin : Cc.inputs = L.nIn)
    (hm : Cc.inputs + Cc.size = L.m) (R : RTables) (Lt : LTables)
    (hsat : (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => winOf R.tA j)
      (fun j => winOf R.tB j) (fun j => winOf R.tO j) (fun j => R.tW 0 j)
      (fun j => R.tW 1 j) (fun j => R.tW 2 j)) (p : Fin L.m → F) :
    FormulaCheck (rename (Fin.cast hm) Cc.finiteArith)
      (induce L (rename (Fin.cast hm) Cc.finiteArith) R Lt) p := by
  have hT : ∀ i, (rename (Fin.cast hm) (Cc.finiteArith (F := F))).degreeOf i ≤ 5 :=
    degreeOf_rename_le_of_injective (Fin.cast_injective hm)
      (Circuit.degreeOf_finiteArith_le Cc hWF)
  have hmem : formulaPoly (rename (Fin.cast hm) Cc.finiteArith) (encB L.ℓ R.tA) (encB L.ℓ R.tB)
      (encB L.oW R.tO) (fun k => encB L.r (R.tW k)) ∈ cubeVanishing (F := F) L.m 17 :=
    mem_cubeVanishing.2 ⟨degreeOf_formulaPoly_le hT (degreeOf_encTbl_le _)
      (degreeOf_encTbl_le _) (degreeOf_encTbl_le _) (fun _ => degreeOf_encTbl_le _),
      eval_formulaPoly_eq_zero hWF hin hm R hsat⟩
  rw [formulaCheck_iff_formulaPoly, induce_gA, induce_gB, induce_gO, induce_gW, induce_αR]
  exact (eval_certSum_eq hmem p).symm

/-- **The system polynomial vanishes on the Boolean cube** when the linear tables satisfy the
system the table of `O` holds: where `O` is `1`, the equation holds in `F₂`, hence in `F`. -/
theorem eval_systemPoly_eq_zero (R : RTables) (Lt : LTables)
    (htab : TableSat (2 ^ L.ℓ) (2 ^ L.dm) (tblStr L.oW R.tO) Lt.fLa Lt.fLb (Lt.fL 0) (Lt.fL 1)
      (Lt.fL 2)) (x : Fin L.oW → Bool) :
    eval (pt x : Fin L.oW → F) (systemPoly (encB L.oW R.tO) (encZ L.ℓ Lt.fLa) (encZ L.ℓ Lt.fLb)
      fun k => encZ L.dm (Lt.fL k)) = 0 := by
  have hu : (cubeIndex x : ℕ) < 2 ^ L.oW := (cubeIndex x).2
  rw [pt_eq_bitPt_cubeIndex]
  generalize (cubeIndex x : ℕ) = u at hu
  have hN : 0 < 2 ^ L.ℓ := Nat.two_pow_pos _
  have hD : 0 < 2 ^ L.dm := Nat.two_pow_pos _
  unfold systemPoly
  simp only [map_mul, map_sub, map_add, eval_X, eval_rename, Fin.sum_univ_three]
  rw [encB, eval_bitPt_encTbl _ hu]
  cases hO : R.tO u
  · simp [ofBool]
  have heq := htab u (by rw [tableSize_eq_oW]; exact hu) (by
    rw [List.getD_eq_getElem?_getD, tblStr, List.getElem?_ofFn]
    simp [hu, hO])
  rw [bitPt_comp_oA, bitPt_comp_oB, bitPt_comp_oL₀, bitPt_comp_oL₁, bitPt_comp_oL₂,
    bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, bitPt_oSgn, encZ, encZ, encZ,
    encZ, encZ, eval_bitPt_encTbl (c := idxA (2 ^ L.ℓ) u) _ (Nat.mod_lt _ hN),
    eval_bitPt_encTbl (c := idxB (2 ^ L.ℓ) u) _ (Nat.mod_lt _ hN),
    eval_bitPt_encTbl (c := idx₁ (2 ^ L.ℓ) (2 ^ L.dm) u) _ (Nat.mod_lt _ hD),
    eval_bitPt_encTbl (c := idx₂ (2 ^ L.ℓ) (2 ^ L.dm) u) _ (Nat.mod_lt _ hD),
    eval_bitPt_encTbl (c := idx₃ (2 ^ L.ℓ) (2 ^ L.dm) u) _ (Nat.mod_lt _ hD)]
  have h := congrArg (ZMod.castHom (dvd_refl 2) F) heq
  simp only [sgn, map_add, map_mul, castHom_ofBool] at h
  have h5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  have h30 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h31 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h32 : ((2 : Fin 3) : ℕ) = 2 := rfl
  simp only [val_two_add_castLE, h5, h30, h31, h32, Fin.val_zero, Fin.val_one, ofBool, ite_true,
    one_mul] at h ⊢
  unfold idxA idxB idx₁ idx₂ idx₃ at h ⊢
  linear_combination h

/-- **The system check of the honest PCP holds identically** when the linear tables satisfy the
system the table of `O` holds (eq:induced_system_is_satisfied). -/
theorem systemCheck_induce (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt : LTables)
    (htab : TableSat (2 ^ L.ℓ) (2 ^ L.dm) (tblStr L.oW R.tO) Lt.fLa Lt.fLb (Lt.fL 0) (Lt.fL 1)
      (Lt.fL 2)) (x : Fin L.oW → F) : SystemCheck (induce L T R Lt) x := by
  have hmem : systemPoly (encB L.oW R.tO) (encZ L.ℓ Lt.fLa) (encZ L.ℓ Lt.fLb)
      (fun k => encZ L.dm (Lt.fL k)) ∈ cubeVanishing (F := F) L.oW 3 :=
    mem_cubeVanishing.2 ⟨degreeOf_systemPoly_le (degreeOf_encTbl_le _) (degreeOf_encTbl_le _)
      (degreeOf_encTbl_le _) (fun _ => degreeOf_encTbl_le _), eval_systemPoly_eq_zero R Lt htab⟩
  rw [systemCheck_iff_systemPoly, induce_gO, induce_gLa, induce_gLb, induce_gL, induce_αL]
  exact (eval_certSum_eq hmem x).symm

/-- **The completeness of the PCP** (prop:completeness_and_soundness_of_PCP_for_V_n): when the
window tables satisfy the formula the circuit describes and the linear tables satisfy the system
the table of `O` holds, the honest PCP satisfies the thirteen checks identically. -/
theorem identities_induce {Cc : Circuit} (hWF : Cc.WellFormed) (hin : Cc.inputs = L.nIn)
    (hm : Cc.inputs + Cc.size = L.m) (R : RTables) (Lt : LTables)
    (hsat : (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => winOf R.tA j)
      (fun j => winOf R.tB j) (fun j => winOf R.tO j) (fun j => R.tW 0 j)
      (fun j => R.tW 1 j) (fun j => R.tW 2 j))
    (htab : TableSat (2 ^ L.ℓ) (2 ^ L.dm) (tblStr L.oW R.tO) Lt.fLa Lt.fLb (Lt.fL 0) (Lt.fL 1)
      (Lt.fL 2)) :
    (induce L (rename (Fin.cast hm) (Cc.finiteArith (F := F))) R Lt).Identities
      (rename (Fin.cast hm) Cc.finiteArith) :=
  let ⟨h3, h4, h5, h6, h7, h8, h9⟩ :=
    assignChecks_induce (F := F) (rename (Fin.cast hm) Cc.finiteArith) R Lt
  ⟨formulaCheck_induce hWF hin hm R Lt hsat, systemCheck_induce _ R Lt htab, h3, h4, h5, h6, h7,
    h8, h9⟩

/-! ## The readable and the linear parts -/

/-- The readable part of a PCP: the readable assignments and their helpers. -/
def Pcp.readable (P : Pcp L F) :=
  (P.gA, P.gB, P.gO, P.gW, P.αR, P.βA, P.βB, P.βO, P.βW)

set_option maxHeartbeats 800000 in
/-- **The readable part of the honest PCP depends only on the readable tables.** -/
theorem readable_induce (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt Lt' : LTables) :
    (induce L T R Lt).readable = (induce L T R Lt').readable := rfl

theorem encZ_zero {k : ℕ} : (encZ k (0 : ℕ → ZMod 2) : MvPolynomial (Fin k) F) = 0 := by
  simp [encZ, encTbl, ldEnc]

omit [CharP F 2] in
theorem systemPoly_add (gO : MvPolynomial (Fin L.oW) F) (a₁ a₂ b₁ b₂ : MvPolynomial (Fin L.ℓ) F)
    (l₁ l₂ : Fin 3 → MvPolynomial (Fin L.dm) F) :
    systemPoly gO (a₁ + a₂) (b₁ + b₂) (fun k => l₁ k + l₂ k) + systemPoly gO 0 0 (fun _ => 0) =
      systemPoly gO a₁ b₁ l₁ + systemPoly gO a₂ b₂ l₂ := by
  unfold systemPoly
  simp only [map_add, map_zero, Fin.sum_univ_three]
  ring

/-- **The linear part of the honest PCP is `F₂`-affine in the linear tables**: the encodings and
the certificates of the linear assignments are additive (`g ↦ g (1 - g)` is additive in
characteristic `2`), and the certificates of the system polynomial are affine. -/
theorem linear_induce_add (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt₁ Lt₂ : LTables) :
    (induce L T R (Lt₁ + Lt₂)).gLa = (induce L T R Lt₁).gLa + (induce L T R Lt₂).gLa ∧
      (induce L T R (Lt₁ + Lt₂)).gLb = (induce L T R Lt₁).gLb + (induce L T R Lt₂).gLb ∧
      (∀ k, (induce L T R (Lt₁ + Lt₂)).gL k = (induce L T R Lt₁).gL k + (induce L T R Lt₂).gL k) ∧
      (∀ X, (induce L T R (Lt₁ + Lt₂)).αL X + (induce L T R 0).αL X =
        (induce L T R Lt₁).αL X + (induce L T R Lt₂).αL X) ∧
      (∀ X, (induce L T R (Lt₁ + Lt₂)).βLa X =
        (induce L T R Lt₁).βLa X + (induce L T R Lt₂).βLa X) ∧
      (∀ X, (induce L T R (Lt₁ + Lt₂)).βLb X =
        (induce L T R Lt₁).βLb X + (induce L T R Lt₂).βLb X) ∧
      ∀ k X, (induce L T R (Lt₁ + Lt₂)).βL k X =
        (induce L T R Lt₁).βL k X + (induce L T R Lt₂).βL k X := by
  have hLa : (encZ L.ℓ (Lt₁ + Lt₂).fLa : MvPolynomial (Fin L.ℓ) F) =
      encZ L.ℓ Lt₁.fLa + encZ L.ℓ Lt₂.fLa := encZ_add _ _
  have hLb : (encZ L.ℓ (Lt₁ + Lt₂).fLb : MvPolynomial (Fin L.ℓ) F) =
      encZ L.ℓ Lt₁.fLb + encZ L.ℓ Lt₂.fLb := encZ_add _ _
  have hL : ∀ k, (encZ L.dm ((Lt₁ + Lt₂).fL k) : MvPolynomial (Fin L.dm) F) =
      encZ L.dm (Lt₁.fL k) + encZ L.dm (Lt₂.fL k) := fun k => encZ_add _ _
  have h0a : (encZ L.ℓ (0 : LTables).fLa : MvPolynomial (Fin L.ℓ) F) = 0 := encZ_zero
  have h0b : (encZ L.ℓ (0 : LTables).fLb : MvPolynomial (Fin L.ℓ) F) = 0 := encZ_zero
  have h0 : ∀ k, (encZ L.dm ((0 : LTables).fL k) : MvPolynomial (Fin L.dm) F) = 0 :=
    fun _ => encZ_zero
  simp only [induce_gLa, induce_gLb, induce_gL, induce_αL, induce_βLa, induce_βLb, induce_βL]
  refine ⟨hLa, hLb, hL, fun X => ?_, fun X => ?_, fun X => ?_, fun k X => ?_⟩
  · rw [hLa, hLb, h0a, h0b, show (fun k => (encZ L.dm ((Lt₁ + Lt₂).fL k) :
      MvPolynomial (Fin L.dm) F)) = fun k => encZ L.dm (Lt₁.fL k) + encZ L.dm (Lt₂.fL k) from
      funext hL, show (fun k => (encZ L.dm ((0 : LTables).fL k) : MvPolynomial (Fin L.dm) F)) =
      fun _ => 0 from funext h0, ← Pi.add_apply, ← map_add, systemPoly_add, map_add,
      Pi.add_apply]
  · rw [hLa, assignCert_add, Pi.add_apply]
  · rw [hLb, assignCert_add, Pi.add_apply]
  · rw [hL, assignCert_add, Pi.add_apply]

end MIPRE.Tailored.AnsRed

end


