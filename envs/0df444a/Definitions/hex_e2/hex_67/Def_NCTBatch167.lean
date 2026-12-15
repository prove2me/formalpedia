-- Prove2me | Definitions.hex_e2.hex_67.Def_NCTBatch167
-- name    : NCTBatch167
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:39:20.234812+00:00
-- url     : https://prove2.me/theorems/e267bb0d-055e-5c26-a47c-4cacb27666a3
-- title:
--   An honest polynomial proof of an accepted answer
-- statement:
--   An accepted answer supplies a proof in the polynomial layout of the verifier. The placement of its slots in the codewords identifies the local queries that read each part of the proof.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/AnsRed/HonestPair.lean
--   Companion modules in the same revision include MIPRE.Tailored.AnsRed.PcpHonest, MIPRE.Tailored.AnsRed.SlotIndex, MIPRE.Tailored.AnsRed.IndicatorConst.

import Definitions.hex_de.hex_d8.Def_NCTBatch148
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_d5.hex_51.Def_NCTSof14

/- MIPRE.Tailored.AnsRed.PcpHonest -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The honest PCP of accepted answers

The completeness clause of cor:functional_viewpoint_final: the map `PCP_{xy}` from answers
`a^R, a^L, b^R, b^L` at a pair of questions `(x, y)` of the `n`-th game of a tailored verifier
to a PCP, for a circuit that describes the output indicator `L*` of the verifier through the
windows of `lem:ar-window-describer`.

* The readable tables (`honestR`): the readable answers padded with zeros to `2^ℓ` bits, the
  table `O` of the decoupled system (`lsTable`), and witnesses of the described formula for
  their windows (`honestW`, chosen once from the readable data). They depend only on `a^R, b^R`.
* The linear tables (`honestL`): `Extend` of the linear answers (`tbl`, `ext`), `F₂`-linear in
  `a^L, b^L` with coefficients read from `a^R, b^R`.
* `identities_honest`: when the game accepts the answers, the honest PCP of these tables
  satisfies the thirteen checks identically. `L*` accepts the padded strings
  (claim:properties_of_L*, item 1), so the circuit's formula is satisfied by their windows
  (`lem:ar-window-describer`), and the linear tables satisfy the system the table holds
  (claim:properties_of_L*, item 2).
-/

namespace MIPRE.Tailored.AnsRed

open MvPolynomial LowDegree SAT Cost

variable {F : Type*} [Field F] {L : PcpDims}

/-! ## Windows of strings -/

/-- The window table read off a string at a cell offset is the string's tape encoding there. -/
theorem winOf_getD (s : BitStr) (o : ℕ) {j : ℕ} (hj : o + j / 2 < s.length) :
    winOf (fun c => s.getD (o + c) false) j = tapeBits s (2 * o + j) := by
  unfold winOf tapeBits
  dsimp only
  rw [show (2 * o + j) / 2 = o + j / 2 by omega, show (2 * o + j) % 2 = j % 2 by omega,
    Nat.testBit_zero, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [if_pos (show j % 2 = 0 from h)]
    simp [h, cellBits]
    cases s[o + j / 2] <;> rfl
  · rw [if_neg (show ¬ j % 2 = 0 by omega)]
    simp only [h, decide_true, Bool.true_and]
    cases s[o + j / 2] <;> rfl

theorem winOf_getD_zero (s : BitStr) {j : ℕ} (hj : j / 2 < s.length) :
    winOf (fun c => s.getD c false) j = tapeBits s j := by
  have := winOf_getD s 0 (j := j) (by omega)
  simpa using this

/-! ## The honest tables -/

variable (prm : PolyTimeFun ℕ (Unary × Unary)) {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ)

variable (L) in
/-- The first string `L*` reads on honest answers (claim:properties_of_L*, item 1): the readable
answer padded with zeros to `2^ℓ` bits, then the table of the decoupled system. -/
noncomputable def honestA (xq yq : V.Questions n) (aR bR : BitStr) : BitStr :=
  aR ++ List.replicate (2 ^ L.ℓ - (V.tgame n).lenR xq) false ++
    lsTable (2 ^ L.ℓ) (2 ^ L.dm) ((V.tgame n).lenR xq) ((V.tgame n).lenL xq)
      ((V.tgame n).lenR yq) ((V.tgame n).lenL yq) aR bR ((V.tgame n).cons xq yq aR bR)

variable (L) in
/-- The second string `L*` reads on honest answers: the readable answer padded with zeros. -/
noncomputable def honestB (yq : V.Questions n) (bR : BitStr) : BitStr :=
  bR ++ List.replicate (2 ^ L.ℓ - (V.tgame n).lenR yq) false

variable (L) in
open Classical in
/-- Witnesses of the formula a circuit describes for three window tables, when there are some. -/
noncomputable def honestW (Cc : Circuit) (A B C : ℕ → Bool) : Fin 3 → ℕ → Bool :=
  if h : ∃ w₁ w₂ w₃ : Fin (2 ^ L.r) → Bool,
      (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => A j) (fun j => B j)
        (fun j => C j) w₁ w₂ w₃ then
    fun k c => if hc : c < 2 ^ L.r then
      ![h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose] k ⟨c, hc⟩ else false
  else fun _ _ => false

theorem sat_honestW {Cc : Circuit} {A B C : ℕ → Bool}
    (h : ∃ w₁ w₂ w₃ : Fin (2 ^ L.r) → Bool,
      (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => A j) (fun j => B j)
        (fun j => C j) w₁ w₂ w₃) :
    (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat (fun j => A j) (fun j => B j)
      (fun j => C j) (fun j => honestW L Cc A B C 0 j) (fun j => honestW L Cc A B C 1 j)
      (fun j => honestW L Cc A B C 2 j) := by
  have e : ∀ k : Fin 3, (fun j : Fin (2 ^ L.r) => honestW L Cc A B C k j) =
      ![h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose] k := by
    intro k
    funext j
    simp only [honestW, dif_pos h, dif_pos j.2]
  rw [e 0, e 1, e 2]
  exact h.choose_spec.choose_spec.choose_spec

variable (L) in
/-- **The readable tables of the honest PCP**: the cells of the padded readable answers, the
table `O`, and witnesses for their windows. They depend only on the readable answers. -/
noncomputable def honestR (Cc : Circuit) (xq yq : V.Questions n) (aR bR : BitStr) : RTables :=
  let tA : ℕ → Bool := fun c => (honestA L V n xq yq aR bR).getD c false
  let tB : ℕ → Bool := fun c => (honestB L V n yq bR).getD c false
  let tO : ℕ → Bool := fun c => (honestA L V n xq yq aR bR).getD (2 ^ L.ℓ + c) false
  ⟨tA, tB, tO, honestW L Cc (winOf tA) (winOf tB) (winOf tO)⟩

variable (L) in
/-- **The linear tables of the honest PCP**: `Extend` of the linear answers (the table of the
linear answers, and three times its extension to the triangulation variables). -/
noncomputable def honestL (xq yq : V.Questions n) (aR aL bR bL : BitStr) : LTables where
  fLa := tbl (2 ^ L.ℓ) aL bL
  fLb := fun j => tbl (2 ^ L.ℓ) aL bL (2 ^ L.ℓ + j)
  fL _ := ext (2 ^ L.ℓ + 2 ^ L.ℓ) (pureRows (V.tgame n) (2 ^ L.ℓ) xq yq aR bR) (tbl (2 ^ L.ℓ) aL bL)

/-! ## Completeness -/

theorem lenIs_lenOf {x : BitStr} (h : V.LenDefined n x) (κ : Bool) :
    LenIs V.len n x κ (V.lenOf n x κ) := by
  obtain ⟨k, hk⟩ := h κ
  rw [lenOf_eq_of_lenIs V hk]
  exact hk

/-- **`L*` accepts the padded readable answers and the table** (claim:properties_of_L*, item 1),
when the verifier's programs halt at the two questions and the lengths fit the parameters. -/
theorem lstar_accepts_honest (xq yq : V.Questions n) {aR bR : BitStr}
    (hℓ : (prm n).1.length = L.ℓ) (hdm : (prm n).2.length = L.dm)
    (hx : V.LenDefined n (CL.toBits xq)) (hy : V.LenDefined n (CL.toBits yq))
    (hlp : ∃ cs, LpIs V.lp n (CL.toBits xq) (CL.toBits yq) aR bR cs)
    (haR : aR.length = (V.tgame n).lenR xq) (hbR : bR.length = (V.tgame n).lenR yq)
    (hRx : (V.tgame n).lenR xq ≤ 2 ^ L.ℓ) (hLx : (V.tgame n).lenL xq ≤ 2 ^ L.ℓ)
    (hRy : (V.tgame n).lenR yq ≤ 2 ^ L.ℓ) (hLy : (V.tgame n).lenL yq ≤ 2 ^ L.ℓ)
    (hD : ((V.tgame n).cons xq yq aR bR).length * (2 ^ L.ℓ + 2 ^ L.ℓ) + (2 ^ L.ℓ + 2 ^ L.ℓ) ≤
      2 ^ L.dm) :
    (lstar prm V).Accepts n (CL.toBits xq) (CL.toBits yq) (honestA L V n xq yq aR bR)
      (honestB L V n yq bR) := by
  obtain ⟨cs, hcs⟩ := hlp
  have hcons : (V.tgame n).cons xq yq aR bR = cs := V.consOf_eq_of hx hy hcs
  have hok := lstarOK_pad (N := 2 ^ L.ℓ) (D := 2 ^ L.dm) (cs := (V.tgame n).cons xq yq aR bR)
    haR hbR hRx hLx hRy hLy hD
  have htakeA : (honestA L V n xq yq aR bR).take ((V.tgame n).lenR xq) = aR := by
    rw [honestA, List.append_assoc, ← haR, List.take_left]
  have htakeB : (honestB L V n yq bR).take ((V.tgame n).lenR yq) = bR := by
    rw [honestB, ← hbR, List.take_left]
  rw [lstar_accepts_iff]
  refine ⟨_, _, _, _, (V.tgame n).cons xq yq aR bR, lenIs_lenOf V n hx false,
    lenIs_lenOf V n hx true,
    lenIs_lenOf V n hy false, lenIs_lenOf V n hy true, ?_, ?_⟩
  · have htakeA' : (honestA L V n xq yq aR bR).take (V.lenOf n (CL.toBits xq) false) = aR :=
      htakeA
    have htakeB' : (honestB L V n yq bR).take (V.lenOf n (CL.toBits yq) false) = bR := htakeB
    rw [htakeA', htakeB', hcons]
    exact hcs
  · rw [hℓ, hdm]
    exact hok

theorem length_honestA (xq yq : V.Questions n) {aR bR : BitStr}
    (haR : aR.length = (V.tgame n).lenR xq) (hRx : (V.tgame n).lenR xq ≤ 2 ^ L.ℓ) :
    (honestA L V n xq yq aR bR).length = 2 ^ L.ℓ + 2 ^ L.oW := by
  rw [honestA, List.length_append, List.length_append, List.length_replicate, lsTable,
    length_indTable, tableSize_eq_oW]
  omega

theorem length_honestB (yq : V.Questions n) {bR : BitStr}
    (hbR : bR.length = (V.tgame n).lenR yq) (hRy : (V.tgame n).lenR yq ≤ 2 ^ L.ℓ) :
    (honestB L V n yq bR).length = 2 ^ L.ℓ := by
  rw [honestB, List.length_append, List.length_replicate]
  omega

/-- **The honest PCP of accepted answers satisfies the thirteen checks identically**
(cor:functional_viewpoint_final, item 1): when the game accepts the answers at `(x, y)` and the
circuit describes the output indicator through the windows, at parameters the lengths fit and
within a time `L*` meets on the padded strings, the honest PCP of the readable tables
`honestR` (the padded readable answers, the table, witnesses) and the linear tables `honestL`
(`Extend` of the linear answers) satisfies the checks identically. -/
theorem identities_honest [CharP F 2] (xq yq : V.Questions n) {aR aL bR bL : BitStr}
    (hℓ : (prm n).1.length = L.ℓ) (hdm : (prm n).2.length = L.dm) {Cc : Circuit} {Tt : ℕ}
    (hWF : Cc.WellFormed) (hin : Cc.inputs = L.nIn) (hm : Cc.inputs + Cc.size = L.m)
    (hdesc : Cc.DescribesWindows (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r (lstar prm V) n
      (CL.toBits xq) (CL.toBits yq) Tt)
    (hT : (lstar prm V).Accepts n (CL.toBits xq) (CL.toBits yq) (honestA L V n xq yq aR bR)
        (honestB L V n yq bR) →
      (lstar prm V).AcceptsWithin n (CL.toBits xq) (CL.toBits yq) (honestA L V n xq yq aR bR)
        (honestB L V n yq bR) Tt)
    (hTlen : 2 ^ L.ℓ + 2 ^ L.oW ≤ Tt)
    (hx : V.LenDefined n (CL.toBits xq)) (hy : V.LenDefined n (CL.toBits yq))
    (hlp : ∃ cs, LpIs V.lp n (CL.toBits xq) (CL.toBits yq) aR bR cs)
    (haR : aR.length = (V.tgame n).lenR xq) (haL : aL.length = (V.tgame n).lenL xq)
    (hbR : bR.length = (V.tgame n).lenR yq) (hbL : bL.length = (V.tgame n).lenL yq)
    (hRx : (V.tgame n).lenR xq ≤ 2 ^ L.ℓ) (hLx : (V.tgame n).lenL xq ≤ 2 ^ L.ℓ)
    (hRy : (V.tgame n).lenR yq ≤ 2 ^ L.ℓ) (hLy : (V.tgame n).lenL yq ≤ 2 ^ L.ℓ)
    (hD : ((V.tgame n).cons xq yq aR bR).length * (2 ^ L.ℓ + 2 ^ L.ℓ) + (2 ^ L.ℓ + 2 ^ L.ℓ) ≤
      2 ^ L.dm)
    (hacc : (V.tgame n).Accepts xq yq (aR ++ aL) (bR ++ bL)) :
    (induce L (rename (Fin.cast hm) (Cc.finiteArith (F := F))) (honestR L V n Cc xq yq aR bR)
      (honestL L V n xq yq aR aL bR bL)).Identities (rename (Fin.cast hm) Cc.finiteArith) := by
  have hAlen := length_honestA V n xq yq (bR := bR) haR hRx
  have hBlen := length_honestB V n yq hbR hRy
  have hN : 0 < 2 ^ L.ℓ := Nat.two_pow_pos _
  have hpow : 2 ^ (L.ℓ + 1) = 2 * 2 ^ L.ℓ := by rw [pow_succ]; ring
  have hpowO : 2 ^ (L.oW + 1) = 2 * 2 ^ L.oW := by rw [pow_succ]; ring
  -- `L*` accepts the padded strings within `Tt`
  have hwithin := hT (lstar_accepts_honest prm V n xq yq hℓ hdm hx hy hlp haR hbR hRx hLx hRy
    hLy hD)
  -- so the circuit's formula is satisfied by their windows
  have hex : ∃ w₁ w₂ w₃ : Fin (2 ^ L.r) → Bool,
      (Cc.formula6 (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r).Sat
        (fun j => winOf (fun c => (honestA L V n xq yq aR bR).getD c false) j)
        (fun j => winOf (fun c => (honestB L V n yq bR).getD c false) j)
        (fun j => winOf (fun c => (honestA L V n xq yq aR bR).getD (2 ^ L.ℓ + c) false) j)
        w₁ w₂ w₃ := by
    refine (hdesc _ _ _).2 ⟨_, _, by omega, by omega, fun j => ?_, fun j => ?_, fun j => ?_,
      hwithin⟩
    · have := j.2
      exact winOf_getD_zero _ (by omega)
    · have := j.2
      exact winOf_getD_zero _ (by omega)
    · have := j.2
      rw [winOf_getD _ _ (by omega), hpow]
  have hsat := sat_honestW hex
  -- and the linear tables satisfy the system the table holds
  have htab := tableSat_of_accepts (V.tgame n) haR haL hbR hbL hN hLx hLy hD hacc
  have hstr : tblStr L.oW (fun c => (honestA L V n xq yq aR bR).getD (2 ^ L.ℓ + c) false) =
      lsTable (2 ^ L.ℓ) (2 ^ L.dm) ((V.tgame n).lenR xq) ((V.tgame n).lenL xq)
        ((V.tgame n).lenR yq) ((V.tgame n).lenL yq) aR bR ((V.tgame n).cons xq yq aR bR) := by
    have hdrop : (honestA L V n xq yq aR bR).drop (2 ^ L.ℓ) = lsTable (2 ^ L.ℓ) (2 ^ L.dm)
        ((V.tgame n).lenR xq) ((V.tgame n).lenL xq) ((V.tgame n).lenR yq) ((V.tgame n).lenL yq)
        aR bR ((V.tgame n).cons xq yq aR bR) := by
      rw [honestA, List.drop_left' (by simp; omega)]
    rw [← hdrop]
    apply List.ext_getElem (by simp [tblStr]; omega)
    intro c h1 h2
    simp only [tblStr, List.getElem_ofFn, List.getElem_drop]
    exact List.getD_eq_getElem _ _ _
  rw [← hstr] at htab
  exact identities_induce hWF hin hm _ _ hsat htab

/-! ## The linear tables are linear in the linear answers -/

theorem bitAt_xorBits {a b : BitStr} (h : a.length = b.length) (i : ℕ) :
    bitAt (BinaryPolynomial.xorBits a b) i = bitAt a i + bitAt b i := by
  unfold bitAt BinaryPolynomial.xorBits
  by_cases hi : i < a.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
      List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith]
    exact BinaryLinear.ofBool_xor _ _
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
      List.getD_eq_default _ _ (by omega)]
    rfl

theorem tbl_xorBits (N : ℕ) {a₁ a₂ b₁ b₂ : BitStr} (ha : a₁.length = a₂.length)
    (hb : b₁.length = b₂.length) (v : ℕ) :
    tbl N (BinaryPolynomial.xorBits a₁ a₂) (BinaryPolynomial.xorBits b₁ b₂) v =
      tbl N a₁ b₁ v + tbl N a₂ b₂ v := by
  unfold tbl
  split_ifs
  · exact bitAt_xorBits ha v
  · exact bitAt_xorBits hb (v - N)

/-- **The linear tables are `F₂`-linear in the linear answers**, the readable answers fixed: the
table of the linear answers and its extension are additive under the bitwise sum. -/
theorem honestL_xorBits (xq yq : V.Questions n) (aR bR : BitStr) {aL₁ aL₂ bL₁ bL₂ : BitStr}
    (ha : aL₁.length = aL₂.length) (hb : bL₁.length = bL₂.length) :
    honestL L V n xq yq aR (BinaryPolynomial.xorBits aL₁ aL₂) bR
        (BinaryPolynomial.xorBits bL₁ bL₂) =
      honestL L V n xq yq aR aL₁ bR bL₁ + honestL L V n xq yq aR aL₂ bR bL₂ := by
  have ht : tbl (2 ^ L.ℓ) (BinaryPolynomial.xorBits aL₁ aL₂) (BinaryPolynomial.xorBits bL₁ bL₂) =
      tbl (2 ^ L.ℓ) aL₁ bL₁ + tbl (2 ^ L.ℓ) aL₂ bL₂ := funext (tbl_xorBits _ ha hb)
  unfold honestL
  show (⟨_, _, _⟩ : LTables) = ⟨_, _, _⟩
  rw [ht]
  congr 1
  funext k v
  simp only [Pi.add_apply, ext]
  exact List.sum_map_add

end MIPRE.Tailored.AnsRed

end

/- MIPRE.Tailored.AnsRed.SlotIndex -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The positions of the slots among the oracle's codewords

The oracle's answer in the answer-reduced game lists a codeword for every slot of the PCP, the
readable ones first (`slotsOf`), and a slot's codeword sits at its position `idxO`. The
linear-constraints processor reads the codewords at these positions, so they are computed here
in closed form: the readable slots in the order of `rSlots`, then the linear ones in the order of
`lSlots`, after the `6 + m + 2ℓ + ◇' + 3r` readable ones (`idxO_gA`, …, `idxO_βL`). The isolated
players' codewords are `g_A, g_{La}` and `g_B, g_{Lb}` (`slotsOf_alice`, `slotsOf_bob`).
-/

namespace MIPRE.Tailored.AnsRed

set_option linter.unusedSimpArgs false

variable {L : PcpDims}

theorem idxOf_ofFn {α : Type*} [DecidableEq α] {n : ℕ} {f : Fin n → α}
    (hf : Function.Injective f) (i : Fin n) : (List.ofFn f).idxOf (f i) = i := by
  have h := List.get_idxOf (List.nodup_ofFn.2 hf) ⟨i, by simp⟩
  simpa using h

theorem finRange3_flatMap {α : Type*} (g : Fin 3 → List α) :
    (List.finRange 3).flatMap g = g 0 ++ (g 1 ++ g 2) := by
  simp [List.finRange_succ, List.flatMap_cons]

section Ofn

variable (L)

theorem idxOf_gW (k : Fin 3) : (List.ofFn (Slot.gW (L := L))).idxOf (.gW k) = k :=
  idxOf_ofFn (fun _ _ h => Slot.gW.inj h) k
theorem idxOf_αR (X : Fin L.m) : (List.ofFn (Slot.αR (L := L))).idxOf (.αR X) = X :=
  idxOf_ofFn (fun _ _ h => Slot.αR.inj h) X
theorem idxOf_βA (i : Fin L.ℓ) : (List.ofFn (Slot.βA (L := L))).idxOf (.βA i) = i :=
  idxOf_ofFn (fun _ _ h => Slot.βA.inj h) i
theorem idxOf_βB (i : Fin L.ℓ) : (List.ofFn (Slot.βB (L := L))).idxOf (.βB i) = i :=
  idxOf_ofFn (fun _ _ h => Slot.βB.inj h) i
theorem idxOf_βO (i : Fin L.oW) : (List.ofFn (Slot.βO (L := L))).idxOf (.βO i) = i :=
  idxOf_ofFn (fun _ _ h => Slot.βO.inj h) i
theorem idxOf_βW (k : Fin 3) (i : Fin L.r) :
    (List.ofFn (Slot.βW (L := L) k)).idxOf (.βW k i) = i :=
  idxOf_ofFn (fun _ _ h => (Slot.βW.inj h).2) i
theorem idxOf_gL (k : Fin 3) : (List.ofFn (Slot.gL (L := L))).idxOf (.gL k) = k :=
  idxOf_ofFn (fun _ _ h => Slot.gL.inj h) k
theorem idxOf_αL (X : Fin L.oW) : (List.ofFn (Slot.αL (L := L))).idxOf (.αL X) = X :=
  idxOf_ofFn (fun _ _ h => Slot.αL.inj h) X
theorem idxOf_βLa (i : Fin L.ℓ) : (List.ofFn (Slot.βLa (L := L))).idxOf (.βLa i) = i :=
  idxOf_ofFn (fun _ _ h => Slot.βLa.inj h) i
theorem idxOf_βLb (i : Fin L.ℓ) : (List.ofFn (Slot.βLb (L := L))).idxOf (.βLb i) = i :=
  idxOf_ofFn (fun _ _ h => Slot.βLb.inj h) i
theorem idxOf_βL (k : Fin 3) (i : Fin L.dm) :
    (List.ofFn (Slot.βL (L := L) k)).idxOf (.βL k i) = i :=
  idxOf_ofFn (fun _ _ h => (Slot.βL.inj h).2) i

end Ofn

/-! ## The readable slots -/

@[simp] theorem idxO_gA : idxO (L := L) .gA = 0 := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
@[simp] theorem idxO_gB : idxO (L := L) .gB = 1 := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
@[simp] theorem idxO_gO : idxO (L := L) .gO = 2 := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_gW (k : Fin 3) : idxO (L := L) (.gW k) = 3 + k := by
  fin_cases k <;> ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_αR (X : Fin L.m) : idxO (L := L) (.αR X) = 6 + X := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βA (i : Fin L.ℓ) : idxO (L := L) (.βA i) = 6 + L.m + i := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βB (i : Fin L.ℓ) : idxO (L := L) (.βB i) = 6 + L.m + L.ℓ + i := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βO (i : Fin L.oW) : idxO (L := L) (.βO i) = 6 + L.m + L.ℓ + L.ℓ + i := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βW (k : Fin 3) (i : Fin L.r) :
    idxO (L := L) (.βW k i) = 6 + L.m + L.ℓ + L.ℓ + L.oW + k * L.r + i := by
  fin_cases k <;> ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))

/-! ## The linear slots -/

theorem idxO_gLa : idxO (L := L) .gLa = (rSlots L).length := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_gLb : idxO (L := L) .gLb = (rSlots L).length + 1 := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_gL (k : Fin 3) : idxO (L := L) (.gL k) = (rSlots L).length + 2 + k := by
  fin_cases k <;> ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_αL (X : Fin L.oW) : idxO (L := L) (.αL X) = (rSlots L).length + 5 + X := by
  ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βLa (i : Fin L.ℓ) :
    idxO (L := L) (.βLa i) = (rSlots L).length + 5 + L.oW + i := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βLb (i : Fin L.ℓ) :
    idxO (L := L) (.βLb i) = (rSlots L).length + 5 + L.oW + L.ℓ + i := by ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))
theorem idxO_βL (k : Fin 3) (i : Fin L.dm) :
    idxO (L := L) (.βL k i) = (rSlots L).length + 5 + L.oW + L.ℓ + L.ℓ + k * L.dm + i := by
  fin_cases k <;> ((simp [idxO, slotsOf, rOf, lOf, rSlots, lSlots, finRange3_flatMap, List.idxOf_append_of_notMem, List.idxOf_append_of_mem, List.mem_ofFn, idxOf_gW, idxOf_αR, idxOf_βA, idxOf_βB, idxOf_βO, idxOf_βW, idxOf_gL, idxOf_αL, idxOf_βLa, idxOf_βLb, idxOf_βL] <;> omega))

/-! ## The isolated players' codewords -/

theorem slotsOf_alice : slotsOf L .alice = [.gA, .gLa] := rfl
theorem slotsOf_bob : slotsOf L .bob = [.gB, .gLb] := rfl

/-! ## The blocks of the slots -/

/-- **The first wire of a slot's block**: each block is the interval of `size` wires from it. -/
def Slot.lo : Slot L → ℕ
  | .gA | .βA _ => 1
  | .gB | .βB _ => L.ℓ + 2
  | .gO | .βO _ | .αL _ => L.ℓ + L.ℓ + 3
  | .gW k | .βW k _ => L.ℓ + L.ℓ + 3 + L.oW + k * L.r
  | .αR _ => 0
  | .gLa | .βLa _ => L.ℓ + L.ℓ + 3
  | .gLb | .βLb _ => L.ℓ + L.ℓ + 3 + L.ℓ
  | .gL k | .βL k _ => L.ℓ + L.ℓ + 3 + L.ℓ + L.ℓ + k * L.dm

/-- **A slot's block is the interval of `size` wires from `lo`.** -/
theorem Slot.val_emb : (s : Slot L) → (x : Fin s.size) → (s.emb x : ℕ) = s.lo + x
  | .gA, x | .βA _, x => show 1 + (x : ℕ) = 1 + x from rfl
  | .gB, x | .βB _, x => show L.ℓ + 1 + 1 + (x : ℕ) = L.ℓ + 2 + x by omega
  | .gO, x | .βO _, x | .αL _, x =>
    show L.ℓ + 1 + (L.ℓ + 1) + 1 + (x : ℕ) = L.ℓ + L.ℓ + 3 + x by omega
  | .gW k, x | .βW k _, x =>
    show L.ℓ + 1 + (L.ℓ + 1) + (L.oW + 1) + k * L.r + (x : ℕ) =
      L.ℓ + L.ℓ + 3 + L.oW + k * L.r + x by omega
  | .αR _, x => show (x : ℕ) = 0 + x by omega
  | .gLa, x | .βLa _, x => show L.ℓ + 1 + (L.ℓ + 1) + 1 + (x : ℕ) = L.ℓ + L.ℓ + 3 + x by omega
  | .gLb, x | .βLb _, x =>
    show L.ℓ + 1 + (L.ℓ + 1) + 1 + (L.ℓ + (x : ℕ)) = L.ℓ + L.ℓ + 3 + L.ℓ + x by omega
  | .gL k, x | .βL k _, x =>
    show L.ℓ + 1 + (L.ℓ + 1) + 1 + (L.ℓ + L.ℓ + k * L.dm + (x : ℕ)) =
      L.ℓ + L.ℓ + 3 + L.ℓ + L.ℓ + k * L.dm + x by omega

/-- A wire lies in a slot's block exactly when it lies in its interval. -/
theorem Slot.exists_emb_iff (s : Slot L) (w : ℕ) :
    (∃ x, (s.emb x : ℕ) = w) ↔ s.lo ≤ w ∧ w < s.lo + s.size := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [s.val_emb x]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left x.2 _⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨⟨w - s.lo, by omega⟩, by rw [s.val_emb]; simp only; omega⟩

end MIPRE.Tailored.AnsRed

end

/- MIPRE.Tailored.AnsRed.IndicatorConst -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The output indicator at constant parameters

At a fixed index, the parameters `(ℓ, ◇)` of the output indicator are a constant `p`, and the
parameter program is `PolyTimeFun.const p`. Three facts about `lstarProg (const p) L P`:

* its check runs within a polynomial, independent of `p`, of the size of its input plus `esize p`
  (`lstarFinal_const_timeBound`), so the indicator accepts what it accepts within
  `2^(E (k + 1) (τ + ρ + 1))` for one universal constant `E`, when the two programs run within
  `T (|d| + 1)^k` with `T ≤ 2^τ` and the input and `p` have size below `2^ρ`
  (`lstar_const_acceptsWithin_pow`);
* the program is a polynomial-time function of `(L, P, p)` (`lstarProgF`, `lstarProgF_apply`);
* its size is a constant plus `4 |L| + |P| + |p|` (`esize_lstarProg_const`): `L` occurs four
  times, `P` once and `p` once, as the constant the parameter program `const p` outputs.
-/

namespace MIPRE.Tailored.AnsRed

open Cost Cost.PolyTimeFun Polynomial

/-! ## Polynomials below powers -/

/-- Every polynomial over `ℕ` is at most `(x + 2)^D` for some `D`. -/
theorem polynomial_eval_le_add_two_pow (Q : Polynomial ℕ) :
    ∃ D : ℕ, ∀ x : ℕ, Q.eval x ≤ (x + 2) ^ D := by
  set A := ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i
  refine ⟨A + Q.natDegree, fun x => ?_⟩
  have h1 : Q.eval x ≤ Q.eval (x + 1) := polynomial_eval_mono Q (by omega)
  have h2 := polynomial_eval_le_sum_coeff_mul_pow Q (y := x + 1) (by omega)
  have h3 : A ≤ (x + 2) ^ A :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) A)
  have h4 : (x + 1) ^ Q.natDegree ≤ (x + 2) ^ Q.natDegree := Nat.pow_le_pow_left (by omega) _
  calc Q.eval x ≤ A * (x + 1) ^ Q.natDegree := h1.trans h2
    _ ≤ (x + 2) ^ A * (x + 2) ^ Q.natDegree := Nat.mul_le_mul h3 h4
    _ = (x + 2) ^ (A + Q.natDegree) := (pow_add _ _ _).symm

/-! ## The time bound of the check -/

/-- The time bound of the check at the constant parameters `p`, unfolded. -/
theorem lstarFinal_const_timeBound_eq (p : Unary × Unary) :
    (lstarFinal (PolyTimeFun.const p)).timeBound =
      ((X + 1) + (lstarIdx.timeBound + (C (esize p)).comp lstarIdx.timeBound + 1) + 1) +
        lstarCore.timeBound.comp
          ((X + 1) + (lstarIdx.timeBound + (C (esize p)).comp lstarIdx.timeBound + 1) + 1) + 1 :=
  rfl

/-- **The check at constant parameters runs within a polynomial independent of the parameters**,
of the size of its input plus that of the parameters. -/
theorem lstarFinal_const_timeBound : ∃ G : Polynomial ℕ, ∀ (p : Unary × Unary) (A : ℕ),
    (lstarFinal (PolyTimeFun.const p)).timeBound.eval A ≤ G.eval (A + esize p) := by
  set R : Polynomial ℕ := 2 * X + lstarIdx.timeBound + 3
  refine ⟨R + lstarCore.timeBound.comp R + 1, fun p A => ?_⟩
  have hQ : ((X + 1) + (lstarIdx.timeBound + (C (esize p)).comp lstarIdx.timeBound + 1) + 1 :
      Polynomial ℕ).eval A ≤ R.eval (A + esize p) := by
    have := polynomial_eval_mono lstarIdx.timeBound (show A ≤ A + esize p by omega)
    simp only [R, eval_add, eval_X, eval_one, eval_comp, eval_C, eval_mul, eval_ofNat]
    omega
  rw [lstarFinal_const_timeBound_eq]
  have := polynomial_eval_mono lstarCore.timeBound hQ
  simp only [eval_add, eval_comp, eval_one, eval_X, eval_C] at this hQ ⊢
  omega

/-! ## Acceptance within a power of two -/

theorem _root_.MIPRE.Decider.AcceptsWithin.mono {D : Decider} {n : ℕ} {x y a b : BitStr}
    {T T' : ℕ} (h : D.AcceptsWithin n x y a b T) (hT : T ≤ T') : D.AcceptsWithin n x y a b T' :=
  let ⟨t, ht, hrun⟩ := h
  ⟨t, ht.trans hT, hrun⟩

/-- `lstarBound` at constant parameters is at most a fixed polynomial of `T Z^k + S + |p|`. -/
theorem lstarBound_const_le : ∃ H : Polynomial ℕ, ∀ (p : Unary × Unary) (T k S Z : ℕ),
    lstarBound (PolyTimeFun.const p) T k S Z ≤ H.eval (T * Z ^ k + S + esize p) := by
  obtain ⟨G, hG⟩ := lstarFinal_const_timeBound
  set W : Polynomial ℕ := 5 * X + 5
  refine ⟨2 * (canonIn₁.timeBound.comp W + canonIn₂.timeBound.comp W +
      canonIn₃.timeBound.comp W + canonIn₄.timeBound.comp W + canonIn₅.timeBound.comp W) +
      G.comp W + 35 * X + 70, fun p T k S Z => ?_⟩
  unfold lstarBound
  dsimp only
  generalize T * Z ^ k = Y
  set M := Y + S + esize p
  have hW : W.eval M = 5 * M + 5 := by simp [W]
  have m1 := polynomial_eval_mono canonIn₁.timeBound (show S ≤ 5 * M + 5 by omega)
  have m2 := polynomial_eval_mono canonIn₂.timeBound (show Y + S + 1 ≤ 5 * M + 5 by omega)
  have m3 := polynomial_eval_mono canonIn₃.timeBound
    (show Y + (Y + S + 1) + 1 ≤ 5 * M + 5 by omega)
  have m4 := polynomial_eval_mono canonIn₄.timeBound
    (show Y + (Y + (Y + S + 1) + 1) + 1 ≤ 5 * M + 5 by omega)
  have m5 := polynomial_eval_mono canonIn₅.timeBound
    (show Y + (Y + (Y + (Y + S + 1) + 1) + 1) + 1 ≤ 5 * M + 5 by omega)
  have mf := (hG p (Y + (Y + (Y + (Y + (Y + S + 1) + 1) + 1) + 1) + 1)).trans
    (polynomial_eval_mono G
      (show Y + (Y + (Y + (Y + (Y + S + 1) + 1) + 1) + 1) + 1 + esize p ≤ 5 * M + 5 by omega))
  simp only [eval_add, eval_mul, eval_comp, hW, eval_X, eval_ofNat]
  omega

/-- **The output indicator at constant parameters accepts within `2^(E (k+1) (τ+ρ+1))`**
whatever it accepts, when its two programs run within `T (|d| + 1)^k` with `T ≤ 2^τ`, and the
input and the parameters have size below `2^ρ`; `E` is one universal constant. -/
theorem lstar_const_acceptsWithin_pow : ∃ E : ℕ, 1 ≤ E ∧ ∀ (p : Unary × Unary) {ℓ : ℕ}
    (V : TailoredVerifier ℓ) {n T k τ ρ : ℕ} {x y a b : BitStr},
    V.len.TimeBoundAt n T k → V.lp.TimeBoundAt n T k → T ≤ 2 ^ τ →
    esize ((n, x, y, a, b) : DIn) + 1 ≤ 2 ^ ρ → esize p ≤ 2 ^ ρ →
    (lstar (PolyTimeFun.const p) V).Accepts n x y a b →
    (lstar (PolyTimeFun.const p) V).AcceptsWithin n x y a b (2 ^ (E * (k + 1) * (τ + ρ + 1))) := by
  obtain ⟨H, hH⟩ := lstarBound_const_le
  obtain ⟨D, hD⟩ := polynomial_eval_le_add_two_pow H
  refine ⟨2 * D + 1, by omega, fun p ℓ V n T k τ ρ x y a b hLt hPt hT hS hp h => ?_⟩
  refine (lstar_acceptsWithin _ V hLt hPt h).mono ?_
  set S := esize ((n, x, y, a, b) : DIn)
  set u := τ + (ρ + 1) * k + ρ + 2
  have hZ : 2 * S + 2 ≤ 2 ^ (ρ + 1) := by rw [pow_succ]; omega
  have hY : T * (2 * S + 2) ^ k ≤ 2 ^ (τ + (ρ + 1) * k) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul hT (Nat.pow_le_pow_left hZ k)
  have hM : T * (2 * S + 2) ^ k + S + esize p + 2 ≤ 2 ^ u := by
    have e1 : 2 ^ (τ + (ρ + 1) * k) ≤ 2 ^ (τ + (ρ + 1) * k + ρ) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ ρ ≤ 2 ^ (τ + (ρ + 1) * k + ρ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 1 ≤ 2 ^ (τ + (ρ + 1) * k + ρ) := Nat.one_le_two_pow
    have e4 : 2 ^ u = 4 * 2 ^ (τ + (ρ + 1) * k + ρ) := by
      rw [show u = τ + (ρ + 1) * k + ρ + 2 from rfl, pow_add]; ring
    omega
  have hu : u ≤ 2 * ((k + 1) * (τ + ρ + 1)) := by
    have : (k + 1) * (τ + ρ + 1) = k * τ + k * ρ + k + τ + ρ + 1 := by ring
    have : (ρ + 1) * k = k * ρ + k := by ring
    have : 0 ≤ k * τ := Nat.zero_le _
    omega
  calc lstarBound (PolyTimeFun.const p) T k S (2 * S + 2)
      ≤ H.eval (T * (2 * S + 2) ^ k + S + esize p) := hH p T k S (2 * S + 2)
    _ ≤ (T * (2 * S + 2) ^ k + S + esize p + 2) ^ D := hD _
    _ ≤ (2 ^ u) ^ D := Nat.pow_le_pow_left hM D
    _ = 2 ^ (u * D) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ ((2 * D + 1) * (k + 1) * (τ + ρ + 1)) := by
      refine Nat.pow_le_pow_right (by norm_num) ?_
      calc u * D ≤ 2 * ((k + 1) * (τ + ρ + 1)) * D := Nat.mul_le_mul_right D hu
        _ = 2 * D * ((k + 1) * (τ + ρ + 1)) := by ring
        _ ≤ (2 * D + 1) * ((k + 1) * (τ + ρ + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * D + 1) * (k + 1) * (τ + ρ + 1) := by ring

/-! ## The program, as a polynomial-time function of its data -/

open MIPRE.CL.ProgBuild MIPRE.CL.Detyping.Program

/-- `(h, t) ↦ cons h t`, in polynomial time. -/
noncomputable def consProgF : PolyTimeFun (Prog × Prog) Prog :=
  PolyTimeFun.cast (ap₂ treePair (const (Data.ofNat 2)) (encoded : PolyTimeFun (Prog × Prog) Data))
    (fun q => Prog.cons q.1 q.2) (fun _ => rfl)

@[simp] theorem consProgF_apply (h t : Prog) : consProgF (h, t) = Prog.cons h t := rfl

/-- `p ↦ const (encode p)`, the program outputting `p`, in polynomial time. -/
noncomputable def constProgF {α : Type*} [SizedEncoding α] : PolyTimeFun α Prog :=
  PolyTimeFun.cast (ap₂ treePair (const (Data.ofNat 6)) (encoded : PolyTimeFun α Data))
    (fun a => Prog.const (encode a)) (fun _ => rfl)

@[simp] theorem constProgF_apply {α : Type*} [SizedEncoding α] (a : α) :
    (constProgF : PolyTimeFun α Prog) a = Prog.const (encode a) := rfl

/-- `P ↦ pushProg F P`, in polynomial time. -/
noncomputable def pushProgF (F : Prog) : PolyTimeFun Prog Prog :=
  letF.comp ((const F).pair (letF.comp ((letF.comp ((const (.var 0)).pair (PolyTimeFun.id Prog))).pair
    (const (.cons (.var 0) (.var 2))))))

@[simp] theorem pushProgF_apply (F P : Prog) : pushProgF F P = Prog.pushProg F P := rfl

/-- The program of the check at constant parameters: the parameter-free check on the input and
the constant `p`. -/
theorem lstarFinal_const_code (p : Unary × Unary) :
    (lstarFinal (PolyTimeFun.const p)).code =
      .let_ (.cons (.var 0) (.let_ lstarIdx.code (.const (encode p)))) lstarCore.code := rfl

/-- `p ↦ (lstarFinal (const p)).code`, in polynomial time. -/
noncomputable def lstarFinalCodeF : PolyTimeFun (Unary × Unary) Prog :=
  letF.comp ((consProgF.comp ((const (.var 0)).pair
    (letF.comp ((const lstarIdx.code).pair constProgF)))).pair (const lstarCore.code))

@[simp] theorem lstarFinalCodeF_apply (p : Unary × Unary) :
    lstarFinalCodeF p = (lstarFinal (PolyTimeFun.const p)).code := rfl

/-- **The output indicator at constant parameters, as a polynomial-time function** of the
answer-length calculator, the processor and the parameters. -/
noncomputable def lstarProgF : PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog :=
  let L : PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog := fst.comp fst
  let P : PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog := snd.comp fst
  let step : Prog → PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog →
      PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog →
      PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog := fun F Q rest =>
    letF.comp (((pushProgF F).comp Q).pair rest)
  step canonIn₁.code L (step canonIn₂.code L (step canonIn₃.code L (step canonIn₄.code L
    (step canonIn₅.code P (lstarFinalCodeF.comp snd)))))

theorem lstarProgF_apply (L P : Prog) (p : Unary × Unary) :
    lstarProgF ((L, P), p) = lstarProg (PolyTimeFun.const p) L P := rfl

/-! ## The size of the program -/

/-- The constant part of the size of the output indicator at constant parameters
(`esize_lstarProg_const`): the five input builders of the canonical decider, the index
projection and the parameter-free check, and `366` for the wiring. -/
noncomputable def lstarProgSize₀ : ℕ :=
  esize canonIn₁.code + esize canonIn₂.code + esize canonIn₃.code + esize canonIn₄.code +
    esize canonIn₅.code + esize lstarIdx.code + esize lstarCore.code + 366

/-- **The size of the output indicator at constant parameters**: `L` occurs four times, `P`
once and `p` once. -/
theorem esize_lstarProg_const (p : Unary × Unary) (L P : Prog) :
    esize (lstarProg (PolyTimeFun.const p) L P) =
      lstarProgSize₀ + 4 * esize L + esize P + esize p := by
  -- `rw` and `omega` would try to decide equalities by unfolding the fixed programs, so the
  -- fixed sizes are abstracted first.
  have key : esize (lstarProg (PolyTimeFun.const p) L P) =
      (canonIn₁.code.toData.size + canonIn₂.code.toData.size + canonIn₃.code.toData.size +
        canonIn₄.code.toData.size + canonIn₅.code.toData.size + lstarIdx.code.toData.size +
        lstarCore.code.toData.size + 366) + 4 * L.toData.size + P.toData.size + esize p := by
    simp only [lstarProg, lstarTail₁, lstarTail₂, lstarTail₃, lstarTail₄, lstarFinal_const_code,
      seqProg, Prog.pushProg, Prog.esize_eq_size_toData, Prog.toData, Data.size_cons,
      Data.size_ofNat, show (encode p).size = esize p from rfl]
    generalize canonIn₁.code.toData.size = c₁
    generalize canonIn₂.code.toData.size = c₂
    generalize canonIn₃.code.toData.size = c₃
    generalize canonIn₄.code.toData.size = c₄
    generalize canonIn₅.code.toData.size = c₅
    generalize lstarIdx.code.toData.size = c₆
    generalize lstarCore.code.toData.size = c₇
    generalize esize p = e
    generalize L.toData.size = l
    generalize P.toData.size = q
    omega
  refine key.trans ?_
  delta lstarProgSize₀
  simp only [Prog.esize_eq_size_toData]

theorem esize_lstarProg_const_le : ∃ c₀ : ℕ, ∀ (p : Unary × Unary) (L P : Prog),
    esize (lstarProg (PolyTimeFun.const p) L P) ≤ c₀ + 4 * esize L + esize P + esize p :=
  ⟨lstarProgSize₀, fun p L P => (esize_lstarProg_const p L P).le⟩

/-- The size of the output indicator at constant parameters, in the vocabulary of deciders. -/
theorem size_lstar_const (p : Unary × Unary) {ℓ : ℕ} (V : TailoredVerifier ℓ) :
    (lstar (PolyTimeFun.const p) V).size =
      lstarProgSize₀ + 4 * V.len.size + V.lp.size + esize p :=
  esize_lstarProg_const p _ _

theorem size_lstar_const_le (p : Unary × Unary) {ℓ : ℕ} (V : TailoredVerifier ℓ) :
    (lstar (PolyTimeFun.const p) V).size ≤ lstarProgSize₀ + 5 * V.size + esize p := by
  rw [size_lstar_const]
  have h1 : V.len.size ≤ V.size := le_max_of_le_right (le_max_left _ _)
  have h2 : V.lp.size ≤ V.size := le_max_of_le_right (le_max_right _ _)
  omega

end MIPRE.Tailored.AnsRed

end

/- MIPRE.Tailored.AnsRed.HonestPair -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The honest PCP of a pair of answers, slot by slot

The honest strategy of the answer-reduced game (slice P4d of `planning/aldous-lyons-track.md`)
answers with the polynomials of the honest PCP `pairPcp` of the input answers
(cor:functional_viewpoint_final): the oracle with all of them, an isolated player with the two
of its own answer. This file records what the strategy's proof needs of them, slot by slot.

* `slot_pairPcp_alice`, `slot_pairPcp_bob`: an isolated player's polynomials depend only on its
  own question and answer, so the oracle's are the player's (the consistency check).
* `slot_pairPcp_readable`: a readable polynomial depends only on the readable answers.
* `slot_pairPcp_affine`: a linear polynomial is `F₂`-affine in the linear answers, the readable
  ones fixed.
* `indDeg_pairPcp`, `identities_pairPcp`: its individual degree is at most `17`, and when the
  input game accepts the answers it satisfies the thirteen checks identically.
* `HonestHyp`: the hypotheses on the parameters and on each seed's circuit under which that holds
  at every seed (`HonestHyp.identities`), what the completeness of the answer-reduced game takes.
-/

namespace MIPRE.Tailored.AnsRed

open MvPolynomial LowDegree SAT Cost

variable {F : Type*} [Field F] {L : PcpDims}

/-! ## Encodings read only the cube -/

theorem encTbl_congr {k : ℕ} {t t' : ℕ → F} (h : ∀ c < 2 ^ k, t c = t' c) :
    encTbl k t = encTbl k t' := by
  unfold encTbl
  congr 1
  funext y
  exact h _ (cubeIndex y).isLt

theorem encB_congr {k : ℕ} {t t' : ℕ → Bool} (h : ∀ c < 2 ^ k, t c = t' c) :
    (encB k t : MvPolynomial (Fin k) F) = encB k t' :=
  encTbl_congr fun c hc => by rw [h c hc]

theorem encZ_congr [CharP F 2] {k : ℕ} {f f' : ℕ → ZMod 2} (h : ∀ c < 2 ^ k, f c = f' c) :
    (encZ k f : MvPolynomial (Fin k) F) = encZ k f' :=
  encTbl_congr fun c hc => by rw [h c hc]

/-! ## Readable and linear slots of `Induce` -/

variable [CharP F 2]

/-- **A readable polynomial of the honest PCP depends only on the readable tables.** -/
theorem slot_induce_readable (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt Lt' : LTables)
    (s : Slot L) (hs : s.readable = true) :
    (induce L T R Lt).slot s = (induce L T R Lt').slot s := by
  cases s <;> simp only [Slot.readable, Bool.false_eq_true] at hs <;>
    simp only [Pcp.slot, induce_gA, induce_gB, induce_gO, induce_gW, induce_αR,
      induce_βA, induce_βB, induce_βO, induce_βW] <;> rfl

omit [CharP F 2] in
theorem assignCert_zero {k : ℕ} : assignCert (0 : MvPolynomial (Fin k) F) = 0 := by
  simp [assignCert]

/-- **A linear polynomial of the honest PCP is `F₂`-affine in the linear tables.** -/
theorem slot_induce_affine (T : MvPolynomial (Fin L.m) F) (R : RTables) (Lt₁ Lt₂ : LTables)
    (s : Slot L) (hs : s.readable = false) :
    (induce L T R (Lt₁ + Lt₂)).slot s + (induce L T R 0).slot s =
      (induce L T R Lt₁).slot s + (induce L T R Lt₂).slot s := by
  obtain ⟨hLa, hLb, hL, hαL, hβLa, hβLb, hβL⟩ := linear_induce_add T R Lt₁ Lt₂
  have e0La : (induce L T R 0).gLa = 0 := encZ_zero
  have e0Lb : (induce L T R 0).gLb = 0 := encZ_zero
  have e0L : ∀ k, (induce L T R 0).gL k = 0 := fun _ => encZ_zero
  have e0βLa : ∀ i, (induce L T R 0).βLa i = 0 := fun i => by
    show assignCert (encZ L.ℓ (0 : ℕ → ZMod 2) : MvPolynomial (Fin L.ℓ) F) i = 0
    rw [encZ_zero, assignCert_zero, Pi.zero_apply]
  have e0βLb : ∀ i, (induce L T R 0).βLb i = 0 := fun i => by
    show assignCert (encZ L.ℓ (0 : ℕ → ZMod 2) : MvPolynomial (Fin L.ℓ) F) i = 0
    rw [encZ_zero, assignCert_zero, Pi.zero_apply]
  have e0βL : ∀ k i, (induce L T R 0).βL k i = 0 := fun k i => by
    show assignCert (encZ L.dm (0 : ℕ → ZMod 2) : MvPolynomial (Fin L.dm) F) i = 0
    rw [encZ_zero, assignCert_zero, Pi.zero_apply]
  cases s <;> simp only [Slot.readable, Bool.true_eq_false] at hs
  · show (induce L T R (Lt₁ + Lt₂)).gLa + (induce L T R 0).gLa =
      (induce L T R Lt₁).gLa + (induce L T R Lt₂).gLa
    rw [hLa, e0La, add_zero]
  · show (induce L T R (Lt₁ + Lt₂)).gLb + (induce L T R 0).gLb =
      (induce L T R Lt₁).gLb + (induce L T R Lt₂).gLb
    rw [hLb, e0Lb, add_zero]
  · rename_i k
    show (induce L T R (Lt₁ + Lt₂)).gL k + (induce L T R 0).gL k =
      (induce L T R Lt₁).gL k + (induce L T R Lt₂).gL k
    rw [hL k, e0L k, add_zero]
  · rename_i X
    exact hαL X
  · rename_i i
    show (induce L T R (Lt₁ + Lt₂)).βLa i + (induce L T R 0).βLa i =
      (induce L T R Lt₁).βLa i + (induce L T R Lt₂).βLa i
    rw [hβLa i, e0βLa i, add_zero]
  · rename_i i
    show (induce L T R (Lt₁ + Lt₂)).βLb i + (induce L T R 0).βLb i =
      (induce L T R Lt₁).βLb i + (induce L T R Lt₂).βLb i
    rw [hβLb i, e0βLb i, add_zero]
  · rename_i k i
    show (induce L T R (Lt₁ + Lt₂)).βL k i + (induce L T R 0).βL k i =
      (induce L T R Lt₁).βL k i + (induce L T R Lt₂).βL k i
    rw [hβL k i, e0βL k i, add_zero]

theorem LTables.add_self (X : LTables) : X + X = 0 := by
  obtain ⟨a, b, c⟩ := X
  show (⟨a + a, b + b, c + c⟩ : LTables) = ⟨0, 0, 0⟩
  congr 1 <;> funext <;> simp [CharTwo.add_self_eq_zero]

omit [CharP F 2] in
/-- The degrees of the slots of a PCP of individual degree at most `d`. -/
theorem Pcp.IndDeg.slot {P : Pcp L F} {d : ℕ} (h : P.IndDeg d) :
    ∀ (s : Slot L) (i : Fin s.size), (P.slot s).degreeOf i ≤ d := by
  obtain ⟨hA, hB, hO, hW, hLa, hLb, hL, hαR, hαL, hβA, hβB, hβO, hβW, hβLa, hβLb, hβL⟩ := h
  intro s i
  cases s
  · exact hA i
  · exact hB i
  · exact hO i
  · exact hW _ i
  · exact hαR _ i
  · exact hβA _ i
  · exact hβB _ i
  · exact hβO _ i
  · exact hβW _ _ i
  · exact hLa i
  · exact hLb i
  · exact hL _ i
  · exact hαL _ i
  · exact hβLa _ i
  · exact hβLb _ i
  · exact hβL _ _ i

/-! ## The honest PCP of an answer pair -/

variable {ℓV : ℕ} (V : TailoredVerifier ℓV) (n : ℕ)

variable (L) in
/-- **The honest PCP of an answer pair** `(a, b)` at the questions `(x, y)`
(cor:functional_viewpoint_final), for a circuit polynomial `T` and a circuit `Cc` whose formula's
witnesses the readable tables carry: `Induce` of the readable tables of the readable parts and the
linear tables of the linear parts. -/
noncomputable def pairPcp (T : MvPolynomial (Fin L.m) F) (Cc : Circuit) (xq yq : V.Questions n)
    (a b : BitStr) : Pcp L F :=
  induce L T
    (honestR L V n Cc xq yq (a.take ((V.tgame n).lenR xq)) (b.take ((V.tgame n).lenR yq)))
    (honestL L V n xq yq (a.take ((V.tgame n).lenR xq)) (a.drop ((V.tgame n).lenR xq))
      (b.take ((V.tgame n).lenR yq)) (b.drop ((V.tgame n).lenR yq)))

theorem indDeg_pairPcp (T : MvPolynomial (Fin L.m) F) (Cc : Circuit) (xq yq : V.Questions n)
    (a b : BitStr) : (pairPcp L V n T Cc xq yq a b).IndDeg 17 :=
  indDeg_induce _ _ _

/-- **A readable polynomial of the honest PCP depends only on the readable answers.** -/
theorem slot_pairPcp_readable (T : MvPolynomial (Fin L.m) F) (Cc : Circuit)
    (xq yq : V.Questions n) {a a' b b' : BitStr}
    (ha : a.take ((V.tgame n).lenR xq) = a'.take ((V.tgame n).lenR xq))
    (hb : b.take ((V.tgame n).lenR yq) = b'.take ((V.tgame n).lenR yq)) (s : Slot L)
    (hs : s.readable = true) :
    (pairPcp L V n T Cc xq yq a b).slot s = (pairPcp L V n T Cc xq yq a' b').slot s := by
  unfold pairPcp
  rw [ha, hb]
  exact slot_induce_readable _ _ _ _ s hs

theorem toBits_add {N : ℕ} (u w : Fin N → CL.𝔽₂) :
    BinaryPolynomial.xorBits (CL.toBits u) (CL.toBits w) = CL.toBits (u + w) := by
  apply List.ext_getElem (by simp [BinaryPolynomial.xorBits, CL.toBits])
  intro i h1 h2
  simp only [BinaryPolynomial.xorBits, CL.toBits, List.getElem_zipWith, List.getElem_ofFn,
    Pi.add_apply]
  have key : ∀ x y : ZMod 2, (decide (x = 1) ^^ decide (y = 1)) = decide (x + y = 1) := by
    decide
  exact key _ _

theorem honestL_toBits_add (xq yq : V.Questions n) (aR bR : BitStr) {NA NB : ℕ}
    (u₁ u₂ : Fin NA → CL.𝔽₂) (w₁ w₂ : Fin NB → CL.𝔽₂) :
    honestL L V n xq yq aR (CL.toBits (u₁ + u₂)) bR (CL.toBits (w₁ + w₂)) =
      honestL L V n xq yq aR (CL.toBits u₁) bR (CL.toBits w₁) +
        honestL L V n xq yq aR (CL.toBits u₂) bR (CL.toBits w₂) := by
  rw [← toBits_add, ← toBits_add]
  exact honestL_xorBits V n xq yq aR bR (by simp) (by simp)

theorem honestL_toBits_zero (xq yq : V.Questions n) (aR bR : BitStr) (NA NB : ℕ) :
    honestL L V n xq yq aR (CL.toBits (0 : Fin NA → CL.𝔽₂)) bR (CL.toBits (0 : Fin NB → CL.𝔽₂)) =
      0 := by
  have h := honestL_toBits_add (L := L) V n xq yq aR bR (0 : Fin NA → CL.𝔽₂) 0
    (0 : Fin NB → CL.𝔽₂) 0
  rw [add_zero, add_zero] at h
  rw [h, LTables.add_self]

/-- **A linear polynomial of the honest PCP is `F₂`-affine in the linear answers**, the readable
answers fixed. -/
theorem slot_pairPcp_affine (T : MvPolynomial (Fin L.m) F) (Cc : Circuit)
    (xq yq : V.Questions n) {aR bR : BitStr} (haR : aR.length = (V.tgame n).lenR xq)
    (hbR : bR.length = (V.tgame n).lenR yq) {NA NB : ℕ} (u₁ u₂ : Fin NA → CL.𝔽₂)
    (w₁ w₂ : Fin NB → CL.𝔽₂) (s : Slot L) (hs : s.readable = false) :
    (pairPcp L V n T Cc xq yq (aR ++ CL.toBits (u₁ + u₂)) (bR ++ CL.toBits (w₁ + w₂))).slot s +
        (pairPcp L V n T Cc xq yq (aR ++ CL.toBits (0 : Fin NA → CL.𝔽₂))
          (bR ++ CL.toBits (0 : Fin NB → CL.𝔽₂))).slot s =
      (pairPcp L V n T Cc xq yq (aR ++ CL.toBits u₁) (bR ++ CL.toBits w₁)).slot s +
        (pairPcp L V n T Cc xq yq (aR ++ CL.toBits u₂) (bR ++ CL.toBits w₂)).slot s := by
  have tA : ∀ l : BitStr, (aR ++ l).take ((V.tgame n).lenR xq) = aR := fun l => by
    rw [← haR, List.take_left]
  have tB : ∀ l : BitStr, (bR ++ l).take ((V.tgame n).lenR yq) = bR := fun l => by
    rw [← hbR, List.take_left]
  have dA : ∀ l : BitStr, (aR ++ l).drop ((V.tgame n).lenR xq) = l := fun l => by
    rw [← haR, List.drop_left]
  have dB : ∀ l : BitStr, (bR ++ l).drop ((V.tgame n).lenR yq) = l := fun l => by
    rw [← hbR, List.drop_left]
  simp only [pairPcp, tA, tB, dA, dB]
  rw [honestL_toBits_add, honestL_toBits_zero]
  exact slot_induce_affine _ _ _ _ s hs

/-! ## The isolated players' polynomials -/

/-- **Alice's polynomials depend only on her question and answer**, when her answer carries its
readable part and that part fits the table. -/
theorem slot_pairPcp_alice (T T' : MvPolynomial (Fin L.m) F) (Cc Cc' : Circuit)
    (xq yq yq' : V.Questions n) {a b b' : BitStr} (ha : (V.tgame n).lenR xq ≤ a.length)
    (hR : (V.tgame n).lenR xq ≤ 2 ^ L.ℓ) (s : Slot L) (hs : s ∈ slotsOf L .alice) :
    (pairPcp L V n T Cc xq yq a b).slot s = (pairPcp L V n T' Cc' xq yq' a b').slot s := by
  simp only [slotsOf, rOf, lOf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · show encB L.ℓ _ = encB L.ℓ _
    refine encB_congr fun c hc => ?_
    have hlen : ((a.take ((V.tgame n).lenR xq)) ++
        List.replicate (2 ^ L.ℓ - (V.tgame n).lenR xq) false).length = 2 ^ L.ℓ := by
      simp only [List.length_append, List.length_take, List.length_replicate]
      omega
    show (honestA L V n xq yq _ _).getD c false = (honestA L V n xq yq' _ _).getD c false
    rw [honestA, honestA, List.getD_append (a.take ((V.tgame n).lenR xq) ++
        List.replicate (2 ^ L.ℓ - (V.tgame n).lenR xq) false) _ false c (by omega),
      List.getD_append (a.take ((V.tgame n).lenR xq) ++
        List.replicate (2 ^ L.ℓ - (V.tgame n).lenR xq) false) _ false c (by omega)]
  · show encZ L.ℓ _ = encZ L.ℓ _
    refine encZ_congr fun c hc => ?_
    show tbl (2 ^ L.ℓ) _ _ c = tbl (2 ^ L.ℓ) _ _ c
    rw [tbl, tbl, if_pos hc, if_pos hc]

/-- **Bob's polynomials depend only on his question and answer.** -/
theorem slot_pairPcp_bob (T T' : MvPolynomial (Fin L.m) F) (Cc Cc' : Circuit)
    (xq xq' yq : V.Questions n) (a a' b : BitStr) (s : Slot L) (hs : s ∈ slotsOf L .bob) :
    (pairPcp L V n T Cc xq yq a b).slot s = (pairPcp L V n T' Cc' xq' yq a' b).slot s := by
  simp only [slotsOf, rOf, lOf, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [pairPcp, Pcp.slot, induce_gB, honestR] <;> rfl
  · simp only [pairPcp, Pcp.slot, induce_gLb, honestL]
    refine encZ_congr fun c _ => ?_
    show tbl (2 ^ L.ℓ) _ _ (2 ^ L.ℓ + c) = tbl (2 ^ L.ℓ) _ _ (2 ^ L.ℓ + c)
    rw [tbl, tbl, if_neg (by omega), if_neg (by omega)]

/-! ## Accepted answers -/

/-- **An accepted answer pair makes the verifier's programs halt**: otherwise the constraints are
the one that rejects everything. -/
theorem accepts_halts {xq yq : V.Questions n} {a b : BitStr}
    (hacc : (V.tgame n).Accepts xq yq a b) :
    V.LenDefined n (CL.toBits xq) ∧ V.LenDefined n (CL.toBits yq) ∧
      ∃ cs, LpIs V.lp n (CL.toBits xq) (CL.toBits yq) (a.take ((V.tgame n).lenR xq))
        (b.take ((V.tgame n).lenR yq)) cs := by
  by_contra h
  have hc : (V.tgame n).cons xq yq (a.take ((V.tgame n).lenR xq))
      (b.take ((V.tgame n).lenR yq)) = [rejectConstraint
        (V.lenOf n (CL.toBits xq) false + V.lenOf n (CL.toBits xq) true +
          V.lenOf n (CL.toBits yq) false + V.lenOf n (CL.toBits yq) true)] := by
    show V.consOf n _ _ _ _ = _
    rw [TailoredVerifier.consOf, dif_neg h]
  exact not_satisfies_rejectConstraint _ _
    (hacc.2.2 _ (by rw [hc]; exact List.mem_singleton_self _))

/-- **The honest PCP of an accepted answer pair satisfies the thirteen checks identically**
(`identities_honest`), at parameters the lengths fit, for a circuit that describes the output
indicator through the windows within a time `L*` meets. -/
theorem identities_pairPcp (prm : PolyTimeFun ℕ (Unary × Unary)) (hℓ : (prm n).1.length = L.ℓ)
    (hdm : (prm n).2.length = L.dm) {Cc : Circuit} {Tt : ℕ} (hWF : Cc.WellFormed)
    (hin : Cc.inputs = L.nIn) (hm : Cc.inputs + Cc.size = L.m) (xq yq : V.Questions n)
    (hdesc : Cc.DescribesWindows (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r (lstar prm V) n
      (CL.toBits xq) (CL.toBits yq) Tt)
    {a b : BitStr}
    (hT : (lstar prm V).Accepts n (CL.toBits xq) (CL.toBits yq)
        (honestA L V n xq yq (a.take ((V.tgame n).lenR xq)) (b.take ((V.tgame n).lenR yq)))
        (honestB L V n yq (b.take ((V.tgame n).lenR yq))) →
      (lstar prm V).AcceptsWithin n (CL.toBits xq) (CL.toBits yq)
        (honestA L V n xq yq (a.take ((V.tgame n).lenR xq)) (b.take ((V.tgame n).lenR yq)))
        (honestB L V n yq (b.take ((V.tgame n).lenR yq))) Tt)
    (hTlen : 2 ^ L.ℓ + 2 ^ L.oW ≤ Tt)
    (hRx : (V.tgame n).lenR xq ≤ 2 ^ L.ℓ) (hLx : (V.tgame n).lenL xq ≤ 2 ^ L.ℓ)
    (hRy : (V.tgame n).lenR yq ≤ 2 ^ L.ℓ) (hLy : (V.tgame n).lenL yq ≤ 2 ^ L.ℓ)
    (hD : ((V.tgame n).cons xq yq (a.take ((V.tgame n).lenR xq))
        (b.take ((V.tgame n).lenR yq))).length * (2 ^ L.ℓ + 2 ^ L.ℓ) + (2 ^ L.ℓ + 2 ^ L.ℓ) ≤
      2 ^ L.dm)
    (hacc : (V.tgame n).Accepts xq yq a b) :
    (pairPcp L V n (rename (Fin.cast hm) (Cc.finiteArith (F := F))) Cc xq yq a b).Identities
      (rename (Fin.cast hm) Cc.finiteArith) := by
  obtain ⟨hx, hy, hlp⟩ := accepts_halts V n hacc
  have ha := hacc.1
  have hb := hacc.2.1
  have hlx : (V.tgame n).len xq = (V.tgame n).lenR xq + (V.tgame n).lenL xq := rfl
  have hly : (V.tgame n).len yq = (V.tgame n).lenR yq + (V.tgame n).lenL yq := rfl
  refine identities_honest prm V n xq yq hℓ hdm hWF hin hm hdesc hT hTlen hx hy hlp
    (by simp only [List.length_take]; omega) (by simp only [List.length_drop]; omega)
    (by simp only [List.length_take]; omega) (by simp only [List.length_drop]; omega)
    hRx hLx hRy hLy hD ?_
  rw [List.take_append_drop, List.take_append_drop]
  exact hacc

/-! ## At every seed -/

variable (L) in
/-- The circuit polynomial of each seed: the arithmetization of its circuit, on the PCP's
variables. -/
noncomputable def circOf (Cc : V.Questions n → Circuit)
    (hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m) (z : V.Questions n) :
    MvPolynomial (Fin L.m) F :=
  rename (Fin.cast (hm z)) (Cc z).finiteArith

variable (L) in
/-- **The hypotheses of the honest PCPs at every seed**: the parameters fit the lengths and the
constraints of the `n`-th game, and each seed's circuit is well formed, has the PCP's inputs, and
describes the output indicator `L*` through the windows at the seed's question pair, within a
time `L*` meets on the honest strings. -/
structure HonestHyp (prm : PolyTimeFun ℕ (Unary × Unary)) (Cc : V.Questions n → Circuit)
    (Tt : ℕ) : Prop where
  hℓ : (prm n).1.length = L.ℓ
  hdm : (prm n).2.length = L.dm
  wf : ∀ z, (Cc z).WellFormed
  inputs : ∀ z, (Cc z).inputs = L.nIn
  desc : ∀ z, (Cc z).DescribesWindows (L.ℓ + 1) (L.ℓ + 1) (L.oW + 1) L.r (lstar prm V) n
    (CL.toBits ((V.sampler.cl n .alice).eval z)) (CL.toBits ((V.sampler.cl n .bob).eval z)) Tt
  time : ∀ z aR bR,
    (lstar prm V).Accepts n (CL.toBits ((V.sampler.cl n .alice).eval z))
        (CL.toBits ((V.sampler.cl n .bob).eval z))
        (honestA L V n ((V.sampler.cl n .alice).eval z) ((V.sampler.cl n .bob).eval z) aR bR)
        (honestB L V n ((V.sampler.cl n .bob).eval z) bR) →
      (lstar prm V).AcceptsWithin n (CL.toBits ((V.sampler.cl n .alice).eval z))
        (CL.toBits ((V.sampler.cl n .bob).eval z))
        (honestA L V n ((V.sampler.cl n .alice).eval z) ((V.sampler.cl n .bob).eval z) aR bR)
        (honestB L V n ((V.sampler.cl n .bob).eval z) bR) Tt
  hTlen : 2 ^ L.ℓ + 2 ^ L.oW ≤ Tt
  lenR : ∀ x, (V.tgame n).lenR x ≤ 2 ^ L.ℓ
  lenL : ∀ x, (V.tgame n).lenL x ≤ 2 ^ L.ℓ
  cons : ∀ x y aR bR, aR.length ≤ (V.tgame n).lenR x → bR.length ≤ (V.tgame n).lenR y →
    ((V.tgame n).cons x y aR bR).length * (2 ^ L.ℓ + 2 ^ L.ℓ) + (2 ^ L.ℓ + 2 ^ L.ℓ) ≤ 2 ^ L.dm

variable {V n} in
/-- **At every seed, the honest PCP of an accepted answer pair satisfies the checks
identically.** -/
theorem HonestHyp.identities {prm : PolyTimeFun ℕ (Unary × Unary)} {Cc : V.Questions n → Circuit}
    {Tt : ℕ} (H : HonestHyp L V n prm Cc Tt) (hm : ∀ z, (Cc z).inputs + (Cc z).size = L.m)
    (z : V.Questions n) {a b : BitStr}
    (hacc : (V.tgame n).Accepts ((V.sampler.cl n .alice).eval z) ((V.sampler.cl n .bob).eval z)
      a b) :
    (pairPcp L V n (circOf L V n Cc hm z : MvPolynomial (Fin L.m) F) (Cc z)
      ((V.sampler.cl n .alice).eval z) ((V.sampler.cl n .bob).eval z) a b).Identities
      (circOf L V n Cc hm z) :=
  identities_pairPcp V n prm H.hℓ H.hdm (H.wf z) (H.inputs z) (hm z) _ _ (H.desc z) (H.time z _ _)
    H.hTlen (H.lenR _) (H.lenL _) (H.lenR _) (H.lenL _) (H.cons _ _ _ _ (List.length_take_le _ _) (List.length_take_le _ _)) hacc

end MIPRE.Tailored.AnsRed

end


