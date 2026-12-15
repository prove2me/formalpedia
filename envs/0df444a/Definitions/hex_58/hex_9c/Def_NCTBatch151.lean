-- Prove2me | Definitions.hex_58.hex_9c.Def_NCTBatch151
-- name    : NCTBatch151
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:37:34.717203+00:00
-- url     : https://prove2.me/theorems/589c5dea-dffd-5b40-800d-6c7b88b18fca
-- title:
--   Circuit and tableau sizes for the succinct description
-- statement:
--   The checking circuit and the length of a computation tableau determine the parameters of the description. Boundary conditions specify where the answer tapes and the computation terminate.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/TM/CookLevin/FieldProg.lean
--   Companion modules in the same revision include MIPRE.TM.CookLevin.Params, MIPRE.TM.CookLevin.AnsEnd, MIPRE.TM.CookLevin.Index, MIPRE.TM.CookLevin.Describer, MIPRE.TM.CookLevin.LayoutProg.

import Mathlib.Data.Nat.Bitwise
import Definitions.hex_e5.hex_42.Def_NCTBatch135
import Definitions.hex_00.hex_7c.Def_NCTBatch073
import Definitions.hex_5d.hex_b1.Def_NCTBatch104
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_37.hex_6d.Def_NCTBatch090

/- MIPRE.TM.CookLevin.Params -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The parameters of the describer: the check circuit and the tableau length

Two constants and one choice.

* `chk` is the check circuit of the interpreter machine: the truth-table circuit
  (`Fml.table`) of its local check predicate `checkPred U 1`, of `winCard 7 6 Sym Ctl` inputs
  and at most `7 · 2 ^ winCard` gates — an enormous constant, exactly as the paper's
  `lem:pack-check-size`, and formally harmless. `chk_isCheckCircuit` is the hypothesis of
  `lem:correct-tableau`; `Gc` is its gate count.
* `eOf T σ = 5 (⌈log T⌉ + ⌈log σ⌉) + 24` is the exponent of the tableau length: under the
  validity hypotheses and `|a|, |b| ≤ T`, the accepting run of `U` is shorter than
  `2 ^ eOf T σ` (`runBound_le_two_pow`), so the tableau of `Sof (eOf T σ)` steps is long
  enough. The bound comes from an explicit fifth-power majorant of `runBound`
  (`runBound_le`) (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost

/-! ## The check circuit -/

open Classical in
/-- The local check predicate of the interpreter machine as a Boolean function of the window
bits, in the canonical order. -/
noncomputable def chkFun (x : Fin (winCard 7 6 Sym Ctl) → Bool) : Bool :=
  decide (checkPred U Sym.one fun wv => x (Fintype.equivFin _ wv))

/-- **The check circuit of the interpreter machine**: a truth-table circuit of `chkFun`,
taken from `Fml.exists_circuit`. It is never unfolded: its defining term mentions
`Fintype.card (WinVar 7 6 Sym Ctl)`, whose evaluation does not terminate in practice. -/
noncomputable def chk : Circuit := (Fml.exists_circuit (winCard 7 6 Sym Ctl) chkFun).choose

theorem chk_spec : chk.WellFormed ∧ chk.inputs = winCard 7 6 Sym Ctl ∧
    chk.size ≤ 7 * 2 ^ winCard 7 6 Sym Ctl ∧
    ∀ x : Fin (winCard 7 6 Sym Ctl) → Bool, chk.evalBits (List.ofFn x) = chkFun x :=
  (Fml.exists_circuit (winCard 7 6 Sym Ctl) chkFun).choose_spec

/-- The number of gates of the check circuit. -/
noncomputable def Gc : ℕ := chk.gates.length

theorem chk_wellFormed : chk.WellFormed := chk_spec.1

theorem chk_inputs : chk.inputs = winCard 7 6 Sym Ctl := chk_spec.2.1

theorem chk_refsLt : chk.RefsLt := chk_wellFormed.refsLt

theorem chk_inputsLt : chk.InputsLt := chk_wellFormed.inputsLt

theorem chk_gates_ne : chk.gates ≠ [] := chk_wellFormed.nonempty

/-- The check circuit computes the local check predicate: the hypothesis of the correctness
of the tableau (`IsCheckCircuit`, `lem:correct-tableau`). -/
theorem chk_isCheckCircuit : IsCheckCircuit U Sym.one chk := by
  classical
  intro win
  have h := chk_spec.2.2.2 fun n => win ((Fintype.equivFin (WinVar 7 6 Sym Ctl)).symm n)
  rw [show (List.ofFn fun n => win ((Fintype.equivFin (WinVar 7 6 Sym Ctl)).symm n)) = winBits win
    from rfl] at h
  rw [h, chkFun, decide_eq_true_iff]
  have hfun : (fun wv : WinVar 7 6 Sym Ctl =>
      win ((Fintype.equivFin (WinVar 7 6 Sym Ctl)).symm
        ((Fintype.equivFin (WinVar 7 6 Sym Ctl)) wv))) = win := by
    funext wv
    rw [Equiv.symm_apply_apply]
  rw [hfun]

/-! ## The tableau length -/

/-- `a ≤ c · M ^ i` and `b ≤ d · M ^ j` give `a · b ≤ c d · M ^ (i + j)`. -/
theorem mul_le_mul_pow {a b c d i j M : ℕ} (ha : a ≤ c * M ^ i) (hb : b ≤ d * M ^ j) :
    a * b ≤ c * d * M ^ (i + j) := by
  calc a * b ≤ c * M ^ i * (d * M ^ j) := Nat.mul_le_mul ha hb
    _ = c * d * M ^ (i + j) := by ring

/-- Raising the exponent of a majorant. -/
theorem le_mul_pow_of_le {a c i j M : ℕ} (hM : 1 ≤ M) (h : a ≤ c * M ^ i) (hij : i ≤ j) :
    a ≤ c * M ^ j :=
  h.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hM hij))

section RunBound

variable (D : Prog) (n T Q σ : ℕ) (x y a b : BitStr)

/-- **A fifth-power majorant of the run bound of the interpreter machine** under the validity
hypotheses and `|a|, |b| ≤ T`. -/
theorem runBound_le (hV : Valid D n T Q σ x y) (ha : a.length ≤ T) (hb : b.length ≤ T) :
    runBound D n x y a b T ≤ 400000 * (T + σ + 1) ^ 5 := by
  set M := T + σ + 1 with hM
  clear_value M
  have h1 : 1 ≤ M := by omega
  have hM1 : M ^ 1 = M := pow_one M
  have hTM : T ≤ 1 * M ^ 1 := by rw [hM1]; omega
  have hσM : σ ≤ 1 * M ^ 1 := by rw [hM1]; omega
  -- the sizes of the pieces of the input
  have hD : esize D ≤ 1 * M ^ 1 := by rw [hM1]; have := hV.size_le; omega
  have hn : esize n ≤ 3 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_nat_le n
    have h3 := hV.logn_le
    omega
  have hx : esize x ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le x
    have h3 := hV.x_le
    have h4 := hV.q_le
    omega
  have hy : esize y ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le y
    have h3 := hV.y_le
    have h4 := hV.q_le
    omega
  have hae : esize a ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le a
    omega
  have hbe : esize b ≤ 5 * M ^ 1 := by
    rw [hM1]
    have h2 := esize_bitStr_le b
    omega
  -- the value bound
  have hV0 : V0 n x y a b T ≤ 27 * M ^ 1 := by
    rw [hM1] at hTM hn hx hy hae hbe ⊢
    show max (esize (n, x, y, a, b)) T ≤ 27 * M
    have he : esize (n, x, y, a, b) = esize n + esize x + esize y + esize a + esize b + 4 := by
      simp only [esize_prod]; omega
    omega
  have hL : 1 + 2 * T ≤ 3 * M ^ 1 := by rw [hM1]; omega
  -- the size bound along the run
  have hZ0 : Z0 D n x y a b T ≤ 231 * M ^ 3 := by
    show szBound (V0 n x y a b T) (1 + 2 * T) (esize D) T ≤ _
    have e1 : (1 + 2 * T) * V0 n x y a b T ≤ 81 * M ^ 2 := by
      have := mul_le_mul_pow hL hV0
      norm_num at this
      exact this
    have hin : V0 n x y a b T + esize D + (1 + 2 * T) * V0 n x y a b T + (1 + 2 * T) + 4
        ≤ 116 * M ^ 2 := by
      have h4 : (4 : ℕ) ≤ 4 * M ^ 2 := by
        have : (1 : ℕ) ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      have hV0' : V0 n x y a b T ≤ 27 * M ^ 2 := le_mul_pow_of_le h1 hV0 (by omega)
      have hD' : esize D ≤ 1 * M ^ 2 := le_mul_pow_of_le h1 hD (by omega)
      have hL' : 1 + 2 * T ≤ 3 * M ^ 2 := le_mul_pow_of_le h1 hL (by omega)
      omega
    have e2 : T * (V0 n x y a b T + esize D + (1 + 2 * T) * V0 n x y a b T + (1 + 2 * T) + 4)
        ≤ 116 * M ^ 3 := by
      have h := mul_le_mul_pow hTM hin
      norm_num at h
      exact h
    have hV0' : V0 n x y a b T ≤ 27 * M ^ 3 := le_mul_pow_of_le h1 hV0 (by omega)
    have hD' : esize D ≤ 1 * M ^ 3 := le_mul_pow_of_le h1 hD (by omega)
    have hL' : 1 + 2 * T ≤ 3 * M ^ 3 := le_mul_pow_of_le h1 hL (by omega)
    have e1' : (1 + 2 * T) * V0 n x y a b T ≤ 81 * M ^ 3 := le_mul_pow_of_le h1 e1 (by omega)
    have h2 : (2 : ℕ) ≤ 2 * M ^ 3 := by
      have : (1 : ℕ) ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    have h1' : (1 : ℕ) ≤ 1 * M ^ 3 := by
      have : (1 : ℕ) ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
      omega
    show (V0 n x y a b T + esize D + 2) + ((1 + 2 * T) * V0 n x y a b T + (1 + 2 * T)) +
      T * (V0 n x y a b T + esize D + (1 + 2 * T) * V0 n x y a b T + (1 + 2 * T) + 4) + 1 ≤ _
    omega
  -- the per-step bound
  have hxl : 3 * T * Z0 D n x y a b T ≤ 693 * M ^ 4 := by
    have h3T : 3 * T ≤ 3 * M ^ 1 := by rw [hM1]; omega
    have := mul_le_mul_pow h3T hZ0
    norm_num at this
    exact this
  have hstep : stepB (Z0 D n x y a b T) (3 * T * Z0 D n x y a b T) ≤ 100000 * M ^ 4 := by
    show 100 * (Z0 D n x y a b T + 3 * T * Z0 D n x y a b T + 1) + Z0 D n x y a b T + 30 ≤ _
    have hZ0' : Z0 D n x y a b T ≤ 231 * M ^ 4 := le_mul_pow_of_le h1 hZ0 (by omega)
    have h30 : (31 : ℕ) ≤ 31 * M ^ 4 := by
      have : (1 : ℕ) ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
      omega
    omega
  have hmain : 3 * T * stepB (Z0 D n x y a b T) (3 * T * Z0 D n x y a b T) ≤ 300000 * M ^ 5 := by
    have h3T : 3 * T ≤ 3 * M ^ 1 := by rw [hM1]; omega
    have := mul_le_mul_pow h3T hstep
    norm_num at this
    exact this
  -- the initialization
  have hinit : initBound D n x y a b T ≤ 73 * M ^ 1 := by
    rw [hM1] at hTM hD hn hx hy ⊢
    show 3 * T + 8 * (a.length + b.length) + (S D.toData).length + (S (encode n)).length +
      (S (encode x)).length + (S (encode y)).length + 40 ≤ 73 * M
    rw [length_S, length_S, length_S, length_S]
    have e1 : D.toData.size = esize D := rfl
    have e2 : (encode n : Data).size = esize n := rfl
    have e3 : (encode x : Data).size = esize x := rfl
    have e4 : (encode y : Data).size = esize y := rfl
    omega
  -- putting it together
  have hinit' : initBound D n x y a b T ≤ 73 * M ^ 5 := le_mul_pow_of_le h1 hinit (by omega)
  have hV0'' : V0 n x y a b T ≤ 27 * M ^ 5 := le_mul_pow_of_le h1 hV0 (by omega)
  have h16 : (16 : ℕ) ≤ 16 * M ^ 5 := by
    have : (1 : ℕ) ≤ M ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  show initBound D n x y a b T + 3 * T * stepB (Z0 D n x y a b T) (3 * T * Z0 D n x y a b T) +
    V0 n x y a b T + 16 ≤ _
  omega

end RunBound

/-- The exponent of the tableau length: `5 (⌈log T⌉ + ⌈log σ⌉) + 24`. -/
def eOf (T σ : ℕ) : ℕ := 5 * Nat.size T + 5 * Nat.size σ + 24

theorem sum_le_two_pow (T σ : ℕ) : T + σ + 1 ≤ 2 ^ (Nat.size T + Nat.size σ + 1) := by
  have hT := Nat.lt_size_self T
  have hσ := Nat.lt_size_self σ
  have h1 : (2 : ℕ) ^ Nat.size T ≤ 2 ^ (Nat.size T + Nat.size σ) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (2 : ℕ) ^ Nat.size σ ≤ 2 ^ (Nat.size T + Nat.size σ) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (2 : ℕ) ^ (Nat.size T + Nat.size σ + 1) = 2 ^ (Nat.size T + Nat.size σ) * 2 := by ring
  omega

/-- **The run of the interpreter machine fits in the tableau**: under the validity hypotheses
and `|a|, |b| ≤ T`, its accepting run is at most `Sof (eOf T σ)` steps. -/
theorem runBound_le_two_pow (D : Prog) (n T Q σ : ℕ) (x y a b : BitStr)
    (hV : Valid D n T Q σ x y) (ha : a.length ≤ T) (hb : b.length ≤ T) :
    runBound D n x y a b T ≤ Sof (eOf T σ) := by
  have h1 := runBound_le D n T Q σ x y a b hV ha hb
  have h2 := sum_le_two_pow T σ
  have h3 : (T + σ + 1) ^ 5 ≤ (2 ^ (Nat.size T + Nat.size σ + 1)) ^ 5 :=
    Nat.pow_le_pow_left h2 5
  have h4 : (2 ^ (Nat.size T + Nat.size σ + 1)) ^ 5 = 2 ^ (5 * Nat.size T + 5 * Nat.size σ + 5) := by
    rw [← pow_mul]
    ring_nf
  have h5 : (400000 : ℕ) ≤ 2 ^ 19 := by norm_num
  calc runBound D n x y a b T ≤ 400000 * (T + σ + 1) ^ 5 := h1
    _ ≤ 2 ^ 19 * 2 ^ (5 * Nat.size T + 5 * Nat.size σ + 5) := by
        rw [← h4]; exact Nat.mul_le_mul h5 h3
    _ = 2 ^ (5 * Nat.size T + 5 * Nat.size σ + 24) := by rw [← pow_add]; ring_nf
    _ = Sof (eOf T σ) := by rw [Sof, eOf]

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.AnsEnd -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The answer tapes end at `T`

Two clauses beyond the tableau: the cell at position `T + 3` of each of the two free tapes
holds the blank. They are what makes the soundness direction of the describer give answers of
length at most `T`: the free-tape clauses force the blanks of a free tape to be trailing
(`freeClauses`), so a blank at `T + 3` bounds the string read off the time-`0` row by `T`
(`freeLen`, `Sound.lean`). An accepting run on answers of length at most `T` satisfies them,
so they cost the completeness direction nothing.

`tableauPlus` is the tableau together with them, `tableauPlusF` the formula, and
`eval_tableauPlusF` its exactness (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

variable (e G T : ℕ)

/-- The two clauses: the cell at position `T + 3` of a free tape holds the blank. -/
def ansEndClauses : Cnf3 (TabVar 7 6 Sym Ctl (Sof e) G) :=
  {c | ∃ (j : Fin 7) (p : Pos (Sof e)), ((j : ℕ) = 5 ∨ (j : ℕ) = 6) ∧ (p : ℕ) = T + 3 ∧
    c = unit (.cell 0 (.inl j) p .blank) true}

/-- The candidate is one of the two answer-end clauses. -/
def AnsEnd (c : Cand) : Prop :=
  UnitCell e c ∧ SameSigns c ∧ c.F₁.t = 0 ∧ (c.F₁.d = 5 ∨ c.F₁.d = 6) ∧ c.F₁.p = T + 3 ∧
    c.F₁.v = 5 ∧ c.s₁ = true

theorem ansEnd_iff (c : Cand) :
    AnsEnd e T c ↔ ∃ cl ∈ ansEndClauses e G T, c.Dec e G cl := by
  constructor
  · rintro ⟨hu, hss, ht, hd, hp, hv, hs⟩
    obtain ⟨t, d, p, v, hdec⟩ := exists_cell e G hu.1
    obtain ⟨-, htt, hdd, hpp, hvv⟩ := (decodeVar_cell_iff e G _ t d p v).mp hdec
    have ht0 : t = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst ht0
    obtain ⟨j, rfl⟩ := (tapeCode_lt_seven_iff d).mp (by rw [← hdd]; omega)
    have hvb : v = .blank := symCode_inj.mp (by rw [← hvv, hv]; rfl)
    subst hvb
    refine ⟨_, ⟨j, p, ?_, ?_, rfl⟩, (dec_unit_cell e G c _ _ _ _ _).mpr ⟨hdec, hu, hs, hss⟩⟩
    · rw [tapeCode_inl] at hdd; omega
    · omega
  · rintro ⟨_, ⟨j, p, hj, hp, rfl⟩, hdec⟩
    obtain ⟨hdec', hu, hs, hss⟩ := (dec_unit_cell e G c _ _ _ _ _).mp hdec
    obtain ⟨-, htt, hdd, hpp, hvv⟩ := (decodeVar_cell_iff e G _ _ _ p .blank).mp hdec'
    refine ⟨hu, hss, by rw [htt, Fin.val_zero], ?_, by rw [hpp, hp], by rw [hvv]; rfl, hs⟩
    rw [hdd, tapeCode_inl]
    exact hj

/-- The tableau together with the two answer-end clauses: the clause set the describer
describes. -/
noncomputable def tableauPlus (fixed : Fin 7 → Option (List Sym)) (chk : Circuit) :
    Cnf3 (TabVar 7 6 Sym Ctl (Sof e) chk.gates.length) :=
  tableau U Sym.zero Sym.one (Sof e) fixed chk ∪ ansEndClauses e chk.gates.length T

/-! ## As a formula -/

/-- `AnsEnd`. -/
def ansEndF (C : CandF) : Fml :=
  andList [unitCellF e C, sameSignsF C, tZeroF e C.A₁,
    or (eqConst C.A₁.d (nbits 4 5)) (eqConst C.A₁.d (nbits 4 6)),
    eqConst C.A₁.p (nbits (W e) (T + 3)), eqConst C.A₁.v (nbits 3 5), C.σ₁]

theorem eval_ansEndF {C : CandF} (hC : C.Lengths e G) (x : ℕ → Bool) (hT : T + 3 < 2 ^ W e) :
    (ansEndF e T C).eval x = true ↔ AnsEnd e T (evalCand C x) := by
  rw [ansEndF, eval_andList₇, eval_unitCellF e G hC, eval_sameSignsF, eval_tZeroF e G hC.A₁,
    eval_or_iff, eval_eqN hC.A₁.d (by norm_num), eval_eqN hC.A₁.d (by norm_num),
    eval_eqN hC.A₁.p hT, eval_eqN hC.A₁.v (by norm_num)]
  rfl

theorem InputsLt.ansEndF {n : ℕ} {C : CandF} (hC : C.InputsLt n) : (ansEndF e T C).InputsLt n :=
  InputsLt.andList _ (InputsLt.list_cons (InputsLt.unitCellF e hC)
    (InputsLt.list_cons (InputsLt.sameSignsF hC) (InputsLt.list_cons (InputsLt.tZeroF e hC.A₁)
    (InputsLt.list_cons (InputsLt.or' (InputsLt.eqConst _ hC.A₁.d) (InputsLt.eqConst _ hC.A₁.d))
    (InputsLt.list_cons (InputsLt.eqConst _ hC.A₁.p) (InputsLt.list_cons (InputsLt.eqConst _ hC.A₁.v)
    (InputsLt.list_cons hC.σ₁ InputsLt.list_nil)))))))

/-- The formula of the whole clause set. -/
noncomputable def tableauPlusF (tabs : List (ℕ × Fml)) (frees : List ℕ) (tpls : List (List NTpl))
    (C : CandF) : Fml :=
  or (tableauF e G tabs frees tpls C) (ansEndF e T C)

/-- **The describer's formula is exact**: it accepts a candidate iff the candidate decodes to
a clause of `tableauPlus`. -/
theorem eval_tableauPlusF {fixed : Fin 7 → Option (List Sym)} {tabs : List (ℕ × Fml)}
    {frees : List ℕ} {C : CandF} (hC : C.Lengths e chk.gates.length) (x : ℕ → Bool)
    (ht : TapeSpec e C.A₁ fixed tabs) (hf : FreeSpec fixed frees) (hT : T + 3 < 2 ^ W e) :
    (tableauPlusF e chk.gates.length T tabs frees (tplsOf chk.gates.length chk) C).eval x = true ↔
      ∃ cl ∈ tableauPlus e T fixed chk, (evalCand C x).Dec e chk.gates.length cl := by
  rw [tableauPlusF, eval_or_iff,
    eval_tableauF e chk.gates.length hC x ht hf chk rfl chk_refsLt chk_inputsLt chk_inputs
      chk_gates_ne,
    eval_ansEndF e chk.gates.length T hC x hT, ansEnd_iff e chk.gates.length T, tableauPlus,
    exists_mem_union]

theorem InputsLt.tableauPlusF {n : ℕ} (tabs : List (ℕ × Fml)) (htabs : ∀ jv ∈ tabs, jv.2.InputsLt n)
    (frees : List ℕ) (tpls : List (List NTpl)) {C : CandF} (hC : C.InputsLt n) :
    (tableauPlusF e G T tabs frees tpls C).InputsLt n :=
  InputsLt.or' (InputsLt.tableauF e G tabs htabs frees tpls hC) (InputsLt.ansEndF e T hC)

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Index -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The canonical index of a tableau variable

`idxOf e G T v` is the index of the variable `v` in the described 3SAT formula: the *answer
index* `j < 4T` for a cell of one of the two free tapes inside the answer block — tape `5`
for `j < 2T` and tape `6` otherwise, position `r / 2 + 3` for `r = j mod 2T`, the value `1`
for `r` odd and the blank for `r` even — and the structured index (`encodeVar`) for every
other variable. So the first `4T` variables of the formula are exactly the two answer blocks,
which is what item 1 of `thm:succinct-sat` needs, and `decodeVar_fieldsOf_idxOf` says that
decoding the canonical index returns the variable. `decodeVar_ans` is the other half: every
index below `4T` decodes to the answer variable it stands for
(`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost

/-! ## Reading an index built from a number -/

theorem getD_bitsOfNat {w : ℕ} (n : ℕ) {i : ℕ} (hi : i < w) :
    (bitsOfNat w n).getD i false = n.testBit i := by
  rw [bitsOfNat, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]
  rfl

theorem bitField_bitsOfNat_zero (w n k : ℕ) (hk : k ≤ w) :
    bitField (bitsOfNat w n) 0 k = n % 2 ^ k := by
  rw [bitField, List.drop_zero, bitsVal_take, bitsVal_bitsOfNat,
    Nat.mod_mod_of_dvd n (pow_dvd_pow 2 hk)]

/-! ## The answer variables -/

variable (e G T : ℕ)

/-- The offset of an answer index inside its block. -/
def rOf (j : ℕ) : ℕ := if j < 2 * T then j else j - 2 * T

/-- The tape code of an answer index: `5` for the first block, `6` for the second. -/
def tapeIdx (j : ℕ) : ℕ := if j < 2 * T then 5 else 6

/-- The cell value of an answer index: `1` for an odd offset, the blank for an even one. -/
def valOf (j : ℕ) : CellVal Sym := if rOf T j % 2 = 1 then .sym .one else .blank

theorem tapeIdx_lt (j : ℕ) : tapeIdx T j < 7 := by unfold tapeIdx; split_ifs <;> omega

theorem rOf_lt (j : ℕ) (hj : j < 4 * T) : rOf T j < 2 * T := by
  unfold rOf; split_ifs <;> omega

/-- `4T` fits below the flag bit. -/
theorem four_T_le_flag (hT : T ≤ Sof e) : 4 * T ≤ 2 ^ flagOff e G := by
  have h1 : (4 : ℕ) * 2 ^ e = 2 ^ (e + 2) := by rw [pow_add]; ring
  have h2 : (2 : ℕ) ^ (e + 2) ≤ 2 ^ flagOff e G :=
    Nat.pow_le_pow_right (by omega) (by unfold flagOff W; omega)
  have h3 : 4 * T ≤ 4 * 2 ^ e := by
    have : T ≤ 2 ^ e := by rw [Sof] at hT; exact hT
    omega
  omega

theorem flag_lt_m : flagOff e G < mOf e G := by unfold flagOff mOf; omega

/-- **Every index below `4T` decodes to the answer variable it stands for.** -/
theorem decodeVar_ans (hT : T ≤ Sof e) {j : ℕ} (hj : j < 4 * T) :
    ∃ (jt : Fin 7) (p : Pos (Sof e)), (jt : ℕ) = tapeIdx T j ∧ (p : ℕ) = rOf T j / 2 + 3 ∧
      decodeVar e G (fieldsOf e G T (bitsOfNat (mOf e G) j)) =
        some (.cell 0 (.inl jt) p (valOf T j)) := by
  have hfl := four_T_le_flag e G T hT
  have hflm := flag_lt_m e G
  have hW := numCells_lt_two_pow_W e
  have hr : rOf T j < 2 * T := rOf_lt T j hj
  have hrd : rOf T j / 2 ≤ Sof e := by omega
  have hnc : numCells (Sof e) = 2 * Sof e + 7 := rfl
  -- the flag bit is clear
  have hflag : (bitsOfNat (mOf e G) j).getD (flagOff e G) false = false := by
    rw [getD_bitsOfNat _ hflm]
    exact Nat.testBit_eq_false_of_lt (by omega : j < 2 ^ flagOff e G)
  -- the value of the low bits
  have hj' : bitField (bitsOfNat (mOf e G) j) 0 (flagOff e G) = j := by
    rw [bitField_bitsOfNat_zero _ _ _ (by omega), Nat.mod_eq_of_lt (by omega)]
  -- the fields
  have hF : fieldsOf e G T (bitsOfNat (mOf e G) j) =
      { flag := false, tag := 0, t := 0, d := tapeIdx T j, p := (rOf T j / 2 + 3) % 2 ^ W e,
        v := if rOf T j % 2 = 1 then 1 else 5, q := 0, js := fun _ => 0, g := 0,
        ansOk := decide (j < 4 * T) } := by
    simp only [fieldsOf, hflag, Bool.false_eq_true, if_false, hj', rOf, tapeIdx]
    rfl
  have hp : (rOf T j / 2 + 3) % 2 ^ W e = rOf T j / 2 + 3 := Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨tapeIdx T j, tapeIdx_lt T j⟩, ⟨rOf T j / 2 + 3, by omega⟩, rfl, rfl, ?_⟩
  rw [hF]
  simp only [decodeVar, Bool.false_eq_true, if_false, hp]
  rw [if_pos ⟨by simp [hj], trivial, trivial⟩, dif_pos ⟨tapeIdx_lt T j, by omega⟩]
  have hv : symOfCode (if rOf T j % 2 = 1 then 1 else 5) = some (valOf T j) := by
    unfold valOf
    split_ifs <;> rfl
  rw [hv]

/-! ## The canonical index -/

/-- The cell is an *answer cell*: at time `0` on a free tape, inside the answer block, holding
`1` or the blank. -/
def IsAnsCell (T : ℕ) (t : Fin (Sof e + 1)) (d : Tape 7 6) (p : Pos (Sof e)) (v : CellVal Sym) :
    Prop :=
  (t : ℕ) = 0 ∧ (tapeCode d = 5 ∨ tapeCode d = 6) ∧ 3 ≤ (p : ℕ) ∧ (p : ℕ) - 3 < T ∧
    (v = .blank ∨ v = .sym .one)

instance (T : ℕ) (t : Fin (Sof e + 1)) (d : Tape 7 6) (p : Pos (Sof e)) (v : CellVal Sym) :
    Decidable (IsAnsCell e T t d p v) := by unfold IsAnsCell; infer_instance

/-- The answer index of an answer cell. -/
def ansIdx (T : ℕ) (d : Tape 7 6) (p : Pos (Sof e)) (v : CellVal Sym) : ℕ :=
  (if tapeCode d = 5 then 0 else 2 * T) + 2 * ((p : ℕ) - 3) + (if v = .sym .one then 1 else 0)

/-- The canonical index of a tableau variable: the answer index for an answer cell, the
structured index (`encodeVar`) otherwise. -/
noncomputable def idxOf : TabVar 7 6 Sym Ctl (Sof e) G → ℕ
  | .cell t d p v =>
      if IsAnsCell e T t d p v then ansIdx e T d p v else bitsVal (encodeVar e G (.cell t d p v))
  | .head t d p => bitsVal (encodeVar e G (.head t d p))
  | .state t q => bitsVal (encodeVar e G (.state t q))
  | .emitOne t => bitsVal (encodeVar e G (.emitOne t))
  | .emitBad t => bitsVal (encodeVar e G (.emitBad t))
  | .emitted t => bitsVal (encodeVar e G (.emitted t))
  | .aux t js g => bitsVal (encodeVar e G (.aux t js g))

theorem bitsVal_encodeVar_lt (v : TabVar 7 6 Sym Ctl (Sof e) G) :
    bitsVal (encodeVar e G v) < 2 ^ mOf e G := by
  have := bitsVal_lt (encodeVar e G v)
  rwa [length_encodeVar] at this

theorem ansIdx_lt (hT : T ≤ Sof e) {t : Fin (Sof e + 1)} {d : Tape 7 6} {p : Pos (Sof e)}
    {v : CellVal Sym} (h : IsAnsCell e T t d p v) : ansIdx e T d p v < 4 * T := by
  obtain ⟨-, -, -, hpT, -⟩ := h
  unfold ansIdx
  split_ifs <;> omega

theorem idxOf_lt (hT : T ≤ Sof e) (v : TabVar 7 6 Sym Ctl (Sof e) G) :
    idxOf e G T v < 2 ^ mOf e G := by
  have hfl := four_T_le_flag e G T hT
  have h2 : (2 : ℕ) ^ flagOff e G < 2 ^ mOf e G :=
    Nat.pow_lt_pow_right (by omega) (flag_lt_m e G)
  cases v with
  | cell t d p v =>
    rw [idxOf]
    split_ifs with h
    · have := ansIdx_lt e T hT h
      omega
    · exact bitsVal_encodeVar_lt e G _
  | head t d p => exact bitsVal_encodeVar_lt e G _
  | state t q => exact bitsVal_encodeVar_lt e G _
  | emitOne t => exact bitsVal_encodeVar_lt e G _
  | emitBad t => exact bitsVal_encodeVar_lt e G _
  | emitted t => exact bitsVal_encodeVar_lt e G _
  | aux t js g => exact bitsVal_encodeVar_lt e G _

theorem decodeVar_fieldsOf_bitsVal (v : TabVar 7 6 Sym Ctl (Sof e) G) :
    decodeVar e G (fieldsOf e G T (bitsOfNat (mOf e G) (bitsVal (encodeVar e G v)))) = some v := by
  rw [show mOf e G = (encodeVar e G v).length from (length_encodeVar e G v).symm,
    bitsOfNat_bitsVal, decodeVar_encodeVar]

/-- **Decoding the canonical index returns the variable.** -/
theorem decodeVar_fieldsOf_idxOf (hT : T ≤ Sof e) (v : TabVar 7 6 Sym Ctl (Sof e) G) :
    decodeVar e G (fieldsOf e G T (bitsOfNat (mOf e G) (idxOf e G T v))) = some v := by
  cases v with
  | cell t d p v =>
    rw [idxOf]
    split_ifs with h
    · obtain ⟨ht, hd, hp3, hpT, hv⟩ := h
      have hj : ansIdx e T d p v < 4 * T := ansIdx_lt e T hT ⟨ht, hd, hp3, hpT, hv⟩
      obtain ⟨jt, p', hjt, hp', hdec⟩ := decodeVar_ans e G T hT hj
      rw [hdec]
      have hpar : (if v = CellVal.sym Sym.one then 1 else 0) < 2 := by split_ifs <;> omega
      have hlt : (ansIdx e T d p v < 2 * T) ↔ tapeCode d = 5 := by
        unfold ansIdx
        constructor
        · intro hle
          by_contra hne
          rw [if_neg hne] at hle
          omega
        · intro h5
          rw [if_pos h5]
          omega
      have hr : rOf T (ansIdx e T d p v) = 2 * ((p : ℕ) - 3) +
          (if v = CellVal.sym Sym.one then 1 else 0) := by
        unfold rOf
        by_cases h5 : tapeCode d = 5
        · rw [if_pos (hlt.mpr h5)]
          unfold ansIdx
          rw [if_pos h5]
          omega
        · rw [if_neg (by simp only [hlt]; exact h5)]
          unfold ansIdx
          rw [if_neg h5]
          omega
      have hti : tapeIdx T (ansIdx e T d p v) = tapeCode d := by
        unfold tapeIdx
        by_cases h5 : tapeCode d = 5
        · rw [if_pos (hlt.mpr h5), h5]
        · rw [if_neg (by simp only [hlt]; exact h5)]
          rcases hd with h | h
          · exact absurd h h5
          · exact h.symm
      have hd' : (.inl jt : Tape 7 6) = d := by
        have hjt' : (jt : ℕ) = tapeCode d := by rw [hjt, hti]
        rw [tape_eq_inl_of_lt d (by rw [← hjt']; exact jt.isLt)]
        congr 1
        exact Fin.ext hjt'
      have hp'' : p' = p := by
        apply Fin.ext
        rw [hp', hr]
        omega
      have hvv : valOf T (ansIdx e T d p v) = v := by
        unfold valOf
        rw [hr]
        rcases hv with rfl | rfl
        · rw [if_neg (by simp)]
        · rw [if_pos (by simp)]
      have ht0 : (0 : Fin (Sof e + 1)) = t := Fin.ext (by simp [ht])
      rw [hd', hp'', hvv, ht0]
    · exact decodeVar_fieldsOf_bitsVal e G T _
  | head t d p => exact decodeVar_fieldsOf_bitsVal e G T _
  | state t q => exact decodeVar_fieldsOf_bitsVal e G T _
  | emitOne t => exact decodeVar_fieldsOf_bitsVal e G T _
  | emitBad t => exact decodeVar_fieldsOf_bitsVal e G T _
  | emitted t => exact decodeVar_fieldsOf_bitsVal e G T _
  | aux t js g => exact decodeVar_fieldsOf_bitsVal e G T _

/-- The canonical index of the answer variable of `j` is `j`. -/
theorem idxOf_ans (hT : T ≤ Sof e) {j : ℕ} (hj : j < 4 * T) {jt : Fin 7} {p : Pos (Sof e)}
    (hjt : (jt : ℕ) = tapeIdx T j) (hp : (p : ℕ) = rOf T j / 2 + 3) :
    idxOf e G T (.cell 0 (.inl jt) p (valOf T j)) = j := by
  have hr : rOf T j < 2 * T := rOf_lt T j hj
  have hti : tapeCode (.inl jt : Tape 7 6) = tapeIdx T j := by rw [tapeCode_inl]; exact hjt
  have hvone : (valOf T j = CellVal.sym Sym.one) ↔ rOf T j % 2 = 1 := by
    unfold valOf
    split_ifs with h
    · simp [h]
    · simp [h]
  have hcond : IsAnsCell e T 0 (.inl jt) p (valOf T j) := by
    refine ⟨by simp, ?_, by omega, by omega, ?_⟩
    · rw [hti]
      unfold tapeIdx
      split_ifs <;> simp
    · unfold valOf
      split_ifs <;> simp
  rw [idxOf, if_pos hcond, ansIdx, hti, hp]
  by_cases hlt : j < 2 * T
  · have h5 : tapeIdx T j = 5 := by unfold tapeIdx; rw [if_pos hlt]
    have hrj : rOf T j = j := by unfold rOf; rw [if_pos hlt]
    rw [if_pos h5, hrj]
    by_cases hodd : j % 2 = 1
    · rw [if_pos (hvone.mpr (by rw [hrj]; exact hodd))]
      omega
    · rw [if_neg (by rw [hvone, hrj]; exact hodd)]
      omega
  · have h6 : tapeIdx T j = 6 := by unfold tapeIdx; rw [if_neg hlt]
    have hrj : rOf T j = j - 2 * T := by unfold rOf; rw [if_neg hlt]
    rw [if_neg (by rw [h6]; omega), hrj]
    by_cases hodd : (j - 2 * T) % 2 = 1
    · rw [if_pos (hvone.mpr (by rw [hrj]; exact hodd))]
      omega
    · rw [if_neg (by rw [hvone, hrj]; exact hodd)]
      omega

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.Describer -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The describer circuit and the clauses it describes

`descCirc e T D n x y` is the circuit of the describer: the flattening of the formula
`tableauPlusF` on the candidate that reads the three `m`-bit indices and the three signs off
its `3m + 3` inputs (`candOf`). `mem_formula3_iff` is what it describes: a clause of
`Fin (2 ^ m)` is accepted iff its three indices decode to the literals of a clause of
`tableauPlus` — the tableau of `U` on the input tapes `fixedOf` together with the two
answer-end clauses (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Fml

/-! ## Reading the input bits of a clause -/

theorem getD_drop_eq (l : BitStr) (k i : ℕ) : (l.drop k).getD i false = l.getD (k + i) false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem ibOf_getD (l : BitStr) (b n : ℕ) (h : b + n ≤ l.length) :
    ibOf b n (fun i => l.getD i false) = (l.drop b).take n := by
  have hlen : (ibOf b n (fun i => l.getD i false)).length = ((l.drop b).take n).length := by
    simp [List.length_take, List.length_drop]; omega
  refine List.ext_getElem hlen fun i h1 h2 => ?_
  have hi : i < n := by simpa [ibOf] using h1
  have e1 : (ibOf b n (fun i => l.getD i false))[i] = l.getD (b + i) false := by
    simp [ibOf, List.getElem_map, List.getElem_range']
  have e2 : ((l.drop b).take n)[i] = l[b + i] := by
    simp [List.getElem_take, List.getElem_drop]
  rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-! ## The input tapes -/

/-- The input tapes of the interpreter machine: the program, the index, the time bound in
unary and the two questions are fixed; the two answer tapes are free. -/
def fixedOf (D : Prog) (n T : ℕ) (x y : BitStr) : Fin 7 → Option (List Sym) :=
  ![some (S D.toData), some (S (encode n)), some (List.replicate T .one), some (S (encode x)),
    some (S (encode y)), none, none]

theorem freeSpec (D : Prog) (n T : ℕ) (x y : BitStr) : FreeSpec (fixedOf D n T x y) [5, 6] where
  lt j hj := by simp at hj; rcases hj with rfl | rfl <;> omega
  iff j := by fin_cases j <;> simp [fixedOf]

/-- The tapes are short enough for the tableau. -/
def FixedLen (e : ℕ) (D : Prog) (n T : ℕ) (x y : BitStr) : Prop :=
  ∀ (j : Fin 7) (s : List Sym), fixedOf D n T x y j = some s → s.length ≤ Sof e

/-- The value formulas of the fixed tapes. -/
noncomputable def tabsOf (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) (A : FieldsF) :
    List (ℕ × Fml) :=
  [(0, cellValF e A (codesOf (S D.toData))), (1, cellValF e A (codesOf (S (encode n)))),
    (2, unaryValF e T A), (3, cellValF e A (codesOf (S (encode x)))),
    (4, cellValF e A (codesOf (S (encode y))))]

theorem tapeSpec (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) (G : ℕ) {A : FieldsF}
    (hA : A.Lengths e G) (hT : T ≤ Sof e) (hlen : FixedLen e D n T x y) :
    TapeSpec e A (fixedOf D n T x y) (tabsOf e T D n x y A) := by
  have hval : ∀ (j : Fin 7) (s : List Sym), fixedOf D n T x y j = some s →
      ∀ x' : ℕ → Bool, (cellValF e A (codesOf s)).eval x' =
        decide ((evalFields A x').v = cellCode s (Sof e) (evalFields A x').p) := by
    intro j s hj x'
    exact Bool.eq_decide_of_iff (eval_cellValF e G hA x' s (hlen j s hj))
  constructor
  · intro jv hjv
    simp only [tabsOf, List.mem_cons, List.not_mem_nil, or_false] at hjv
    rcases hjv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, S D.toData, rfl, by simp [fixedOf], hval 0 _ (by simp [fixedOf])⟩
    · exact ⟨1, S (encode n), rfl, by simp [fixedOf], hval 1 _ (by simp [fixedOf])⟩
    · refine ⟨2, List.replicate T .one, rfl, by simp [fixedOf], fun x' => ?_⟩
      exact Bool.eq_decide_of_iff (eval_unaryValF e G hA x' T hT)
    · exact ⟨3, S (encode x), rfl, by simp [fixedOf], hval 3 _ (by simp [fixedOf])⟩
    · exact ⟨4, S (encode y), rfl, by simp [fixedOf], hval 4 _ (by simp [fixedOf])⟩
  · intro j s hj
    fin_cases j
    · exact ⟨cellValF e A (codesOf (S D.toData)), by simp [tabsOf]⟩
    · exact ⟨cellValF e A (codesOf (S (encode n))), by simp [tabsOf]⟩
    · exact ⟨unaryValF e T A, by simp [tabsOf]⟩
    · exact ⟨cellValF e A (codesOf (S (encode x))), by simp [tabsOf]⟩
    · exact ⟨cellValF e A (codesOf (S (encode y))), by simp [tabsOf]⟩
    · simp [fixedOf] at hj
    · simp [fixedOf] at hj

theorem tabsOf_inputsLt (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) {N : ℕ} {A : FieldsF}
    (hA : A.InputsLt N) : ∀ jv ∈ tabsOf e T D n x y A, jv.2.InputsLt N := by
  intro jv hjv
  simp only [tabsOf, List.mem_cons, List.not_mem_nil, or_false] at hjv
  rcases hjv with rfl | rfl | rfl | rfl | rfl
  · exact InputsLt.cellValF e hA _
  · exact InputsLt.cellValF e hA _
  · exact InputsLt.unaryValF e hA _
  · exact InputsLt.cellValF e hA _
  · exact InputsLt.cellValF e hA _

/-! ## The candidate of formulas -/

/-- The candidate the describer reads off its inputs: the three `m`-bit indices at bases `0`,
`m`, `2m` and the three signs at `3m`, `3m + 1`, `3m + 2`. -/
noncomputable def candOf (e G T : ℕ) : CandF :=
  ⟨litFields e G T 0, inp (3 * mOf e G), litFields e G T (mOf e G), inp (3 * mOf e G + 1),
    litFields e G T (2 * mOf e G), inp (3 * mOf e G + 2)⟩

theorem candOf_lengths (e G T : ℕ) : (candOf e G T).Lengths e G :=
  ⟨litFields_lengths e G T 0, litFields_lengths e G T _, litFields_lengths e G T _⟩

theorem candOf_inputsLt (e G T : ℕ) : (candOf e G T).InputsLt (3 * mOf e G + 3) where
  A₁ := litFields_inputsLt e G T 0 _ (by omega)
  σ₁ := by show 3 * mOf e G < 3 * mOf e G + 3; omega
  A₂ := litFields_inputsLt e G T _ _ (by omega)
  σ₂ := by show 3 * mOf e G + 1 < 3 * mOf e G + 3; omega
  A₃ := litFields_inputsLt e G T _ _ (by omega)
  σ₃ := by show 3 * mOf e G + 2 < 3 * mOf e G + 3; omega

/-! ## The circuit -/

/-- The formula of the describer. -/
noncomputable def descFml (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Fml :=
  tableauPlusF e Gc T (tabsOf e T D n x y (litFields e Gc T 0)) [5, 6] (tplsOf Gc chk)
    (candOf e Gc T)

/-- **The describer circuit**: the flattening of `descFml` on `3 m + 3` inputs. -/
noncomputable def descCirc (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) : Circuit :=
  (descFml e T D n x y).toCircuit (3 * mOf e Gc + 3)

theorem descCirc_inputs (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descCirc e T D n x y).inputs = 3 * mOf e Gc + 3 := rfl

theorem descFml_inputsLt (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descFml e T D n x y).InputsLt (3 * mOf e Gc + 3) :=
  InputsLt.tableauPlusF e Gc T _
    (tabsOf_inputsLt e T D n x y (candOf_inputsLt e Gc T).A₁) _ _ (candOf_inputsLt e Gc T)

theorem descCirc_wellFormed (e T : ℕ) (D : Prog) (n : ℕ) (x y : BitStr) :
    (descCirc e T D n x y).WellFormed :=
  Fml.toCircuit_wellFormed _ (descFml_inputsLt e T D n x y)

/-! ## What the circuit describes -/

/-- The candidate of a clause: the fields of its three indices and its three signs. -/
noncomputable def candOfClause (e T : ℕ) (c : Clause3 (Fin (2 ^ mOf e Gc))) : Cand :=
  ⟨fieldsOf e Gc T (bitsOfNat (mOf e Gc) c.l₁.var), c.l₁.pos,
    fieldsOf e Gc T (bitsOfNat (mOf e Gc) c.l₂.var), c.l₂.pos,
    fieldsOf e Gc T (bitsOfNat (mOf e Gc) c.l₃.var), c.l₃.pos⟩

section Eval

variable (e T : ℕ) (c : Clause3 (Fin (2 ^ mOf e Gc)))

theorem clauseInput_eq (m : ℕ) (c' : Clause3 (Fin (2 ^ m))) :
    clauseInput m c' = bitsOfNat m c'.l₁.var ++ (bitsOfNat m c'.l₂.var ++
      (bitsOfNat m c'.l₃.var ++ [c'.l₁.pos, c'.l₂.pos, c'.l₃.pos])) := by
  rw [clauseInput, List.append_assoc, List.append_assoc]

/-- The bits of the three blocks of the input of a clause. -/
theorem ibOf_clauseInput_zero :
    ibOf 0 (mOf e Gc) (fun i => (clauseInput (mOf e Gc) c).getD i false) =
      bitsOfNat (mOf e Gc) c.l₁.var := by
  rw [ibOf_getD _ _ _ (by rw [length_clauseInput]; omega), List.drop_zero, clauseInput_eq,
    List.take_left' (by rw [length_bitsOfNat])]

theorem ibOf_clauseInput_one :
    ibOf (mOf e Gc) (mOf e Gc) (fun i => (clauseInput (mOf e Gc) c).getD i false) =
      bitsOfNat (mOf e Gc) c.l₂.var := by
  rw [ibOf_getD _ _ _ (by rw [length_clauseInput]; omega), clauseInput_eq,
    List.drop_left' (by rw [length_bitsOfNat]), List.take_left' (by rw [length_bitsOfNat])]

theorem ibOf_clauseInput_two :
    ibOf (2 * mOf e Gc) (mOf e Gc) (fun i => (clauseInput (mOf e Gc) c).getD i false) =
      bitsOfNat (mOf e Gc) c.l₃.var := by
  rw [ibOf_getD _ _ _ (by rw [length_clauseInput]; omega)]
  have h2 : 2 * mOf e Gc = mOf e Gc + mOf e Gc := by omega
  rw [h2, ← List.drop_drop, clauseInput_eq, List.drop_left' (by rw [length_bitsOfNat]),
    List.drop_left' (by rw [length_bitsOfNat]), List.take_left' (by rw [length_bitsOfNat])]

theorem drop_clauseInput :
    (clauseInput (mOf e Gc) c).drop (3 * mOf e Gc) = [c.l₁.pos, c.l₂.pos, c.l₃.pos] := by
  have h3 : 3 * mOf e Gc = mOf e Gc + (mOf e Gc + mOf e Gc) := by omega
  rw [h3, ← List.drop_drop, ← List.drop_drop, clauseInput_eq,
    List.drop_left' (by rw [length_bitsOfNat]), List.drop_left' (by rw [length_bitsOfNat]),
    List.drop_left' (by rw [length_bitsOfNat])]

theorem getD_clauseInput_sign0 :
    (clauseInput (mOf e Gc) c).getD (3 * mOf e Gc) false = c.l₁.pos := by
  have h := getD_drop_eq (clauseInput (mOf e Gc) c) (3 * mOf e Gc) 0
  rw [drop_clauseInput] at h
  simpa using h.symm

theorem getD_clauseInput_sign1 :
    (clauseInput (mOf e Gc) c).getD (3 * mOf e Gc + 1) false = c.l₂.pos := by
  have h := getD_drop_eq (clauseInput (mOf e Gc) c) (3 * mOf e Gc) 1
  rw [drop_clauseInput] at h
  simpa using h.symm

theorem getD_clauseInput_sign2 :
    (clauseInput (mOf e Gc) c).getD (3 * mOf e Gc + 2) false = c.l₃.pos := by
  have h := getD_drop_eq (clauseInput (mOf e Gc) c) (3 * mOf e Gc) 2
  rw [drop_clauseInput] at h
  simpa using h.symm

/-- The candidate of formulas, evaluated on the input bits of a clause, is the candidate of
the clause. -/
theorem evalCand_candOf (hT : T ≤ Sof e) :
    evalCand (candOf e Gc T) (fun i => (clauseInput (mOf e Gc) c).getD i false) =
      candOfClause e T c := by
  have hlf : ∀ b, evalFields (litFields e Gc T b) (fun i => (clauseInput (mOf e Gc) c).getD i false)
      = fieldsOf e Gc T (ibOf b (mOf e Gc) (fun i => (clauseInput (mOf e Gc) c).getD i false)) :=
    fun b => evalFields_litFields e Gc T b _ hT
  simp only [evalCand, candOf, candOfClause, hlf, ibOf_clauseInput_zero, ibOf_clauseInput_one,
    ibOf_clauseInput_two, eval, getD_clauseInput_sign0, getD_clauseInput_sign1,
    getD_clauseInput_sign2]

/-- **What the describer describes**: a clause is accepted iff its three indices decode to the
literals of a clause of `tableauPlus`. -/
theorem mem_formula3_iff (D : Prog) (n : ℕ) (x y : BitStr) (hT : T ≤ Sof e)
    (hlen : FixedLen e D n T x y) (hTm : T + 3 < 2 ^ W e) :
    c ∈ (descCirc e T D n x y).formula3 (mOf e Gc) ↔
      ∃ cl ∈ tableauPlus e T (fixedOf D n T x y) chk, (candOfClause e T c).Dec e Gc cl := by
  have h1 : (descCirc e T D n x y).evalBits (clauseInput (mOf e Gc) c) =
      (descFml e T D n x y).eval (fun i => (clauseInput (mOf e Gc) c).getD i false) :=
    Fml.evalBits_toCircuit _ _ _
  have h2 := eval_tableauPlusF e T (candOf_lengths e Gc T)
    (fun i => (clauseInput (mOf e Gc) c).getD i false)
    (tapeSpec e T D n x y Gc (litFields_lengths e Gc T 0) hT hlen) (freeSpec D n T x y) hTm
  rw [evalCand_candOf e T c hT] at h2
  show (descCirc e T D n x y).evalBits (clauseInput (mOf e Gc) c) = true ↔ _
  rw [h1]
  exact h2

end Eval

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.LayoutProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The layout arithmetic as programs

The widths and offsets of the index layout (`Layout.lean`) as programs. Two conventions make
them cheap:

* **widths and offsets are unary.** `W e`, `mOf e G`, the field offsets: all are affine in
  `e` with small coefficients, so in unary they are `append` and iterated `append`, and no
  arithmetic program is needed. `e` itself must be unary in any case — the formulas are of
  size polynomial in `e`, so a binary `e` would make the output exponential in the input.
* **a constant of a field is a resize of a bit string.** `resize w bs` keeps the low `w` bits
  of `bs`, padding with `false`, and `resize_eq_nbits` identifies it with `nbits w k` for any
  `bs` whose bits are those of `k`. So `nbits w (2 * T)` is a resize of `false :: T.bits` and
  `nbits w (T + 3)` one of `incBits (incBits (incBits T.bits))`, with no multiplication or
  addition on numbers (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

/-! ## Unary arithmetic -/

/-- Unary addition. -/
noncomputable def addU : PolyTimeFun (Unary × Unary) Unary := append

@[simp] theorem addU_apply (p : Unary × Unary) : addU p = p.1 ++ p.2 := rfl

@[simp] theorem length_addU (p : Unary × Unary) : (addU p).length = p.1.length + p.2.length := by
  rw [addU_apply, List.length_append]

/-- Unary multiplication by a constant. -/
noncomputable def nsmulU : ℕ → PolyTimeFun Unary Unary
  | 0 => const []
  | k + 1 => ap₂ addU (nsmulU k) (PolyTimeFun.id _)

@[simp] theorem length_nsmulU : ∀ (k : ℕ) (u : Unary), (nsmulU k u).length = k * u.length
  | 0, u => by rw [nsmulU, const_apply, List.length_nil, Nat.zero_mul]
  | k + 1, u => by
    rw [nsmulU, ap₂_apply, length_addU, length_nsmulU k u, PolyTimeFun.id_apply]
    ring

/-! ## Resizing a bit string -/

/-- The low `w` bits of a bit string, padded with `false` to the width `w`. -/
def resize (w : ℕ) (bs : BitStr) : BitStr := (bs ++ List.replicate w false).take w

theorem length_resize (w : ℕ) (bs : BitStr) : (resize w bs).length = w := by
  rw [resize, List.length_take, List.length_append, List.length_replicate]
  omega

theorem getD_append_replicate (bs : BitStr) (w i : ℕ) :
    (bs ++ List.replicate w false).getD i false = bs.getD i false := by
  rcases lt_or_ge i bs.length with h | h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right h,
      List.getElem?_eq_none h]
    rcases lt_or_ge (i - bs.length) w with h' | h'
    · rw [List.getElem?_replicate_of_lt h']; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_replicate]; exact h')]

theorem getD_resize {w : ℕ} (bs : BitStr) {i : ℕ} (hi : i < w) :
    (resize w bs).getD i false = bs.getD i false := by
  rw [resize, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
    ← List.getD_eq_getElem?_getD, getD_append_replicate]

/-- **A constant of a width is a resize**: if the bits of `bs` are those of `k`, then the low
`w` bits of `bs` are the `w`-bit constant `k`. -/
theorem resize_eq_nbits (w : ℕ) (bs : BitStr) (k : ℕ)
    (h : ∀ i, bs.getD i false = k.testBit i) : resize w bs = nbits w k := by
  refine List.ext_getElem (by rw [length_resize, length_nbits]) fun i h1 h2 => ?_
  have hi : i < w := by rw [length_resize] at h1; exact h1
  rw [← List.getD_eq_getElem _ false h1, ← List.getD_eq_getElem _ false h2, getD_resize bs hi,
    h i, nbits, getD_bitsOfNat k hi]

/-! ### The bit strings of the numbers the describer needs -/

theorem getD_bits (k : ℕ) (i : ℕ) : k.bits.getD i false = k.testBit i := by
  rw [Nat.testBit_eq_inth]
  rfl

theorem getD_false_cons (bs : BitStr) (k : ℕ) (h : ∀ i, bs.getD i false = k.testBit i) :
    ∀ i, (false :: bs).getD i false = (2 * k).testBit i := by
  intro i
  cases i with
  | zero => rw [List.getD_cons_zero, Nat.testBit_zero]; simp [Nat.mul_mod_right]
  | succ i =>
    rw [List.getD_cons_succ, h i, Nat.testBit_succ]
    congr 1
    omega

/-! ### Powers of two -/

/-! ## Resizing, as a program -/

/-- `resize`, the width in unary. -/
noncomputable def resizeP : PolyTimeFun (Unary × BitStr) BitStr :=
  congr (ap₂ take (ap₂ append snd (ap₂ replicate fst (const false))) fst)
    (fun p => resize p.1.length p.2) fun _ => rfl

@[simp] theorem resizeP_apply (p : Unary × BitStr) : resizeP p = resize p.1.length p.2 := rfl

/-- Doubling a bit string: a `false` in front. -/
noncomputable def dblP : PolyTimeFun BitStr BitStr := cons (const false) (PolyTimeFun.id _)

@[simp] theorem dblP_apply (bs : BitStr) : dblP bs = false :: bs := rfl

/-- `2 ^ e`, from `e` in unary: its bit string is `e` zeros and a one. -/
noncomputable def pow2P : PolyTimeFun Unary ℕ :=
  PolyTimeFun.cast (ap₂ append (ap₂ replicate (PolyTimeFun.id _) (const false)) (const [true]))
    (fun u => 2 ^ u.length) (by
      intro u
      show (encode (2 ^ u.length) : Data) = encode (List.replicate u.length false ++ [true])
      rw [show (encode (2 ^ u.length) : Data) = encode ((2 ^ u.length).bits) from rfl,
        Nat.bits_two_pow])

@[simp] theorem pow2P_apply (u : Unary) : pow2P u = 2 ^ u.length := rfl

/-- Adding a constant to a number. -/
noncomputable def incN : ℕ → PolyTimeFun ℕ ℕ
  | 0 => PolyTimeFun.id _
  | k + 1 => PolyTimeFun.inc.comp (incN k)

@[simp] theorem incN_apply : ∀ (k n : ℕ), incN k n = n + k
  | 0, n => rfl
  | k + 1, n => by rw [incN, comp_apply, PolyTimeFun.inc_apply, incN_apply k n, Nat.add_assoc]

/-! ## Readers of the layout -/

section Reader

variable {ι : Type*} [SizedEncoding ι]

/-- The constant `k` on `w` bits, read off a width in unary and the bits of `k`. -/
noncomputable def nbitsR (w : PolyTimeFun ι Unary) (bs : PolyTimeFun ι BitStr) :
    PolyTimeFun ι BitStr := ap₂ resizeP w bs

theorem nbitsR_apply {w : PolyTimeFun ι Unary} {bs : PolyTimeFun ι BitStr} {i : ι} (k : ℕ)
    (h : ∀ j, (bs i).getD j false = k.testBit j) : nbitsR w bs i = nbits (w i).length k :=
  resize_eq_nbits _ _ _ h

/-- The formulas of the constant `k` on `w` bits. -/
noncomputable def cstR (w : PolyTimeFun ι Unary) (bs : PolyTimeFun ι BitStr) :
    PolyTimeFun ι (List Fml) := ap₁ constBitsP (nbitsR w bs)

theorem cstR_apply {w : PolyTimeFun ι Unary} {bs : PolyTimeFun ι BitStr} {i : ι} (k : ℕ)
    (h : ∀ j, (bs i).getD j false = k.testBit j) : cstR w bs i = cst (w i).length k := by
  rw [cstR, ap₁_apply, nbitsR_apply k h, constBitsP_apply, cst, nbits]

/-- The constant read off a width in unary and a reader of the number itself. -/
theorem nbitsR_num (w : PolyTimeFun ι Unary) (kR : PolyTimeFun ι ℕ) (i : ι) :
    nbitsR w (ap₁ natBits kR) i = nbits (w i).length (kR i) :=
  nbitsR_apply _ (getD_bits (kR i))

/-- The bits of a numeral, as a reader. -/
noncomputable def bitsR (k : ℕ) : PolyTimeFun ι BitStr := const k.bits

theorem bitsR_spec (k : ℕ) (i : ι) : ∀ j, ((bitsR k : PolyTimeFun ι BitStr) i).getD j false =
    k.testBit j := getD_bits k

/-! ### The widths and offsets -/

variable (eu : PolyTimeFun ι Unary)

/-- `W e`, in unary. -/
noncomputable def WU : PolyTimeFun ι Unary := ap₂ addU eu (const (unary 4))

@[simp] theorem length_WU (i : ι) : (WU eu i).length = W (eu i).length := by
  rw [WU, ap₂_apply, length_addU, const_apply, length_unary, W]

/-- `3`, `4` and `Qb` and `Gb Gc`, in unary: the widths that do not depend on `e`. -/
noncomputable def threeU : PolyTimeFun ι Unary := const (unary 3)
noncomputable def fourU : PolyTimeFun ι Unary := const (unary 4)
noncomputable def QbU : PolyTimeFun ι Unary := const (unary Qb)
noncomputable def GbU : PolyTimeFun ι Unary := const (unary (Gb Gc))

@[simp] theorem length_threeU (i : ι) : (threeU i : Unary).length = 3 := length_unary 3
@[simp] theorem length_fourU (i : ι) : (fourU i : Unary).length = 4 := length_unary 4
@[simp] theorem length_QbU (i : ι) : (QbU i : Unary).length = Qb := length_unary Qb
@[simp] theorem length_GbU (i : ι) : (GbU i : Unary).length = Gb Gc := length_unary (Gb Gc)

/-- `mOf e Gc`, in unary. -/
noncomputable def mU : PolyTimeFun ι Unary :=
  ap₂ addU (ap₂ addU (ap₂ addU (const (unary 11)) (ap₁ (nsmulU 15) (WU eu))) QbU) GbU

@[simp] theorem length_mU (i : ι) : (mU eu i).length = mOf (eu i).length Gc := by
  rw [mU, ap₂_apply, length_addU, ap₂_apply, length_addU, ap₂_apply, length_addU, const_apply,
    length_unary, ap₁_apply, length_nsmulU, length_WU, length_QbU, length_GbU, mOf]

/-- `flagOff e Gc`, in unary. -/
noncomputable def flagOffU : PolyTimeFun ι Unary :=
  ap₂ addU (ap₂ addU (ap₂ addU (const (unary 10)) (ap₁ (nsmulU 15) (WU eu))) QbU) GbU

@[simp] theorem length_flagOffU (i : ι) : (flagOffU eu i).length = flagOff (eu i).length Gc := by
  rw [flagOffU, ap₂_apply, length_addU, ap₂_apply, length_addU, ap₂_apply, length_addU,
    const_apply, length_unary, ap₁_apply, length_nsmulU, length_WU, length_QbU, length_GbU,
    flagOff]

/-- `gOff e`, in unary. -/
noncomputable def gOffU : PolyTimeFun ι Unary :=
  ap₂ addU (ap₂ addU (const (unary 10)) (ap₁ (nsmulU 15) (WU eu))) QbU

@[simp] theorem length_gOffU (i : ι) : (gOffU eu i).length = gOff (eu i).length := by
  rw [gOffU, ap₂_apply, length_addU, ap₂_apply, length_addU, const_apply, length_unary,
    ap₁_apply, length_nsmulU, length_WU, length_QbU, gOff]

/-- `dOff e`, in unary. -/
noncomputable def dOffU : PolyTimeFun ι Unary := ap₂ addU (const (unary 3)) (WU eu)

@[simp] theorem length_dOffU (i : ι) : (dOffU eu i).length = dOff (eu i).length := by
  rw [dOffU, ap₂_apply, length_addU, const_apply, length_unary, length_WU, dOff]

/-- `pOff e`, in unary. -/
noncomputable def pOffU : PolyTimeFun ι Unary := ap₂ addU (const (unary 7)) (WU eu)

@[simp] theorem length_pOffU (i : ι) : (pOffU eu i).length = pOff (eu i).length := by
  rw [pOffU, ap₂_apply, length_addU, const_apply, length_unary, length_WU, pOff]

/-- `vOff e`, in unary. -/
noncomputable def vOffU : PolyTimeFun ι Unary :=
  ap₂ addU (const (unary 7)) (ap₁ (nsmulU 2) (WU eu))

@[simp] theorem length_vOffU (i : ι) : (vOffU eu i).length = vOff (eu i).length := by
  rw [vOffU, ap₂_apply, length_addU, const_apply, length_unary, ap₁_apply, length_nsmulU,
    length_WU, vOff]

/-- `qOff e`, in unary. -/
noncomputable def qOffU : PolyTimeFun ι Unary :=
  ap₂ addU (const (unary 10)) (ap₁ (nsmulU 2) (WU eu))

@[simp] theorem length_qOffU (i : ι) : (qOffU eu i).length = qOff (eu i).length := by
  rw [qOffU, ap₂_apply, length_addU, const_apply, length_unary, ap₁_apply, length_nsmulU,
    length_WU, qOff]

/-- `jsOff e d`, in unary. -/
noncomputable def jsOffU (d : ℕ) : PolyTimeFun ι Unary :=
  ap₂ addU (ap₂ addU (qOffU eu) QbU) (ap₁ (nsmulU d) (WU eu))

@[simp] theorem length_jsOffU (d : ℕ) (i : ι) :
    (jsOffU eu d i).length = jsOff (eu i).length d := by
  rw [jsOffU, ap₂_apply, length_addU, ap₂_apply, length_addU, length_qOffU, length_QbU,
    ap₁_apply, length_nsmulU, length_WU, jsOff, qOff]

end Reader

/-! ## `muxList`, as a program -/

/-- `muxList`. -/
noncomputable def muxListP : PolyTimeFun (Fml × List Fml × List Fml) (List Fml) :=
  congr ((mapWith (ap₃ muxP snd (ap₁ fst fst) (ap₁ snd fst))).comp
      ((ap₂ zip (ap₁ fst snd) (ap₁ snd snd)).pair fst))
    (fun p => muxList p.1 p.2.1 p.2.2) (by
      intro p
      show (p.2.1.zip p.2.2).map (fun a => Fml.mux p.1 a.1 a.2) = muxList p.1 p.2.1 p.2.2
      exact List.map_zip_eq_zipWith)

@[simp] theorem muxListP_apply (p : Fml × List Fml × List Fml) :
    muxListP p = muxList p.1 p.2.1 p.2.2 := rfl

end MIPRE.TM.CookLevin.Desc

end

/- MIPRE.TM.CookLevin.FieldProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The fields of a literal, as programs

`FieldsR ι` is a record of *readers*: one program per field of `FieldsF`, all of them reading
the same input `ι`. `FieldsR.ev A i` is the field record its programs produce on the input
`i`, and it is a structure literal whose components are, definitionally, the values of those
programs — so every formula built from a `FieldsR` matches the same formula built from
`FieldsR.ev` by `rfl`, and the whole family of programs of `FamilyProg.lean` costs one `rfl`
each.

`litFieldsR` is the record of programs for `litFields`: the one place where the constants of
the layout have to be produced, and the only proof in the program layer that is not
definitional (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.TM.CookLevin.Desc

open Interp SAT Cost Cost.PolyTimeFun

/-! ## Records of readers -/

variable {ι : Type*} [SizedEncoding ι]

/-- A field record of programs, all reading the same input. -/
structure FieldsR (ι : Type*) [SizedEncoding ι] where
  flag : PolyTimeFun ι Fml
  tag : PolyTimeFun ι (List Fml)
  t : PolyTimeFun ι (List Fml)
  d : PolyTimeFun ι (List Fml)
  p : PolyTimeFun ι (List Fml)
  v : PolyTimeFun ι (List Fml)
  q : PolyTimeFun ι (List Fml)
  js : Fin 13 → PolyTimeFun ι (List Fml)
  g : PolyTimeFun ι (List Fml)
  ansOk : PolyTimeFun ι Fml

/-- The field record the programs produce on an input. -/
def FieldsR.ev (A : FieldsR ι) (i : ι) : FieldsF :=
  ⟨A.flag i, A.tag i, A.t i, A.d i, A.p i, A.v i, A.q i, fun k => A.js k i, A.g i, A.ansOk i⟩

/-- A candidate of programs. -/
structure CandR (ι : Type*) [SizedEncoding ι] where
  A₁ : FieldsR ι
  σ₁ : PolyTimeFun ι Fml
  A₂ : FieldsR ι
  σ₂ : PolyTimeFun ι Fml
  A₃ : FieldsR ι
  σ₃ : PolyTimeFun ι Fml

/-- The candidate the programs produce on an input. -/
def CandR.ev (C : CandR ι) (i : ι) : CandF :=
  ⟨C.A₁.ev i, C.σ₁ i, C.A₂.ev i, C.σ₂ i, C.A₃.ev i, C.σ₃ i⟩

/-! ## The constants of the layout -/

theorem cstR_zero (w : PolyTimeFun ι Unary) (i : ι) :
    cstR w (bitsR 0) i = cst (w i).length 0 := cstR_apply 0 (bitsR_spec 0 i)

theorem cstR_const (w : PolyTimeFun ι Unary) (k : ℕ) (i : ι) :
    cstR w (bitsR k) i = cst (w i).length k := cstR_apply k (bitsR_spec k i)

theorem nbitsR_const (w : PolyTimeFun ι Unary) (k : ℕ) (i : ι) :
    nbitsR w (bitsR k) i = nbits (w i).length k := nbitsR_apply k (bitsR_spec k i)

/-- Twice a number, as a bit string. -/
noncomputable def dblR (T : PolyTimeFun ι ℕ) : PolyTimeFun ι BitStr :=
  ap₁ dblP (ap₁ natBits T)

theorem dblR_spec (T : PolyTimeFun ι ℕ) (i : ι) :
    ∀ j, (dblR T i).getD j false = (2 * T i).testBit j :=
  getD_false_cons _ _ (getD_bits (T i))

/-- Four times a number, as a bit string. -/
noncomputable def quadR (T : PolyTimeFun ι ℕ) : PolyTimeFun ι BitStr := ap₁ dblP (dblR T)

theorem quadR_spec (T : PolyTimeFun ι ℕ) (i : ι) :
    ∀ j, (quadR T i).getD j false = (4 * T i).testBit j := by
  intro j
  have h := getD_false_cons _ _ (dblR_spec T i) j
  rw [show 2 * (2 * T i) = 4 * T i by ring] at h
  exact h

/-! ## The fields of a literal -/

section Lit

variable (eu : PolyTimeFun ι Unary) (TR : PolyTimeFun ι ℕ) (b : PolyTimeFun ι Unary)

/-- An index into a field, from an offset in unary. -/
noncomputable def offR (o : PolyTimeFun ι Unary) : PolyTimeFun ι ℕ :=
  ap₁ unaryToBin (ap₂ addU b o)

@[simp] theorem offR_apply (o : PolyTimeFun ι Unary) (i : ι) :
    offR b o i = (b i).length + (o i).length := by
  rw [offR, ap₁_apply, ap₂_apply, unaryToBin_apply, length_addU]

/-- `flagF`. -/
noncomputable def flagR : PolyTimeFun ι Fml := ap₁ Fml.inpF (offR b (flagOffU eu))

theorem flagR_apply (i : ι) : flagR eu b i = flagF (eu i).length Gc (b i).length := by
  rw [flagR, ap₁_apply, Fml.inpF_apply, offR_apply, length_flagOffU, flagF]

/-- `jF`. -/
noncomputable def jR : PolyTimeFun ι (List Fml) :=
  ap₂ fieldP (ap₁ unaryToBin b) (flagOffU eu)

theorem jR_apply (i : ι) : jR eu b i = jF (eu i).length Gc (b i).length := by
  rw [jR, ap₂_apply, fieldP_apply, ap₁_apply, unaryToBin_apply, length_flagOffU, jF]

/-- `twoTb`. -/
noncomputable def twoTbR : PolyTimeFun ι BitStr := nbitsR (flagOffU eu) (dblR TR)

theorem twoTbR_apply (i : ι) : twoTbR eu TR i = twoTb (eu i).length Gc (TR i) := by
  rw [twoTbR, nbitsR_apply _ (dblR_spec TR i), length_flagOffU, twoTb]

/-- `lt2TF`. -/
noncomputable def lt2TR : PolyTimeFun ι Fml := ap₂ ltConstP (jR eu b) (twoTbR eu TR)

theorem lt2TR_apply (i : ι) : lt2TR eu TR b i = lt2TF (eu i).length Gc (TR i) (b i).length := by
  rw [lt2TR, ap₂_apply, ltConstP_apply, jR_apply, twoTbR_apply, lt2TF]

/-- `rF`. -/
noncomputable def rR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (lt2TR eu TR b) (jR eu b) (ap₂ subConstBitsP (jR eu b) (twoTbR eu TR))

theorem rR_apply (i : ι) : rR eu TR b i = rF (eu i).length Gc (TR i) (b i).length := by
  rw [rR, ap₃_apply, muxListP_apply, ap₂_apply, subConstBitsP_apply, lt2TR_apply, jR_apply,
    twoTbR_apply, rF]

/-- `pAnsF`. -/
noncomputable def pAnsR : PolyTimeFun ι (List Fml) :=
  ap₂ addConstBitsP (ap₂ take (ap₁ tail (rR eu TR b)) (WU eu)) (nbitsR (WU eu) (bitsR 3))

theorem pAnsR_apply (i : ι) : pAnsR eu TR b i = pAnsF (eu i).length Gc (TR i) (b i).length := by
  rw [pAnsR, ap₂_apply, addConstBitsP_apply, ap₂_apply, take_apply, ap₁_apply, tail_apply,
    rR_apply, nbitsR_const, length_WU, pAnsF]

/-! ### The ten fields -/

/-- The `tag` field. -/
noncomputable def tagR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (ap₁ unaryToBin b) threeU) (cstR threeU (bitsR 0))

theorem tagR_apply (i : ι) : tagR eu b i =
    muxList (flagF (eu i).length Gc (b i).length) (Fml.field ((b i).length + tagOff) 3)
      (cst 3 0) := by
  simp only [tagR, ap₃_apply, muxListP_apply, ap₂_apply, ap₁_apply, fieldP_apply,
    unaryToBin_apply, cstR_zero, length_threeU, flagR_apply, tagOff, Nat.add_zero]

/-- The `t` field. -/
noncomputable def tR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b threeU) (WU eu)) (cstR (WU eu) (bitsR 0))

theorem tR_apply (i : ι) : tR eu b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + tOff) (W (eu i).length)) (cst (W (eu i).length) 0) := by
  simp only [tR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_threeU, length_WU, flagR_apply, tOff]

/-- The `d` field. -/
noncomputable def dR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b (dOffU eu)) fourU)
    (ap₃ muxListP (lt2TR eu TR b) (cstR fourU (bitsR 5)) (cstR fourU (bitsR 6)))

theorem dR_apply (i : ι) : dR eu TR b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + dOff (eu i).length) 4)
      (muxList (lt2TF (eu i).length Gc (TR i) (b i).length) (cst 4 5) (cst 4 6)) := by
  simp only [dR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_const,
    length_fourU, length_dOffU, flagR_apply, lt2TR_apply]

/-- The `p` field. -/
noncomputable def pR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b (pOffU eu)) (WU eu)) (pAnsR eu TR b)

theorem pR_apply (i : ι) : pR eu TR b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + pOff (eu i).length) (W (eu i).length))
      (pAnsF (eu i).length Gc (TR i) (b i).length) := by
  simp only [pR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, length_WU,
    length_pOffU, flagR_apply, pAnsR_apply]

/-- The `v` field. -/
noncomputable def vR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b (vOffU eu)) threeU)
    (ap₃ muxListP (ap₁ (headD (Fml.const false)) (rR eu TR b)) (cstR threeU (bitsR 1))
      (cstR threeU (bitsR 5)))

theorem vR_apply (i : ι) : vR eu TR b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + vOff (eu i).length) 3)
      (muxList ((rF (eu i).length Gc (TR i) (b i).length).headD (Fml.const false)) (cst 3 1)
        (cst 3 5)) := by
  simp only [vR, ap₃_apply, muxListP_apply, ap₂_apply, ap₁_apply, fieldP_apply, offR_apply,
    cstR_const, length_threeU, length_vOffU, flagR_apply, headD_apply, rR_apply]

/-- The `q` field. -/
noncomputable def qR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b (qOffU eu)) QbU) (cstR QbU (bitsR 0))

theorem qR_apply (i : ι) : qR eu b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + qOff (eu i).length) Qb) (cst Qb 0) := by
  simp only [qR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_QbU, length_qOffU, flagR_apply]

/-- The `js` fields. -/
noncomputable def jsR (k : ℕ) : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b (jsOffU eu k)) (WU eu)) (cstR (WU eu) (bitsR 0))

theorem jsR_apply (k : ℕ) (i : ι) : jsR eu b k i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + jsOff (eu i).length k) (W (eu i).length))
      (cst (W (eu i).length) 0) := by
  simp only [jsR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_WU, length_jsOffU, flagR_apply]

/-- The `g` field. -/
noncomputable def gR : PolyTimeFun ι (List Fml) :=
  ap₃ muxListP (flagR eu b) (ap₂ fieldP (offR b (gOffU eu)) GbU) (cstR GbU (bitsR 0))

theorem gR_apply (i : ι) : gR eu b i =
    muxList (flagF (eu i).length Gc (b i).length)
      (Fml.field ((b i).length + gOff (eu i).length) (Gb Gc)) (cst (Gb Gc) 0) := by
  simp only [gR, ap₃_apply, muxListP_apply, ap₂_apply, fieldP_apply, offR_apply, cstR_zero,
    length_GbU, length_gOffU, flagR_apply]

/-- The `ansOk` field. -/
noncomputable def ansOkR : PolyTimeFun ι Fml :=
  ap₂ Fml.andF (ap₁ Fml.notF (flagR eu b))
    (ap₂ ltConstP (jR eu b) (nbitsR (flagOffU eu) (quadR TR)))

theorem ansOkR_apply (i : ι) : ansOkR eu TR b i =
    Fml.and (Fml.not (flagF (eu i).length Gc (b i).length))
      (Fml.ltConst (jF (eu i).length Gc (b i).length)
        (nbits (flagOff (eu i).length Gc) (4 * TR i))) := by
  have hquad : nbitsR (flagOffU eu) (quadR TR) i =
      nbits (flagOff (eu i).length Gc) (4 * TR i) := by
    rw [nbitsR_apply _ (quadR_spec TR i), length_flagOffU]
  simp only [ansOkR, ap₂_apply, ap₁_apply, Fml.andF_apply, Fml.notF_apply, ltConstP_apply,
    flagR_apply, jR_apply, hquad]

/-- The field programs of the literal with base `b`. -/
noncomputable def litFieldsR : FieldsR ι where
  flag := flagR eu b
  tag := tagR eu b
  t := tR eu b
  d := dR eu TR b
  p := pR eu TR b
  v := vR eu TR b
  q := qR eu b
  js := fun k => jsR eu b k
  g := gR eu b
  ansOk := ansOkR eu TR b

/-- **The field programs are the field formulas**: the record of programs for `litFields`
produces `litFields`. -/
theorem litFieldsR_ev (i : ι) :
    (litFieldsR eu TR b).ev i = litFields (eu i).length Gc (TR i) (b i).length := by
  simp only [FieldsR.ev, litFieldsR, litFields, FieldsF.mk.injEq]
  exact ⟨flagR_apply eu b i, tagR_apply eu b i, tR_apply eu b i, dR_apply eu TR b i,
    pR_apply eu TR b i, vR_apply eu TR b i, qR_apply eu b i, funext fun k => jsR_apply eu b k i,
    gR_apply eu b i, ansOkR_apply eu TR b i⟩

end Lit

end MIPRE.TM.CookLevin.Desc

end


