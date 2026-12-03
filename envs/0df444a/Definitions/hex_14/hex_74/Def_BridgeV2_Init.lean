-- Prove2me | Definitions.hex_14.hex_74.Def_BridgeV2_Init
-- name    : BridgeV2_Init
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T07:39:12.601868+00:00
-- url     : https://prove2.me/theorems/1474c0e1-3863-5375-bd6a-809f585c69be
-- title:
--   Initialization establishes the representation invariant
-- statement:
--   Starting from the platform initial configuration on $x\#y$, the corrected bridge machine reaches the simulation state $\mathsf{inl}(start,\mathrm{false})$ after $2(|x|+|y|)+8$ steps, and the resulting configuration satisfies `Represent` for the OAI initial configuration whose $inp$ tape carries $x\#y$ and whose other tapes are blank. The initialization copies the input into the R strip of $inp$, marks cell $1$ as the boundary, parks every inactive head at cell $1$, and rewinds the copy head before entering the simulation phase. Formalization Note: the theorem is `init_represent`; the proof proceeds phase by phase with explicit list and head-position invariants.

import Mathlib
import Definitions.hex_a0.hex_8f.Def_BridgeV2_Step

namespace OAI.Computability.IntegerMultiplication.BridgeV2

open IntMul
open OAI.Computability.IntegerMultiplication.TM
open OAI.Computability.IntegerMultiplication.Bridge

set_option autoImplicit false
set_option maxHeartbeats 0

variable {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I] [DecidableEq I]

/-- The initial OAI configuration: head at address 0, input `x#y` on tape `inp`. -/
noncomputable def oaiInit (start : Q) (inp : I) (bit : Bool → A) (sep blank : A)
    (x y : List Bool) : TM.Config A Q I :=
  ⟨start, fun i => TM.Tape.loaded blank (if i = inp then x.map bit ++ [sep] ++ y.map bit else [])⟩

lemma encAt_loaded_false (blank : A) (s : List A) (p : ℕ) (hp : 1 ≤ p) :
    encAt (Tape.loaded blank s) p false =
      if p = 1 then some (s[0]?.getD blank, true) else some (s[p-1]?.getD blank, false) := by
  unfold encAt encAddr Tape.absolute Tape.loaded
  simp only
  by_cases h1 : p = 1
  · subst p
    simp
  · have hp2 : 2 ≤ p := by omega
    simp [h1]
    have hz : (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) := by omega
    rw [hz]

lemma encAt_loaded_true (blank : A) (s : List A) (p : ℕ) (hp : 1 ≤ p) :
    encAt (Tape.loaded blank s) p true = some (blank, decide (p = 1)) := by
  unfold encAt encAddr Tape.absolute Tape.loaded
  cases p with
  | zero => omega
  | succ q =>
    have hq : -(((q + 1 : ℕ) : ℤ)) = Int.negSucc q := by omega
    rw [hq]
    simp

lemma symbols_ne_blank (bit : Bool → A) (sep blank : A)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank) (x y : List Bool) :
    ∀ a ∈ (x.map bit ++ [sep] ++ y.map bit), a ≠ blank := by
  intro a ha
  have hx : a ∈ x.map bit → a ≠ blank := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact hbitblank b
  have hy : a ∈ y.map bit → a ≠ blank := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    exact hbitblank b
  rcases List.mem_append.mp ha with h12 | hmem
  · rcases List.mem_append.mp h12 with hmem | h2
    · exact hx hmem
    · have heq : a = sep := by simpa using h2
      rw [heq]
      exact hsepblank
  · exact hy hmem

lemma getD_ne_blank (blank : A) (s : List A) (n : ℕ) (hn : n < s.length)
    (hne : ∀ a ∈ s, a ≠ blank) : s[n]?.getD blank ≠ blank := by
  rw [show s[n]?.getD blank = s.get ⟨n, hn⟩ by rw [List.getElem?_eq_getElem hn]; simp]
  exact hne _ (List.get_mem _ _)

lemma getD_input_map (bit : Bool → A) (sep blank : A) (x y : List Bool) (n : ℕ) :
    ((x.map (fun b => some (bit b, false)) ++ [some (sep, false)] ++
        y.map (fun b => some (bit b, false)))[n]?.getD (some (blank, false))) =
      some ((x.map bit ++ [sep] ++ y.map bit)[n]?.getD blank, false) := by
  have h : x.map (fun b => some (bit b, false)) ++ [some (sep, false)] ++
        y.map (fun b => some (bit b, false)) =
      (x.map bit ++ [sep] ++ y.map bit).map (fun a : A => some (a, false)) := by
    simp [Function.comp_def]
  rw [h, List.getElem?_map, Option.getD_map]

lemma iterate_comp {α : Type} (f : α → α) (a b : ℕ) (u v w : α)
    (hu : f^[a] u = v) (hv : f^[b] v = w) : f^[a + b] u = w := by
  rw [show a + b = b + a by omega, Function.iterate_add_apply, hu, hv]

lemma step_cells_of_ne {M : MultitapeTM} (d : M.Cfg) (j : Fin M.k) (p : ℕ)
    (h : p ≠ d.head j) : (M.step d).cells j p = d.cells j p := by
  dsimp [MultitapeTM.step]
  exact Function.update_of_ne h _ _

lemma step_cells_at_head {M : MultitapeTM} (d : M.Cfg) (j : Fin M.k) :
    (M.step d).cells j (d.head j) =
      ((M.δ d.state (fun i => d.cells i (d.head i))).2 j).1 := by
  dsimp [MultitapeTM.step]
  simp [Function.update]

theorem init_represent
    (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
    (m : TM.Rule A Q I)
    (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
    (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank)
    (x y : List Bool) :
    Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
      (oaiInit start inp bit sep blank x y) (fun _ => false)
      ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[2 * (x.length + y.length) + 8]
        (MultitapeTM.initCfg (M := mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) x y)) := by
  classical
  let BM := mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  let s := x.map bit ++ [sep] ++ y.map bit
  let Ls := s.length
  let d0 : BM.Cfg := MultitapeTM.initCfg (M := BM) x y
  let d1 : BM.Cfg := MultitapeTM.step BM d0
  let d2 : BM.Cfg := MultitapeTM.step BM d1
  have hIn : BM.inTape = L.inTape :=
    mkBridge_inTape L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hBlank : BM.blank = (some (blank, false) : BSym A) :=
    mkBridge_blank L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hStart : BM.startSym = (none : BSym A) :=
    mkBridge_startSym L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hBitSym : BM.bitSym = fun b : Bool => some (bit b, false) := by
    funext b
    exact mkBridge_bitSym L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank b
  have hSep : BM.sep = (some (sep, false) : BSym A) :=
    mkBridge_sep L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hLs : Ls = x.length + 1 + y.length := by simp [Ls, s]
  have hLs_pos : 1 ≤ Ls := by omega
  have hsne : ∀ a ∈ s, a ≠ blank := by simpa [s] using symbols_ne_blank bit sep blank hbitblank hsepblank x y
  have hd0_state : d0.state = (Sum.inr 0 : (Q × (I → Bool)) ⊕ Fin 9) := by
    dsimp [d0, MultitapeTM.initCfg]
  have hq0 : BM.qStart = (Sum.inr 0 : (Q × (I → Bool)) ⊕ Fin 9) :=
    mkBridge_qStart L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hd0_cells0 : ∀ j : Fin BM.k, d0.cells j 0 = none := by
    intro j
    dsimp [d0, MultitapeTM.initCfg]
    split_ifs <;> simp [MultitapeTM.tapeOf, hStart]
  -- Phase 0: facts about d1
  have hd1_state : d1.state = (Sum.inr 1 : (Q × (I → Bool)) ⊕ Fin 9) := by
    dsimp [d1, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd0_state]
  have hd1_inTape_head : d1.head L.inTape = 1 := by
    dsimp [d1, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd0_state, hq0, hIn, d0, MultitapeTM.initCfg, MultitapeTM.tapeOf, hStart]
  have hd1_idxRinp_head : d1.head (L.idxR inp) = 1 := by
    dsimp [d1, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd0_state, hq0, hIn, L.idxR_ne_zero, d0, MultitapeTM.initCfg,
      MultitapeTM.tapeOf, hStart]
  have hd1_other_head : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → d1.head j = 0 := by
    intro j hj0 hjR
    dsimp [d1, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd0_state, hq0, hIn, hj0, hjR, d0, MultitapeTM.initCfg,
      MultitapeTM.tapeOf, hStart]
  have hd1_cells0 : ∀ j : Fin BM.k, d1.cells j 0 = none := by
    intro j
    have hh : d0.head j = 0 := by dsimp [d0, MultitapeTM.initCfg]
    rw [show 0 = d0.head j by omega]
    rw [step_cells_at_head]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd0_state, hq0, hh, hd0_cells0 j]
  have hd1_inTape_cells : ∀ p : ℕ, 1 ≤ p →
      d1.cells L.inTape p = some (s[p-1]?.getD blank, false) := by
    intro p hp
    rw [step_cells_of_ne d0 L.inTape p (by dsimp [d0, MultitapeTM.initCfg]; omega)]
    dsimp [d0, MultitapeTM.initCfg]
    rw [if_pos hIn.symm]
    unfold MultitapeTM.tapeOf
    cases p with
    | zero => omega
    | succ q =>
      simpa [hBitSym, hSep, hBlank, s] using getD_input_map bit sep blank x y q
  have hd1_other_cells : ∀ j : Fin BM.k, j ≠ L.inTape → ∀ p : ℕ, 1 ≤ p →
      d1.cells j p = some (blank, false) := by
    intro j hj p hp
    rw [step_cells_of_ne d0 j p (by dsimp [d0, MultitapeTM.initCfg]; omega)]
    have hj' : j ≠ BM.inTape := by rw [hIn]; exact hj
    dsimp [d0, MultitapeTM.initCfg]
    rw [if_neg hj']
    unfold MultitapeTM.tapeOf
    cases p with
    | zero => omega
    | succ q => simp [hBlank]
  have hd1_read : bcontent blank (d1.cells L.inTape (d1.head L.inTape)) = s[0]?.getD blank := by
    rw [hd1_inTape_head, hd1_inTape_cells 1 (by omega)]
    rfl
  -- Phase 1: facts about d2
  have hd2_state : d2.state = (Sum.inr 2 : (Q × (I → Bool)) ⊕ Fin 9) := by
    dsimp [d2, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd1_state]
  have hd2_inTape_head : d2.head L.inTape = 2 := by
    dsimp [d2, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd1_state, hd1_inTape_head, hd1_inTape_cells 1 (by omega)]
  have hd2_idxRinp_head : d2.head (L.idxR inp) = 2 := by
    dsimp [d2, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd1_state, hd1_idxRinp_head, L.idxR_ne_zero,
      hd1_other_cells (L.idxR inp) (L.idxR_ne_zero inp) 1 (by omega)]
  have hd2_other_head : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → d2.head j = 0 := by
    intro j hj0 hjR
    dsimp [d2, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd1_state, hd1_other_head j hj0 hjR, hj0, hjR, hd1_cells0 j]
  have hd2_cells0 : ∀ j : Fin BM.k, d2.cells j 0 = none := by
    intro j
    by_cases hh : d1.head j = 0
    · rw [show 0 = d1.head j by omega]
      rw [step_cells_at_head]
      rw [mkBridge_delta]
      simp [bridgeDelta, hd1_state, hd1_cells0 j, hd1_other_head j, hh]
    · rw [step_cells_of_ne d1 j 0 (by omega)]
      exact hd1_cells0 j
  have hd2_inTape_cells : ∀ p : ℕ, 1 ≤ p →
      d2.cells L.inTape p = some (s[p-1]?.getD blank, false) := by
    intro p hp
    by_cases h1 : p = 1
    · subst p
      rw [show 1 = d1.head L.inTape by rw [hd1_inTape_head]]
      rw [step_cells_at_head]
      rw [mkBridge_delta]
      simp [bridgeDelta, hd1_state, hd1_inTape_head, hd1_inTape_cells 1 (by omega)]
    · rw [step_cells_of_ne d1 L.inTape p (by rw [hd1_inTape_head]; exact h1)]
      exact hd1_inTape_cells p hp
  have hd2_idxRinp_cells : ∀ p : ℕ, 1 ≤ p →
      d2.cells (L.idxR inp) p =
        if p = 1 then some (s[0]?.getD blank, true) else some (blank, false) := by
    intro p hp
    by_cases h1 : p = 1
    · subst p
      rw [show 1 = d1.head (L.idxR inp) by rw [hd1_idxRinp_head]]
      rw [step_cells_at_head]
      rw [mkBridge_delta]
      simp [bridgeDelta, hd1_state, hd1_idxRinp_head, hd1_read, L.idxR_ne_zero,
        hd1_other_cells (L.idxR inp) (L.idxR_ne_zero inp) 1 (by omega)]
    · rw [step_cells_of_ne d1 (L.idxR inp) p (by rw [hd1_idxRinp_head]; exact h1)]
      simpa [h1] using hd1_other_cells (L.idxR inp) (L.idxR_ne_zero inp) p hp
  have hd2_other_cells : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → ∀ p : ℕ, 1 ≤ p →
      d2.cells j p = some (blank, false) := by
    intro j hj0 hjR p hp
    rw [step_cells_of_ne d1 j p (by rw [hd1_other_head j hj0 hjR]; omega)]
    exact hd1_other_cells j hj0 p hp
  -- State 2 loop: D k is the configuration after k copy steps.
  let D : ℕ → BM.Cfg := fun k => (MultitapeTM.step BM)^[k] d2
  let P : ℕ → Prop := fun k =>
    (D k).state = (Sum.inr 2 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    (D k).head L.inTape = 2 + k ∧
    (D k).head (L.idxR inp) = 2 + k ∧
    (∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → (D k).head j = 0) ∧
    (∀ j : Fin BM.k, (D k).cells j 0 = none) ∧
    (∀ p : ℕ, 1 ≤ p → (D k).cells L.inTape p = some (s[p-1]?.getD blank, false)) ∧
    (∀ p : ℕ, 1 ≤ p → (D k).cells (L.idxR inp) p =
      if p ≤ k + 1 then encAt (Tape.loaded blank s) p false else some (blank, false)) ∧
    (∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → ∀ p : ℕ, 1 ≤ p →
      (D k).cells j p = some (blank, false))
  have hP0 : P 0 := by
    dsimp [P, D]
    refine ⟨hd2_state, hd2_inTape_head, hd2_idxRinp_head, hd2_other_head, hd2_cells0,
      hd2_inTape_cells, ?_, hd2_other_cells⟩
    intro p hp
    rw [hd2_idxRinp_cells p hp]
    by_cases h1 : p = 1
    · subst p
      simp [encAt_loaded_false blank s 1 (by omega)]
    · have hnot : ¬ p ≤ 1 := by omega
      simp [h1, hnot]
  have hPstep : ∀ k : ℕ, k + 2 ≤ Ls → P k → P (k + 1) := by
    intro k hk hPk
    rcases hPk with ⟨hstate, hHeadIn, hHeadR, hHeadOther, hCells0, hCellsIn, hCellsR, hCellsOther⟩
    have hklt : k + 1 < Ls := by omega
    have hreadne : s[k+1]?.getD blank ≠ blank := getD_ne_blank blank s (k+1) hklt hsne
    have hcellIn_at : (D k).cells L.inTape (2+k) = some (s[k+1]?.getD blank, false) := by
      rw [hCellsIn (2+k) (by omega)]
      rw [show 2 + k - 1 = k + 1 by omega]
    have hcellR_at : (D k).cells (L.idxR inp) (2+k) = some (blank, false) := by
      rw [hCellsR (2+k) (by omega)]
      have hnot : ¬ 2 + k ≤ k + 1 := by omega
      simp [hnot]
    have hDnext : D (k+1) = MultitapeTM.step BM (D k) := by
      dsimp [D]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    dsimp [P]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hDnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, bridgeDelta, hstate, hHeadIn, hcellIn_at, hreadne]
    · rw [hDnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, bridgeDelta, hstate, hHeadIn, hcellIn_at, hreadne]
      omega
    · rw [hDnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, bridgeDelta, hstate, hHeadR, hHeadIn, hcellIn_at, hcellR_at, hreadne, L.idxR_ne_zero]
      omega
    · intro j hj0 hjR
      rw [hDnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, bridgeDelta, hstate, hHeadIn, hcellIn_at, hreadne,
        hHeadOther j hj0 hjR, hj0, hjR, hCells0 j]
    · intro j
      by_cases hh : (D k).head j = 0
      · rw [hDnext]
        rw [show 0 = (D k).head j by omega]
        rw [step_cells_at_head]
        rw [mkBridge_delta]
        simp [bcontent, bridgeDelta, hstate, hHeadIn, hcellIn_at, hreadne,
          hCells0 j, hHeadOther j, hh]
      · rw [hDnext]
        rw [step_cells_of_ne (D k) j 0 (by omega)]
        exact hCells0 j
    · intro p hp
      by_cases h1 : p = 2 + k
      · subst p
        rw [hDnext]
        rw [show 2 + k = (D k).head L.inTape by rw [hHeadIn]]
        rw [step_cells_at_head]
        rw [mkBridge_delta]
        simp [bcontent, bridgeDelta, hstate, hHeadIn, hcellIn_at, hreadne]
        rw [show k + 1 = 1 + k by omega]
      · rw [hDnext]
        rw [step_cells_of_ne (D k) L.inTape p (by rw [hHeadIn]; exact h1)]
        exact hCellsIn p hp
    · intro p hp
      by_cases h1 : p = 2 + k
      · subst p
        rw [hDnext]
        rw [show 2 + k = (D k).head (L.idxR inp) by rw [hHeadR]]
        rw [step_cells_at_head]
        rw [mkBridge_delta]
        simp [bcontent, bridgeDelta, hstate, hHeadR, hHeadIn, hcellIn_at, hcellR_at, hreadne, L.idxR_ne_zero]
        have hle : 2 + k ≤ (k + 1) + 1 := by omega
        have hne1 : 2 + k ≠ 1 := by omega
        simp [hne1, hle, encAt_loaded_false blank s (2+k) (by omega)]
        rw [show k + 1 = 1 + k by omega]
      · rw [hDnext]
        rw [step_cells_of_ne (D k) (L.idxR inp) p (by rw [hHeadR]; exact h1)]
        rw [hCellsR p hp]
        by_cases hle : p ≤ k + 1
        · have hle2 : p ≤ (k + 1) + 1 := by omega
          simp [hle, hle2]
        · have hnle2 : ¬ p ≤ (k + 1) + 1 := by omega
          simp [hle, hnle2]
    · intro j hj0 hjR p hp
      rw [hDnext]
      rw [step_cells_of_ne (D k) j p (by rw [hHeadOther j hj0 hjR]; omega)]
      exact hCellsOther j hj0 hjR p hp
  have hPall : ∀ k : ℕ, k ≤ Ls - 1 → P k := by
    intro k hk
    induction k with
    | zero => exact hP0
    | succ k ih =>
      exact hPstep k (by omega) (ih (by omega))
  -- Cells are preserved by one step of phase 3 / phase 4.
  have step3_preserves (d : BM.Cfg) (hs : d.state = (Sum.inr 3 : (Q × (I → Bool)) ⊕ Fin 9)) :
      ∀ j p, (MultitapeTM.step BM d).cells j p = d.cells j p := by
    intro j p
    by_cases hp : p = d.head j
    · subst p
      rw [step_cells_at_head]
      rw [mkBridge_delta]
      dsimp [bridgeDelta]
      rw [hs]
      simp only
      by_cases hread : d.cells (L.idxR inp) (d.head (L.idxR inp)) = none
      · simp [hread]
      · simp [hread]
        by_cases hcj : d.cells j (d.head j) = none
        · simp [hcj]
        · simp [hcj]
          by_cases hj : j = L.idxR inp <;> simp [hj]
    · rw [step_cells_of_ne d j p hp]
  have step4_preserves (d : BM.Cfg) (hs : d.state = (Sum.inr 4 : (Q × (I → Bool)) ⊕ Fin 9)) :
      ∀ j p, (MultitapeTM.step BM d).cells j p = d.cells j p := by
    intro j p
    by_cases hp : p = d.head j
    · subst p
      rw [step_cells_at_head]
      rw [mkBridge_delta]
      dsimp [bridgeDelta]
      rw [hs]
      simp only
      by_cases hcj : d.cells j (d.head j) = none
      · simp [hcj]
      · simp [hcj]
        by_cases hj : j = L.inTape ∨ j = L.outTape <;> simp [hj]
    · rw [step_cells_of_ne d j p hp]
  -- End of phase 2: blank detected on the input tape.
  have hPLast : P (Ls - 1) := hPall (Ls - 1) (by omega)
  rcases hPLast with ⟨hLastState, hLastHeadIn, hLastHeadR, hLastHeadOther, hLastCells0,
    hLastCellsIn, hLastCellsR, hLastCellsOther⟩
  let d2L : BM.Cfg := D (Ls - 1)
  let d3 : BM.Cfg := MultitapeTM.step BM d2L
  have hcellInEnd : d2L.cells L.inTape (Ls + 1) = some (blank, false) := by
    dsimp [d2L]
    rw [hLastCellsIn (Ls + 1) (by omega)]
    rw [show Ls + 1 - 1 = Ls by omega]
    have hget : s[Ls]? = none := List.getElem?_eq_none (by simp [Ls])
    simp [hget]
  have hcellRead : (D (Ls - 1)).cells L.inTape (2 + (Ls - 1)) = some (blank, false) := by
    simpa [d2L, show Ls + 1 = 2 + (Ls - 1) by omega] using hcellInEnd
  have hd3_state : d3.state = (Sum.inr 3 : (Q × (I → Bool)) ⊕ Fin 9) := by
    dsimp [d3, d2L, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bcontent, bridgeDelta, hLastState, hLastHeadIn, hcellRead]
  have hd3_headR : d3.head (L.idxR inp) = Ls + 1 := by
    dsimp [d3, d2L, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bcontent, bridgeDelta, hLastState, hLastHeadIn, hcellRead, hLastHeadR]
    omega
  have hd3_headIn : d3.head L.inTape = Ls + 1 := by
    dsimp [d3, d2L, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bcontent, bridgeDelta, hLastState, hLastHeadIn, hcellRead, hLastHeadIn]
    omega
  have hd3_headOther : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → d3.head j = 0 := by
    intro j hj0 hjR
    dsimp [d3, d2L, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bcontent, bridgeDelta, hLastState, hLastHeadIn, hcellRead,
      hLastHeadOther j hj0 hjR, hj0, hjR]
  have hd3_cells : ∀ j p, d3.cells j p = d2L.cells j p := by
    intro j p
    dsimp [d3, d2L]
    by_cases hp : p = d2L.head j
    · subst p
      rw [step_cells_at_head]
      rw [mkBridge_delta]
      simp [bcontent, bridgeDelta, hLastState, hLastHeadIn, hcellRead, d2L]
    · rw [step_cells_of_ne d2L j p hp]
  have hd3_cells0 : ∀ j : Fin BM.k, d3.cells j 0 = none := by
    intro j
    rw [hd3_cells]
    exact hLastCells0 j
  have hd3_inTape_cells : ∀ p : ℕ, 1 ≤ p →
      d3.cells L.inTape p = some (s[p-1]?.getD blank, false) := by
    intro p hp
    rw [hd3_cells]
    exact hLastCellsIn p hp
  have hd3_idxR_full : ∀ p : ℕ, 1 ≤ p →
      d3.cells (L.idxR inp) p = encAt (Tape.loaded blank s) p false := by
    intro p hp
    rw [hd3_cells]
    rw [hLastCellsR p hp]
    by_cases hle : p ≤ Ls
    · have hle' : p ≤ (Ls - 1) + 1 := by omega
      simp [hle', encAt_loaded_false blank s p hp]
    · have hn : Ls ≤ p - 1 := by omega
      have hget : s[p-1]? = none := List.getElem?_eq_none (by simpa [Ls] using hn)
      have hnle : ¬ p ≤ (Ls - 1) + 1 := by omega
      have hp1 : p ≠ 1 := by omega
      simp [hnle, hget, hp1, encAt_loaded_false blank s p hp]
  have hd3_other_cells : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp →
      ∀ p : ℕ, 1 ≤ p → d3.cells j p = some (blank, false) := by
    intro j hj0 hjR p hp
    rw [hd3_cells]
    exact hLastCellsOther j hj0 hjR p hp
  -- Phase 3 loop: rewind the R head of `inp` from Ls+1 down to 0.
  let E : ℕ → BM.Cfg := fun m => (MultitapeTM.step BM)^[m] d3
  let Rinv : ℕ → Prop := fun m =>
    (E m).state = (Sum.inr 3 : (Q × (I → Bool)) ⊕ Fin 9) ∧
    (E m).head (L.idxR inp) = Ls + 1 - m ∧
    (E m).head L.inTape = Ls + 1 ∧
    (∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → (E m).head j = 0) ∧
    (∀ j : Fin BM.k, ∀ p : ℕ, (E m).cells j p = d3.cells j p)
  have hQ0 : Rinv 0 := by
    dsimp [Rinv, E]
    refine ⟨hd3_state, ?_, hd3_headIn, hd3_headOther, ?_⟩
    · simpa using hd3_headR
    · intro j p
      rfl
  have hQstep : ∀ m : ℕ, m ≤ Ls → Rinv m → Rinv (m + 1) := by
    intro m hm hQm
    rcases hQm with ⟨hstate, hheadR, hheadIn, hheadOther, hcells⟩
    have hpos : 1 ≤ Ls + 1 - m := by omega
    have hcell_at : (E m).cells (L.idxR inp) (Ls + 1 - m) =
        encAt (Tape.loaded blank s) (Ls + 1 - m) false := by
      rw [hcells]
      exact hd3_idxR_full (Ls + 1 - m) hpos
    have hnonnone : (E m).cells (L.idxR inp) (Ls + 1 - m) ≠ none := by
      rw [hcell_at]
      simp [encAt]
    have hInCell : (E m).cells L.inTape (Ls + 1) = some (blank, false) := by
      rw [hcells]
      rw [hd3_inTape_cells (Ls + 1) (by omega)]
      rw [show Ls + 1 - 1 = Ls by omega]
      have hget : s[Ls]? = none := List.getElem?_eq_none (by simp [Ls])
      simp [hget]
    have hInNonnone : (E m).cells L.inTape (Ls + 1) ≠ none := by
      rw [hInCell]
      simp
    have hR0 : L.inTape ≠ L.idxR inp := (L.idxR_ne_zero inp).symm
    have hEnext : E (m + 1) = MultitapeTM.step BM (E m) := by
      dsimp [E]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    dsimp [Rinv]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hEnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, encAt, bridgeDelta, hstate, hheadR, hcell_at, hnonnone]
    · rw [hEnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, encAt, bridgeDelta, hstate, hheadR, hcell_at, hnonnone]
      omega
    · rw [hEnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, encAt, bridgeDelta, hstate, hheadR, hcell_at, hnonnone,
        hInCell, hInNonnone, hR0, hheadIn]
    · intro j hj0 hjR
      have hcell0j : (E m).cells j 0 = none := by
        rw [hcells]
        exact hd3_cells0 j
      rw [hEnext]
      dsimp [MultitapeTM.step]
      rw [mkBridge_delta]
      simp [bcontent, encAt, bridgeDelta, hstate, hheadR, hcell_at, hnonnone,
        hInCell, hInNonnone, hR0, hcell0j, hjR, hheadOther j hj0 hjR]
    · intro j p
      rw [hEnext]
      rw [step3_preserves (E m) hstate j p]
      exact hcells j p
  have hQall : ∀ m : ℕ, m ≤ Ls + 1 → Rinv m := by
    intro m hm
    induction m with
    | zero => exact hQ0
    | succ m ih =>
      exact hQstep m (by omega) (ih (by omega))
  -- End of phase 3: the R head of `inp` is parked at cell 0.
  have hQLast : Rinv (Ls + 1) := hQall (Ls + 1) (by omega)
  rcases hQLast with ⟨hQState, hQHeadR, hQHeadIn, hQHeadOther, hQcells⟩
  let d3m : BM.Cfg := E (Ls + 1)
  let d4 : BM.Cfg := MultitapeTM.step BM d3m
  have hd3m_state : d3m.state = (Sum.inr 3 : (Q × (I → Bool)) ⊕ Fin 9) := by simpa [d3m] using hQState
  have hd3m_headR : d3m.head (L.idxR inp) = 0 := by simpa [d3m] using hQHeadR
  have hd3m_headIn : d3m.head L.inTape = Ls + 1 := by simpa [d3m] using hQHeadIn
  have hd3m_headOther : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → d3m.head j = 0 := by
    simpa [d3m] using hQHeadOther
  have hd3m_cells : ∀ j p, d3m.cells j p = d3.cells j p := by simpa [d3m] using hQcells
  have hd3m_cell0R : d3m.cells (L.idxR inp) 0 = none := by
    rw [hd3m_cells]
    exact hd3_cells0 (L.idxR inp)
  have hd4_state : d4.state = (Sum.inr 4 : (Q × (I → Bool)) ⊕ Fin 9) := by
    dsimp [d4, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd3m_state, hd3m_headR, hd3m_cell0R]
  have hd4_headR : d4.head (L.idxR inp) = 0 := by
    dsimp [d4, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd3m_state, hd3m_headR, hd3m_cell0R]
  have hd4_headIn : d4.head L.inTape = Ls + 1 := by
    dsimp [d4, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd3m_state, hd3m_headR, hd3m_cell0R, hd3m_headIn]
  have hd4_headOther : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.idxR inp → d4.head j = 0 := by
    intro j hj0 hjR
    dsimp [d4, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd3m_state, hd3m_headR, hd3m_cell0R,
      hd3m_headOther j hj0 hjR, hj0, hjR]
  have hd4_cells : ∀ j p, d4.cells j p = d3m.cells j p := by
    intro j p
    dsimp [d4]
    rw [step3_preserves d3m hd3m_state j p]
  have hd4_cells0 : ∀ j : Fin BM.k, d4.cells j 0 = none := by
    intro j
    rw [hd4_cells, hd3m_cells, hd3_cells0]
  have hd4_cell0R : d4.cells (L.idxR inp) 0 = none := hd4_cells0 (L.idxR inp)
  have hd4_cellInEnd : d4.cells L.inTape (Ls + 1) = some (blank, false) := by
    rw [hd4_cells, hd3m_cells, hd3_cells]
    exact hcellInEnd
  -- Phase 4: all work heads advance from cell 0 to cell 1.
  let d5 : BM.Cfg := MultitapeTM.step BM d4
  have hd5_state : d5.state = (Sum.inr 5 : (Q × (I → Bool)) ⊕ Fin 9) := by
    dsimp [d5, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd4_state]
  have hd5_headR : d5.head (L.idxR inp) = 1 := by
    dsimp [d5, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd4_state, hd4_headR, hd4_cell0R, L.idxR_ne_zero, L.idxR_ne_one]
  have hd5_headIn : d5.head L.inTape = Ls + 1 := by
    dsimp [d5, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd4_state, hd4_headIn, hd4_cellInEnd, L.inTape_ne_outTape]
  have hd5_headOther : ∀ j : Fin BM.k, j ≠ L.inTape → j ≠ L.outTape →
      j ≠ L.idxR inp → d5.head j = 1 := by
    intro j hj0 hj1 hjR
    dsimp [d5, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd4_state, hd4_headOther j hj0 hjR, hd4_cells0 j, hj0, hj1, hjR]
  have hd5_cells : ∀ j p, d5.cells j p = d4.cells j p := by
    intro j p
    dsimp [d5]
    rw [step4_preserves d4 hd4_state j p]
  have hd5_cells_inp : ∀ p : ℕ, 1 ≤ p →
      d5.cells (L.idxR inp) p = encAt (Tape.loaded blank s) p false := by
    intro p hp
    rw [hd5_cells, hd4_cells, hd3m_cells]
    exact hd3_idxR_full p hp
  have hd5_cells_work : ∀ (j : Fin BM.k), j ≠ L.inTape → j ≠ L.idxR inp →
      ∀ p : ℕ, 1 ≤ p → d5.cells j p = some (blank, false) := by
    intro j hj0 hjR p hp
    rw [hd5_cells, hd4_cells, hd3m_cells]
    exact hd3_other_cells j hj0 hjR p hp
  have hd5_head_work : ∀ (j : Fin BM.k), j ≠ L.inTape → j ≠ L.outTape → d5.head j = 1 := by
    intro j hj0 hj1
    by_cases hji : j = L.idxR inp
    · subst j
      exact hd5_headR
    · exact hd5_headOther j hj0 hj1 hji
  -- Phase 5: mark every work-tape cell 1 as the boundary cell.
  let d6 : BM.Cfg := MultitapeTM.step BM d5
  have hd6_state : d6.state = Sum.inl (start, fun _ => false) := by
    dsimp [d6, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd5_state]
  have hd6_head_work : ∀ (j : Fin BM.k), j ≠ L.inTape → j ≠ L.outTape → d6.head j = 1 := by
    intro j hj0 hj1
    have hcell : d5.cells j 1 ≠ none := by
      by_cases hjR : j = L.idxR inp
      · subst j
        rw [hd5_cells_inp 1 (by omega)]
        simp [encAt_loaded_false blank s 1 (by omega)]
      · rw [hd5_cells_work j hj0 hjR 1 (by omega)]
        simp
    dsimp [d6, MultitapeTM.step]
    rw [mkBridge_delta]
    simp [bridgeDelta, hd5_state, hd5_head_work j hj0 hj1, hj0, hj1, hcell]
  have hd6_cell1_inp : d6.cells (L.idxR inp) 1 = some (s[0]?.getD blank, true) := by
    dsimp [d6]
    rw [show 1 = d5.head (L.idxR inp) by rw [hd5_headR]]
    rw [step_cells_at_head]
    rw [mkBridge_delta]
    simp [bcontent, bridgeDelta, hd5_state, hd5_headR, hd5_cells_inp 1 (by omega),
      encAt_loaded_false, L.idxR_ne_zero, L.idxR_ne_one]
  have hd6_cell1_work : ∀ (j : Fin BM.k), j ≠ L.inTape → j ≠ L.outTape →
      j ≠ L.idxR inp → d6.cells j 1 = some (blank, true) := by
    intro j hj0 hj1 hjR
    dsimp [d6]
    rw [show 1 = d5.head j by rw [hd5_head_work j hj0 hj1]]
    rw [step_cells_at_head]
    rw [mkBridge_delta]
    simp [bcontent, bridgeDelta, hd5_state, hj0, hj1, hd5_head_work j hj0 hj1,
      hd5_cells_work j hj0 hjR 1 (by omega)]
  have hd6_cells_ge2 : ∀ (j : Fin BM.k), j ≠ L.inTape → j ≠ L.outTape →
      ∀ p : ℕ, 2 ≤ p → d6.cells j p = d5.cells j p := by
    intro j hj0 hj1 p hp
    dsimp [d6]
    rw [step_cells_of_ne d5 j p (by rw [hd5_head_work j hj0 hj1]; omega)]
  -- Injectivity / disjointness of the physical work-tape indices.
  have hRR (i j : I) (h : L.idxR i = L.idxR j) : i = j := by
    apply L.e.injective
    apply Fin.ext
    have hv := congrArg Fin.val h
    simpa [Layout.idxR] using hv
  have hRL (i j : I) : L.idxR i ≠ L.idxL j := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [Layout.idxR, Layout.idxL] at hv
    omega
  -- Assemble the exact step count.
  have h01' : (MultitapeTM.step BM)^[1] d0 = d1 := by simp [d1]
  have h12' : (MultitapeTM.step BM)^[1] d1 = d2 := by simp [d2]
  have h02 : (MultitapeTM.step BM)^[2] d0 = d2 :=
    iterate_comp (MultitapeTM.step BM) 1 1 d0 d1 d2 h01' h12'
  have h2L : (MultitapeTM.step BM)^[Ls - 1] d2 = d2L := by rfl
  have hL3 : (MultitapeTM.step BM)^[1] d2L = d3 := by simp [d3]
  have h23 : (MultitapeTM.step BM)^[Ls] d2 = d3 := by
    have hpow : Ls = (Ls - 1) + 1 := by omega
    rw [hpow]
    exact iterate_comp (MultitapeTM.step BM) (Ls - 1) 1 d2 d2L d3 h2L hL3
  have h3m : (MultitapeTM.step BM)^[Ls + 1] d3 = d3m := by rfl
  have hm4 : (MultitapeTM.step BM)^[1] d3m = d4 := by simp [d4]
  have h34 : (MultitapeTM.step BM)^[Ls + 2] d3 = d4 := by
    have hpow : Ls + 2 = (Ls + 1) + 1 := by omega
    rw [hpow]
    exact iterate_comp (MultitapeTM.step BM) (Ls + 1) 1 d3 d3m d4 h3m hm4
  have h45' : (MultitapeTM.step BM)^[1] d4 = d5 := by simp [d5]
  have h56' : (MultitapeTM.step BM)^[1] d5 = d6 := by simp [d6]
  have h46 : (MultitapeTM.step BM)^[2] d4 = d6 :=
    iterate_comp (MultitapeTM.step BM) 1 1 d4 d5 d6 h45' h56'
  have h0d4 : (MultitapeTM.step BM)^[2 + Ls + (Ls + 2)] d0 = d4 :=
    iterate_comp (MultitapeTM.step BM) (2 + Ls) (Ls + 2) d0 d3 d4
      (iterate_comp (MultitapeTM.step BM) 2 Ls d0 d2 d3 h02 h23) h34
  have h0d6 : (MultitapeTM.step BM)^[2 * Ls + 6] d0 = d6 := by
    have hpow : 2 * Ls + 6 = (2 + Ls + (Ls + 2)) + 2 := by omega
    rw [hpow]
    exact iterate_comp (MultitapeTM.step BM) (2 + Ls + (Ls + 2)) 2 d0 d4 d6 h0d4 h46
  have hstepcount : 2 * (x.length + y.length) + 8 = 2 * Ls + 6 := by omega
  change Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
    (oaiInit start inp bit sep blank x y) (fun _ => false)
    ((MultitapeTM.step BM)^[2 * (x.length + y.length) + 8] d0)
  rw [hstepcount, h0d6]
  dsimp [Represent]
  refine ⟨hd6_state, ?_, ?_, ?_⟩
  · intro i p hp
    by_cases hi : i = inp
    · subst i
      by_cases hp1 : p = 1
      · subst p
        rw [hd6_cell1_inp]
        simp [oaiInit, s, encAt_loaded_false]
      · have hp2 : 2 ≤ p := by omega
        rw [hd6_cells_ge2 (L.idxR inp) (L.idxR_ne_zero inp) (L.idxR_ne_one inp) p hp2]
        rw [hd5_cells_inp p hp]
        simp [oaiInit, s, hp1, encAt_loaded_false]
    · have hidx : L.idxR i ≠ L.idxR inp := by
        intro h
        exact hi (hRR i inp h)
      by_cases hp1 : p = 1
      · subst p
        rw [hd6_cell1_work (L.idxR i) (L.idxR_ne_zero i) (L.idxR_ne_one i) hidx]
        simp [oaiInit, hi, encAt_loaded_false]
      · have hp2 : 2 ≤ p := by omega
        rw [hd6_cells_ge2 (L.idxR i) (L.idxR_ne_zero i) (L.idxR_ne_one i) p hp2]
        rw [hd5_cells_work (L.idxR i) (L.idxR_ne_zero i) hidx p hp]
        simp [oaiInit, hi, hp1, encAt_loaded_false blank [] p hp]
  · intro i p hp
    by_cases hp1 : p = 1
    · subst p
      rw [hd6_cell1_work (L.idxL i) (L.idxL_ne_zero i) (L.idxL_ne_one i) (hRL inp i).symm]
      simp [oaiInit, encAt_loaded_true]
    · have hp2 : 2 ≤ p := by omega
      rw [hd6_cells_ge2 (L.idxL i) (L.idxL_ne_zero i) (L.idxL_ne_one i) p hp2]
      rw [hd5_cells_work (L.idxL i) (L.idxL_ne_zero i) (hRL inp i).symm p hp]
      simp [oaiInit, hp1, encAt_loaded_true blank _ p hp]
  · intro i
    simp [oaiInit]
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · exact hd6_head_work (L.idxR i) (L.idxR_ne_zero i) (L.idxR_ne_one i)
    · exact hd6_head_work (L.idxL i) (L.idxL_ne_zero i) (L.idxL_ne_one i)
end OAI.Computability.IntegerMultiplication.BridgeV2


