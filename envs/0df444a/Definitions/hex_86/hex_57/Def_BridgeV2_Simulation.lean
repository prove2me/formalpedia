-- Prove2me | Definitions.hex_86.hex_57.Def_BridgeV2_Simulation
-- name    : BridgeV2_Simulation
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T13:17:11.390706+00:00
-- url     : https://prove2.me/theorems/8657423e-e13d-5a9a-ba3f-d9a58caf3a96
-- title:
--   Exact-step simulation and output invariants
-- statement:
--   Every trace of the bidirectional source machine lifts step-for-step to the multitape bridge after initialization; output-tape invariants are preserved until the dedicated copy states are entered, and remain true afterwards.
--
--   This is the core correctness statement for the BridgeV2 construction: it packages initialization, simulation, halting detection and output-tape hygiene into one reusable invariant.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes, November 24 2026, preprint, p. 5, Theorem 5.1; Lean formalization in ComparatorChallenges/NearSquareRootMultiplication.lean.

import Mathlib
import Definitions.hex_14.hex_74.Def_BridgeV2_Init
import Definitions.hex_98.hex_99.Def_BridgeV2_Output

namespace OAI.Computability.IntegerMultiplication.BridgeV2
open IntMul
open OAI.Computability.IntegerMultiplication.TM
open OAI.Computability.IntegerMultiplication.Bridge
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I] [DecidableEq I]
variable {L : Layout I} {bit : Bool → A} {sep blank : A} {inp out : I} {start : Q}
variable {m : TM.Rule A Q I}
variable {hbit : Function.Injective bit} {hbitsep : ∀ b, bit b ≠ sep}
variable {hbitblank : ∀ b, bit b ≠ blank} {hsepblank : sep ≠ blank}

/-- The four reachability invariants required by `output_copy_correct`. -/
def bridgeInv (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg) : Prop :=
  d.cells (L.idxR out) 0 = none ∧
  d.cells (L.outTape) 0 = none ∧
  d.head (L.outTape) = 0 ∧
  ∀ p : ℕ, 1 ≤ p → d.cells (L.outTape) p = (some (blank, false) : BSym A)

/-- States from which the output tape is irreversibly left behind. -/
def bridgeBadState (s : (Q × (I → Bool)) ⊕ Fin 9) : Prop :=
  s = Sum.inr 6 ∨ s = Sum.inr 7 ∨ s = Sum.inr 8

/-! ### Generic step lemmas -/

/-- Cell 0 of any tape is never changed: when the head is there, `finalDest` rewrites it
with the very contents it read (namely `none`). -/
lemma bridge_cell0_step (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (j : Fin (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).k)
    (h : d.cells j 0 = none) :
    (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d).cells j 0 = none := by
  classical
  by_cases hj : d.head j = 0
  · rw [show 0 = d.head j by omega]
    rw [step_cells_at_head]
    rw [mkBridge_delta]
    have haj : d.cells j (d.head j) = none := by
      rw [hj]
      exact h
    cases hst : d.state with
    | inr c =>
        fin_cases c <;> dsimp [bridgeDelta] <;> (try split_ifs) <;> simp_all [Function.update, haj]
    | inl st =>
        dsimp [bridgeDelta]
        split <;> (try split_ifs) <;> simp_all [Function.update, haj]
  · rw [step_cells_of_ne d j 0 (by omega)]
    exact h

/-- In states 0..5 (and 8) the output tape is untouched. -/
lemma bridge_outTape_unchanged_of_state
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (c : Fin 9) (hc : (c : ℕ) ≠ 6 ∧ (c : ℕ) ≠ 7)
    (hs : d.state = Sum.inr c) :
    (∀ p : ℕ, (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d).cells L.outTape p = d.cells L.outTape p) ∧
    (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d).head L.outTape = d.head L.outTape := by
  classical
  have hOut : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).outTape = L.outTape :=
    mkBridge_outTape L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hnot : L.outTape ≠ L.inTape := L.inTape_ne_outTape.symm
  have hR : L.outTape ≠ L.idxR inp := (L.idxR_ne_one inp).symm
  have hL : L.outTape ≠ L.idxL inp := (L.idxL_ne_one inp).symm
  have hband : L.bandOf L.outTape = none := by
    simp [Layout.bandOf, Layout.outTape]
  constructor
  · intro p
    by_cases hp : p = d.head L.outTape
    · subst p
      dsimp [MultitapeTM.step]
      rw [hs]
      by_cases hnone : d.cells L.outTape (d.head L.outTape) = none <;>
      by_cases hb2 : bcontent blank (d.cells L.inTape (d.head L.inTape)) = blank <;>
      by_cases h3 : d.cells (L.idxR inp) (d.head (L.idxR inp)) = none <;>
        fin_cases c <;>
          simp [bridgeDelta, hnot, hR, hL, hband, hnone, hb2, h3, Function.update] at hc ⊢
    · dsimp [MultitapeTM.step]
      rw [hs]
      by_cases hnone : d.cells L.outTape (d.head L.outTape) = none <;>
      by_cases hb2 : bcontent blank (d.cells L.inTape (d.head L.inTape)) = blank <;>
      by_cases h3 : d.cells (L.idxR inp) (d.head (L.idxR inp)) = none <;>
        fin_cases c <;>
          simp [bridgeDelta, hnot, hR, hL, hband, hnone, hb2, h3, Function.update, hp] at hc ⊢
  · dsimp [MultitapeTM.step]
    rw [hs]
    by_cases hnone : d.cells L.outTape (d.head L.outTape) = none <;>
    by_cases hb2 : bcontent blank (d.cells L.inTape (d.head L.inTape)) = blank <;>
    by_cases h3 : d.cells (L.idxR inp) (d.head (L.idxR inp)) = none <;>
      fin_cases c <;>
        simp [bridgeDelta, hnot, hR, hL, hband, hnone, hb2, h3] at hc ⊢

/-- In any state other than 6 and 7 the output tape is untouched. -/
lemma bridge_outTape_unchanged_of_not_bad
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hnb : ¬ bridgeBadState d.state) :
    (∀ p : ℕ, (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d).cells L.outTape p = d.cells L.outTape p) ∧
    (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d).head L.outTape = d.head L.outTape := by
  classical
  cases hs : d.state with
  | inl st =>
      have hOut : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).outTape = L.outTape :=
        mkBridge_outTape L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
      have hnot : L.outTape ≠ L.inTape := L.inTape_ne_outTape.symm
      have hband : L.bandOf L.outTape = none := by
        simp [Layout.bandOf, Layout.outTape]
      constructor
      · intro p
        by_cases hp : p = d.head L.outTape
        · subst p
          dsimp [MultitapeTM.step]
          rw [hs]
          dsimp [bridgeDelta]
          rcases hm : m st.1 (fun i => bcontent blank (d.cells
              (if st.2 i = true then L.idxL i else L.idxR i)
              (d.head (if st.2 i = true then L.idxL i else L.idxR i)))) with _ | ⟨q, ops⟩ <;>
            by_cases hnone : d.cells L.outTape (d.head L.outTape) = none <;>
              simp [hm, hnot, hband, hnone, Function.update]
        · dsimp [MultitapeTM.step]
          rw [hs]
          dsimp [bridgeDelta]
          rcases hm : m st.1 (fun i => bcontent blank (d.cells
              (if st.2 i = true then L.idxL i else L.idxR i)
              (d.head (if st.2 i = true then L.idxL i else L.idxR i)))) with _ | ⟨q, ops⟩ <;>
            by_cases hnone : d.cells L.outTape (d.head L.outTape) = none <;>
              simp [hm, hnot, hband, hnone, Function.update, hp]
      · dsimp [MultitapeTM.step]
        rw [hs]
        dsimp [bridgeDelta]
        rcases hm : m st.1 (fun i => bcontent blank (d.cells
            (if st.2 i = true then L.idxL i else L.idxR i)
            (d.head (if st.2 i = true then L.idxL i else L.idxR i)))) with _ | ⟨q, ops⟩ <;>
          by_cases hnone : d.cells L.outTape (d.head L.outTape) = none <;>
            simp [hm, hnot, hband, hnone]
  | inr c =>
      have hc6 : (c : ℕ) ≠ 6 := by
        intro hc
        apply hnb
        dsimp [bridgeBadState]
        rw [hs]
        exact Or.inl (congrArg Sum.inr (Fin.ext hc))
      have hc7 : (c : ℕ) ≠ 7 := by
        intro hc
        apply hnb
        dsimp [bridgeBadState]
        rw [hs]
        exact Or.inr (Or.inl (congrArg Sum.inr (Fin.ext hc)))
      exact bridge_outTape_unchanged_of_state d c ⟨hc6, hc7⟩ hs

/-- Once in state 6, 7 or 8 the bridge never returns to the simulation states. -/
lemma bridgeBadState_step (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hb : bridgeBadState d.state) :
    bridgeBadState (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d).state := by
  classical
  dsimp [bridgeBadState] at hb ⊢
  rcases hb with h | h | h
  · dsimp [MultitapeTM.step]
    rw [h]
    dsimp [bridgeDelta]
    split_ifs <;> simp
  · dsimp [MultitapeTM.step]
    rw [h]
    dsimp [bridgeDelta]
    split_ifs <;> simp
  · dsimp [MultitapeTM.step]
    rw [h]
    dsimp [bridgeDelta]
    simp

lemma bridgeBadState_iter (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hb : bridgeBadState d.state) :
    ∀ k : ℕ, bridgeBadState ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[k] d).state := by
  intro k
  induction k with
  | zero => simpa using hb
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact bridgeBadState_step _ ih

/-- One non-outputting step preserves all four invariants. -/
lemma bridgeInv_step_of_not_bad
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (hnb : ¬ bridgeBadState d.state) (hInv : bridgeInv d) :
    bridgeInv (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d) := by
  classical
  rcases hInv with ⟨hzR, hzO, hhO, hblankO⟩
  have hout := bridge_outTape_unchanged_of_not_bad d hnb
  refine ⟨bridge_cell0_step d (L.idxR out) hzR, ?_, ?_, ?_⟩
  · exact bridge_cell0_step d L.outTape hzO
  · rw [hout.2]
    exact hhO
  · intro p hp
    rw [hout.1 p]
    exact hblankO p hp

/-- During simulation (control state `Sum.inl`) one step preserves the invariants. -/
lemma bridgeInv_step_sim
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (q : Q) (side : I → Bool) (hs : d.state = Sum.inl (q, side)) (hInv : bridgeInv d) :
    bridgeInv (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d) := by
  apply bridgeInv_step_of_not_bad d
  · dsimp [bridgeBadState]
    rw [hs]
    simp
  · exact hInv

/-- The invariants already hold on the raw initial configuration. -/
lemma bridgeInv_initCfg (x y : List Bool) :
    bridgeInv (MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y) := by
  classical
  have hIn : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).inTape = L.inTape :=
    mkBridge_inTape L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hStart : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).startSym = (none : BSym A) :=
    mkBridge_startSym L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hBlank : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).blank = (some (blank, false) : BSym A) :=
    mkBridge_blank L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  dsimp [bridgeInv]
  constructor
  · dsimp [MultitapeTM.initCfg]
    rw [if_neg]
    · simp [MultitapeTM.tapeOf, hStart]
    · rw [hIn]
      exact L.idxR_ne_zero out
  constructor
  · dsimp [MultitapeTM.initCfg]
    rw [if_neg]
    · simp [MultitapeTM.tapeOf, hStart]
    · rw [hIn]
      exact L.inTape_ne_outTape.symm
  constructor
  · dsimp [MultitapeTM.initCfg]
  · intro p hp
    dsimp [MultitapeTM.initCfg]
    rw [if_neg]
    · unfold MultitapeTM.tapeOf
      cases p with
      | zero => omega
      | succ q => simp [hBlank]
    · rw [hIn]
      exact L.inTape_ne_outTape.symm

/-- The invariants hold at the end of the initialization phase. Initialization never
enters states 6, 7 or 8: otherwise, by `bridgeBadState_iter`, the end state could not be
the simulation state supplied by `init_represent`. -/
lemma bridgeInv_init (x y : List Bool) :
    bridgeInv ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[2 * (x.length + y.length) + 8]
      (MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y)) := by
  classical
  let d0 : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg :=
    MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y
  let N : ℕ := 2 * (x.length + y.length) + 8
  have hstateN : ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[N] d0).state =
      Sum.inl (start, fun _ => false) := by
    have hRep := init_represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank x y
    simpa [d0, N, oaiInit] using hRep.1
  have hnotbad : ∀ k : ℕ, k ≤ N →
      ¬ bridgeBadState ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[k] d0).state := by
    intro k hk hb
    have hbN : bridgeBadState ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[N] d0).state := by
      have hEq : N = (N - k) + k := by omega
      rw [hEq, Function.iterate_add_apply]
      exact bridgeBadState_iter ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[k] d0) hb (N - k)
    rw [hstateN] at hbN
    dsimp [bridgeBadState] at hbN
    simp at hbN
  have hInvAll : ∀ k : ℕ, k ≤ N →
      bridgeInv ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[k] d0) := by
    intro k hk
    induction k with
    | zero => simpa [d0] using bridgeInv_initCfg x y
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact bridgeInv_step_of_not_bad _ (hnotbad k (by omega)) (ih (by omega))
  simpa [N, d0] using hInvAll N (by omega)

/-! ### Full simulation -/

/-- Exact-step simulation: every OAI trace lifts to the bridge. -/
theorem simulate_trace (x y : List Bool) (t : ℕ) (c : Config A Q I)
    (tr : Trace (TM.advance m) (oaiInit start inp bit sep blank x y) t c) :
    ∃ side : I → Bool,
      Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side
        ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[2 * (x.length + y.length) + 8 + t]
          (MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y)) ∧
      bridgeInv ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[2 * (x.length + y.length) + 8 + t]
          (MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y)) := by
  classical
  let N : ℕ := 2 * (x.length + y.length) + 8
  let d0 : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg :=
    MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y
  generalize hinit : oaiInit start inp bit sep blank x y = init at tr
  have hrel : ∀ (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
      (side : I → Bool),
      Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank init side d →
      bridgeInv d →
      ∃ side' : I → Bool,
        Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side'
          ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[t] d) ∧
        bridgeInv ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[t] d) := by
    refine Trace.rec (motive := fun (cfg0 : Config A Q I) (t0 : ℕ) (c0 : Config A Q I)
        (_ : Trace (TM.advance m) cfg0 t0 c0) =>
        ∀ (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
          (sd : I → Bool),
          Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank cfg0 sd d →
          bridgeInv d →
          ∃ sd' : I → Bool,
            Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c0 sd'
              ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[t0] d) ∧
            bridgeInv ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[t0] d)) ?_ ?_ tr
    · intro cfg0 d sd hRep hInv
      exact ⟨sd, hRep, hInv⟩
    · intro c0 c1 c2 n hstep tr' ih d sd hRep hInv
      have hRepState : d.state = Sum.inl (c0.pc, sd) := by
        dsimp [Represent] at hRep
        exact hRep.1
      rcases hq : m c0.pc (fun i => (c0.tape i).view 0) with _ | ⟨q, ops⟩
      · simp [TM.advance, hq] at hstep
      · simp [TM.advance, hq] at hstep
        subst c1
        have hRep' := step_simulates L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
          c0 sd d q ops hRep hq
        have hInv' := bridgeInv_step_sim d c0.pc sd hRepState hInv
        rw [show 1 + n = n + 1 by omega, Function.iterate_succ_apply]
        exact ih (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d)
          (bridgeSide L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank d sd ops) hRep' hInv'
  have hRepInit : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank init (fun _ => false)
      ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[N] d0) := by
    simpa [N, d0, ← hinit] using init_represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank x y
  have hInvInit : bridgeInv ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[N] d0) := by
    simpa [N, d0] using bridgeInv_init x y
  rcases hrel ((MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[N] d0)
      (fun _ => false) hRepInit hInvInit with ⟨side, hRep, hInv⟩
  refine ⟨side, ?_, ?_⟩
  · simpa [N, d0, Function.iterate_add_apply, Nat.add_comm] using hRep
  · simpa [N, d0, Function.iterate_add_apply, Nat.add_comm] using hInv

/-- Halting traces: one further bridge step enters state 6 and the invariants survive. -/
theorem simulate_trace_halt (x y : List Bool) (t : ℕ) (c : Config A Q I)
    (tr : Trace (TM.advance m) (oaiInit start inp bit sep blank x y) t c)
    (halt : TM.advance m c = none) :
    ∃ side : I → Bool,
      let D := (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[2 * (x.length + y.length) + 8 + t]
        (MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y)
      Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side D ∧
      bridgeInv D ∧
      (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) D).state =
          (Sum.inr 6 : (Q × (I → Bool)) ⊕ Fin 9) ∧
      bridgeInv (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) D) := by
  classical
  rcases simulate_trace x y t c tr with ⟨side, hRep, hInv⟩
  let D := (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank))^[2 * (x.length + y.length) + 8 + t]
    (MultitapeTM.initCfg (M:=(mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank)) x y)
  have haltM : m c.pc (fun i => (c.tape i).view 0) = none := by
    simpa [TM.advance] using halt
  have h6 := enter_state6 L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
    c side D hRep haltM
  rcases h6 with ⟨hstate6, hcells, hhead⟩
  refine ⟨side, hRep, hInv, ?_, ?_⟩
  · simpa [D] using hstate6
  · rcases hInv with ⟨hzR, hzO, hhO, hblankO⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcells]
      exact hzR
    · rw [hcells]
      exact hzO
    · rw [hhead]
      exact hhO
    · intro p hp
      rw [hcells]
      exact hblankO p hp

end OAI.Computability.IntegerMultiplication.BridgeV2


