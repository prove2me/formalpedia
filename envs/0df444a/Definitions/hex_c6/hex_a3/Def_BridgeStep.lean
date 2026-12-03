-- Prove2me | Definitions.hex_c6.hex_a3.Def_BridgeStep
-- name    : BridgeStep
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T04:59:57.454648+00:00
-- url     : https://prove2.me/theorems/c6a345b6-22f2-5263-8a3a-c408b48b64c3
-- title:
--   One-step simulation theorem for the OAI-to-multitape bridge
-- statement:
--   If a bridge configuration $d$ represents an OAI configuration $c$ and the OAI rule takes $c$ to the configuration with state $q$ and tapes $T_i.\mathrm{apply}(a_i,M_i)$, then one transition of `mkBridge` takes $d$ to a configuration representing that successor, with the side vector updated by the boundary-flag rule. Hence every OAI computation step is simulated by exactly one bridge step. Formalization Note: the theorem is `step_simulates`; it decomposes into control-state, cell-content, head-position, and side-vector components.

import Mathlib
import Definitions.hex_9a.hex_26.Def_BridgeRepresent
import Definitions.hex_cc.hex_4d.Def_TMRuleBridge

namespace OAI.Computability.IntegerMultiplication.Bridge
open IntMul
open OAI.Computability.IntegerMultiplication.TM
set_option autoImplicit false
set_option maxHeartbeats 0

variable {A Q I : Type} [Fintype A] [DecidableEq A] [Fintype Q] [Fintype I]

variable (L : Layout I) (bit : Bool → A) (sep blank : A) (inp out : I) (start : Q)
variable (m : TM.Rule A Q I)
variable (hbit : Function.Injective bit) (hbitsep : ∀ b, bit b ≠ sep)
variable (hbitblank : ∀ b, bit b ≠ blank) (hsepblank : sep ≠ blank)

/-- The active head's physical position in `mkBridge`. -/
def activeHead
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (side : I → Bool) (i : I) : ℕ :=
  d.head (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)

/-- One step of the bridge machine in the simulation phase simulates one step of the OAI
machine. -/
theorem step_simulates
    (c : Config A Q I) (side : I → Bool)
    (d : (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank).Cfg)
    (q : Q) (ops : I → A × TM.Move)
    (hRep : Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank c side d)
    (hstep : m c.pc (fun i => (c.tape i).view 0) = some (q, ops)) :
    Represent L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
      ⟨q, fun i => (c.tape i).apply (ops i)⟩
      (bridgeSide L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank d side ops)
      (MultitapeTM.step (mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank) d) := by
  classical
  let BM := mkBridge L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
  have hRepSaved := hRep
  dsimp [Represent] at hRep ⊢
  rcases hRep with ⟨hstate, hR, hL, hsides⟩
  have hscan : (fun i => bcontent blank
      (d.cells (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)
        (d.head (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)))) =
      (fun i => (c.tape i).view 0) := by
    funext i
    unfold activeIdx
    cases hs : side i
    · have hsi := (hsides i).1
      have hshead : headSide (c.tape i) = false := by rw [← hsi, hs]
      have hh := (hsides i).2
      simp [hs] at hh ⊢
      rw [hh.1, hR i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bcontent_encAt]
      rw [← hshead, encAddr_headCell]
      exact (tape_view_zero_absolute (c.tape i)).symm
    · have hsi := (hsides i).1
      have hshead : headSide (c.tape i) = true := by rw [← hsi, hs]
      have hh := (hsides i).2
      simp [hs] at hh ⊢
      rw [hh.1, hL i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bcontent_encAt]
      rw [← hshead, encAddr_headCell]
      exact (tape_view_zero_absolute (c.tape i)).symm
  have hstepA : m c.pc (fun i => bcontent blank
      (d.cells (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)
        (d.head (activeIdx L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank side i)))) =
      some (q, ops) := by
    rw [hscan]
    exact hstep
  dsimp [activeIdx] at hstepA
  have hheadR_ge : ∀ i, 1 ≤ d.head (L.idxR i) := by
    intro i
    cases hs : side i
    · have hh := (hsides i).2
      simp [hs] at hh
      rw [hh.1]
      exact one_le_headCell (c.tape i)
    · have hh := (hsides i).2
      simp [hs] at hh
      omega
  have hheadL_ge : ∀ i, 1 ≤ d.head (L.idxL i) := by
    intro i
    cases hs : side i
    · have hh := (hsides i).2
      simp [hs] at hh
      omega
    · have hh := (hsides i).2
      simp [hs] at hh
      rw [hh.1]
      exact one_le_headCell (c.tape i)
  have hcellR_nonnone : ∀ i, d.cells (L.idxR i) (d.head (L.idxR i)) ≠ none := by
    intro i
    rw [hR i (d.head (L.idxR i)) (hheadR_ge i)]
    simp [encAt]
  have hcellL_nonnone : ∀ i, d.cells (L.idxL i) (d.head (L.idxL i)) ≠ none := by
    intro i
    rw [hL i (d.head (L.idxL i)) (hheadL_ge i)]
    simp [encAt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- state
    dsimp [MultitapeTM.step]
    rw [hstate]
    simp only
    rw [hstepA]
    dsimp
    unfold bridgeSide activeFlag activeIdx
    congr 1
  · -- R cells
    intro i p hp
    dsimp [MultitapeTM.step]
    rw [hstate]
    simp only
    rw [hstepA]
    dsimp
    cases hs : side i
    · -- R active
      simp [hs, hcellR_nonnone i, L.idxR_ne_zero i, L.idxR_ne_one i, L.bandOf_idxR]
      have hh := (hsides i).2
      simp [hs] at hh
      rw [hh.1]
      have hshead : headSide (c.tape i) = false := by
        rw [← (hsides i).1, hs]
      by_cases hpcell : p = headCell (c.tape i)
      · subst p
        simp [Function.update]
        rw [hR i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bflag_encAt]
        simpa [hshead] using (encAt_apply_active (c.tape i) (ops i).1 (ops i).2).symm
      · simp [Function.update, hpcell]
        rw [hR i p hp]
        exact (encAt_apply_ne (c.tape i) (ops i).1 (ops i).2 p hp false (Or.inr hpcell)).symm
    · -- R inactive
      simp [hs, hcellR_nonnone i, L.idxR_ne_zero i, L.idxR_ne_one i, L.bandOf_idxR]
      rw [hR i p hp]
      have hshead : headSide (c.tape i) = true := by
        rw [← (hsides i).1, hs]
      exact (encAt_apply_ne (c.tape i) (ops i).1 (ops i).2 p hp false
        (Or.inl (by rw [hshead]; decide))).symm
  · -- L cells
    intro i p hp
    dsimp [MultitapeTM.step]
    rw [hstate]
    simp only
    rw [hstepA]
    dsimp
    cases hs : side i
    · -- L inactive
      simp [hs, hcellL_nonnone i, L.idxL_ne_zero i, L.idxL_ne_one i, L.bandOf_idxL]
      rw [hL i p hp]
      have hshead : headSide (c.tape i) = false := by
        rw [← (hsides i).1, hs]
      exact (encAt_apply_ne (c.tape i) (ops i).1 (ops i).2 p hp true
        (Or.inl (by rw [hshead]; decide))).symm
    · -- L active
      simp [hs, hcellL_nonnone i, L.idxL_ne_zero i, L.idxL_ne_one i, L.bandOf_idxL]
      have hh := (hsides i).2
      simp [hs] at hh
      rw [hh.1]
      have hshead : headSide (c.tape i) = true := by
        rw [← (hsides i).1, hs]
      by_cases hpcell : p = headCell (c.tape i)
      · subst p
        simp [Function.update]
        rw [hL i (headCell (c.tape i)) (one_le_headCell (c.tape i)), bflag_encAt]
        simpa [hshead] using (encAt_apply_active (c.tape i) (ops i).1 (ops i).2).symm
      · simp [Function.update, hpcell]
        rw [hL i p hp]
        exact (encAt_apply_ne (c.tape i) (ops i).1 (ops i).2 p hp true (Or.inr hpcell)).symm
  · -- side and heads
    intro i
    constructor
    · exact bridgeSide_eq_headSide L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
        c side d ops hRepSaved i
    · -- heads
      dsimp [MultitapeTM.step]
      rw [hstate]
      simp only
      rw [hstepA]
      dsimp
      have hside' := bridgeSide_eq_headSide L bit sep blank inp out start m hbit hbitsep hbitblank hsepblank
        c side d ops hRepSaved i
      rw [hside']
      rcases hpair : ops i with ⟨ai, mvi⟩
      cases hs : side i
      · -- R active
        simp [hs, hcellR_nonnone i, hcellL_nonnone i, L.idxR_ne_zero i, L.idxR_ne_one i,
          L.idxL_ne_zero i, L.idxL_ne_one i, L.bandOf_idxR, L.bandOf_idxL]
        have hh := (hsides i).2
        simp [hs] at hh
        have hshead : headSide (c.tape i) = false := by rw [← (hsides i).1, hs]
        rw [hR i (d.head (L.idxR i)) (hheadR_ge i), bflag_encAt]
        have hstep_head := headStep_matches (c.tape i) (ops i).1 (ops i).2
        rw [hshead] at hstep_head
        unfold headStep at hstep_head
        cases hmv : (ops i).2 <;> simp [hmv] at hstep_head ⊢
        all_goals
          split_ifs at hstep_head ⊢ <;> simp_all [hh.2]
      · -- L active
        simp [hs, hcellR_nonnone i, hcellL_nonnone i, L.idxR_ne_zero i, L.idxR_ne_one i,
          L.idxL_ne_zero i, L.idxL_ne_one i, L.bandOf_idxR, L.bandOf_idxL]
        have hh := (hsides i).2
        simp [hs] at hh
        have hshead : headSide (c.tape i) = true := by rw [← (hsides i).1, hs]
        rw [hL i (d.head (L.idxL i)) (hheadL_ge i), bflag_encAt]
        have hstep_head := headStep_matches (c.tape i) (ops i).1 (ops i).2
        rw [hshead] at hstep_head
        unfold headStep at hstep_head
        cases hmv : (ops i).2 <;> simp [hmv] at hstep_head ⊢
        all_goals
          split_ifs at hstep_head ⊢ <;> simp_all [hh.2]

end OAI.Computability.IntegerMultiplication.Bridge


