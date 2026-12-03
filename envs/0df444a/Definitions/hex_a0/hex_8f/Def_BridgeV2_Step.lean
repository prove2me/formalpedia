-- Prove2me | Definitions.hex_a0.hex_8f.Def_BridgeV2_Step
-- name    : BridgeV2_Step
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-03T07:36:56.016074+00:00
-- url     : https://prove2.me/theorems/a08fefb7-d61b-50dd-9821-8ea1472a0a00
-- title:
--   One-step simulation for the corrected bridge
-- statement:
--   If a bridge configuration represents an OAI configuration $c$ and the OAI rule takes $c$ to a successor with updated state and tapes, then one transition of the corrected bridge machine reaches a configuration representing that successor. The proof treats the control state, all cell contents, both strip heads, and the side vector separately. Formalization Note: the theorem is `step_simulates`; it is the local core of the full simulation argument.

import Mathlib
import Definitions.hex_86.hex_bd.Def_BridgeV2_Represent
import Definitions.hex_db.hex_c2.Def_BridgeV2_TMRule

namespace OAI.Computability.IntegerMultiplication.BridgeV2
open IntMul
open OAI.Computability.IntegerMultiplication.TM
open OAI.Computability.IntegerMultiplication.Bridge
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
    dsimp [MultitapeTM.step, bridgeDelta]
    rw [hstate]
    simp only
    rw [hstepA]
    dsimp [bridgeDelta]
    unfold bridgeSide activeFlag activeIdx
    congr 1
  · -- R cells
    intro i p hp
    dsimp [MultitapeTM.step, bridgeDelta]
    rw [hstate]
    simp only
    rw [hstepA]
    dsimp [bridgeDelta]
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
    dsimp [MultitapeTM.step, bridgeDelta]
    rw [hstate]
    simp only
    rw [hstepA]
    dsimp [bridgeDelta]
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
      dsimp [MultitapeTM.step, bridgeDelta]
      rw [hstate]
      simp only
      rw [hstepA]
      dsimp [bridgeDelta]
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

end OAI.Computability.IntegerMultiplication.BridgeV2


