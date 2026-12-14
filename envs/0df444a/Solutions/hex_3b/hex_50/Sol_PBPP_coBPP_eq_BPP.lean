-- Prove2me | solution 1 for PBPP.coBPP_eq_BPP
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T18:04:23.635142+00:00
-- url     : https://prove2.me/submissions/f577d38c-f986-4dd4-a307-ba1f87715d7f

import Mathlib
import Definitions.hex_77.hex_d7.Def_PBPP_BitstringEncoding
import Definitions.hex_83.hex_85.Def_PBPP_Complexity
set_option autoImplicit false

open Turing

theorem PBPPAux_not_polyTime (R : List Bool × List Bool → Bool) (h : PBPP.IsPolyTime R) :
    PBPP.IsPolyTime (fun a => !R a) := by
  obtain ⟨h⟩ := h
  refine ⟨{ tm := h.tm
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet.trans (Equiv.boolNot)
            time := h.time
            outputsFun := ?_ }⟩
  intro a
  have := h.outputsFun a
  have e : List.map (h.outputAlphabet.trans Equiv.boolNot).invFun (
      (PBPP.BitstringEncoding.toEncoding (α := Bool)).encode (!R a)) =
      List.map h.outputAlphabet.invFun ((PBPP.BitstringEncoding.toEncoding (α := Bool)).encode (R a)) := by
    show List.map (fun x => h.outputAlphabet.symm (!x)) [!R a] = List.map h.outputAlphabet.symm [R a]
    simp
  rw [e]
  exact this

theorem PBPPAux_compl (L : PBPP.DecisionProblem) (hL : L ∈ PBPP.BPP) : Lᶜ ∈ PBPP.BPP := by
  obtain ⟨p, R, hR, hp⟩ := hL
  refine ⟨p, fun a => !R a, PBPPAux_not_polyTime R hR, fun x => ?_⟩
  have hc : (Finset.univ.filter fun r : Fin (p.eval x.length) → Bool =>
      (fun a => !R a) (x, List.ofFn r) = Lᶜ x) =
      Finset.univ.filter fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = L x := by
    apply Finset.filter_congr
    intro r _
    simp [Pi.compl_apply]
  rw [hc]
  exact hp x

theorem solution : { L | Lᶜ ∈ PBPP.BPP } = PBPP.BPP := by
  ext L
  constructor
  · intro h
    have := PBPPAux_compl _ h
    rwa [compl_compl] at this
  · intro h
    exact PBPPAux_compl L h
