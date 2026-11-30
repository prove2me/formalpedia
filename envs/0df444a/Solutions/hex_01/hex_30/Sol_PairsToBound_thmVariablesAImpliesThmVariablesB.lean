-- Prove2me | solution 1 for PairsToBound.thmVariablesAImpliesThmVariablesB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:26:14.019206+00:00
-- url     : https://prove2.me/submissions/5f6b7951-bdab-4bfd-bfd8-6eae0ec36baf

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_6c.hex_4a.Def_PairsToBound_Defs
import Definitions.hex_9f.hex_5c.Def_PairsToBound_Pairs
import Definitions.hex_d8.hex_3a.Def_PairsToBound_Arith
import Definitions.hex_8a.hex_06.Def_PairsToBound_Width
import Definitions.hex_e3.hex_16.Def_PairsToBound_FrontEnd
import Definitions.hex_40.hex_b4.Def_PairsToBound_Exhaust
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_b9.hex_1d.Def_UniformInK_Top_Time
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Theorems.hex_0e.hex_d3.Thm_PairsToBound_thmVariablesBFromThmVariablesA
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_ff.hex_ff.Thm_P2M_GeneralPieces_x_Of_ge_2a558e3f9765
import Theorems.hex_4e.hex_b0.Thm_PairsToBound_thePairsSatisfyTheHypothesis
import Theorems.hex_f8.hex_1f.Thm_PairsToBound_thetaOfThePairs


set_option autoImplicit false
section
section
open PairsToBound
open Turing Groundwork PaddedDescent.F ClauseBound.Alg Wrap TwoMachines MainTheoremForms VariableBound.Paper
open Sat3 (CNF)
namespace PairsToBound
theorem _root_.solution : ThmVariablesAImpliesThmVariablesB := by
  intro hVariablesA hB
  obtain ⟨c, P, A, val, hP, -⟩ := hB
  obtain ⟨C₀, Cp, h⟩ := thePairsSatisfyTheHypothesis c
  obtain ⟨Q, hpoly, hK, -, -, hprec⟩ := h P A val hP
  obtain ⟨M, C', hfin, hM⟩ := hVariablesA _ _ _ C₀ Q hpoly RecursionWithPieces.prec Cp hprec
  have he : ∀ l : ℕ, Levels.Gen.e (1 / Real.sqrt 2) (GeneralPieces.x₀Of c) l ≤ ((3 * GeneralPieces.x₀Of c + 6 : ℕ) : ℝ) / Real.sqrt (lg ((RecursionWithPieces.solverAB P val c).K (Q.idx l))) := fun l => by
    rw [hK]
    obtain ⟨-, -, -, -, -, h6⟩ := thetaOfThePairs (GeneralPieces.x₀Of c) l (GeneralPieces.x₀Of_ge c)
    refine h6.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hx : (0 : ℝ) ≤ (GeneralPieces.x₀Of c : ℝ) := Nat.cast_nonneg _
    have hs : Real.sqrt (3 * (GeneralPieces.x₀Of c : ℝ) + 6) ≤ 3 * (GeneralPieces.x₀Of c : ℝ) + 6 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have hs0 := Real.sqrt_nonneg (3 * (GeneralPieces.x₀Of c : ℝ) + 6)
    push_cast
    linarith
  obtain ⟨⟨Mb, c', qb, pre, test, K₁, K₂, N, q₀, q, -, hMb, -, -, hpre, -, htest, hfN, -, hCh⟩, hall⟩ := thmVariablesBFromThmVariablesA _ _ _ C₀ Q _ he M C' hfin hM
  obtain ⟨C, hC⟩ := hall Mb c' hMb pre test hpre htest N q hCh
  exact ⟨N, C, hfN, hC⟩
end PairsToBound
