-- Prove2me | solution 1 for NamesInOrder.closed_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:17:05.953664+00:00
-- url     : https://prove2.me/submissions/e5ff305c-19f9-45a3-9927-985652b5daf9

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_90.hex_cb.Def_NamesInOrder_Defs
import Definitions.hex_88.hex_9c.Def_MainRoute_GeneralMain
import Definitions.hex_fe.hex_f8.Def_MainRoute_General
import Definitions.hex_81.hex_ce.Def_MainRoute_EveryMachine
import Definitions.hex_38.hex_51.Def_TwoMachines_Main
import Definitions.hex_f6.hex_cd.Def_MinOfBounds_Main
import Definitions.hex_8e.hex_c9.Def_MinOfBounds_Rename
import Definitions.hex_cd.hex_be.Def_MinOfBounds_Arith
import Definitions.hex_5c.hex_a4.Def_PairsToBound_Main
import Definitions.hex_a5.hex_c3.Def_Wrap_Main
import Definitions.hex_6d.hex_35.Def_Wrap_Sim
import Definitions.hex_09.hex_bd.Def_ToTuring_Closure_Basic
import Definitions.hex_25.hex_0d.Def_VariableBound_Paper_Arith
import Definitions.hex_13.hex_b3.Def_VariableBound_Paper_Forms
import Definitions.hex_d0.hex_68.Def_GeneralPieces_Main
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_27.hex_7f.Def_GeneralPieces_Tied_Bound
import Definitions.hex_06.hex_cb.Def_NamesInOrder_Chain
import Theorems.hex_3b.hex_8a.Thm_NamesInOrder_builtIsAssembledDirectly
import Theorems.hex_8c.hex_0e.Thm_AppRunningTime_thmHalfPieces
import Theorems.hex_26.hex_a4.Thm_GeneralPieces_thmHalfPieces
import Theorems.hex_70.hex_ac.Thm_GeneralPieces_thmHalfPieces_iff
import Theorems.hex_6a.hex_b8.Thm_VariableBound_Net_Main_val


set_option autoImplicit false
section
section
open NamesInOrder
open Turing Groundwork PaddedDescent.F ClauseBound.Alg Wrap TwoMachines MainTheoremForms MinOfBounds PairsToBound MainRoute
open Sat3 (CNF)
namespace NamesInOrder
theorem _root_.solution (hAll : ForAllPieces) : MainTheoremAllOccur ∧ CorMinAllOccur := by
  obtain ⟨c, P₀, A', val, h⟩ := GeneralPieces.thmHalfPieces_iff.1 AppRunningTime.thmHalfPieces
  obtain ⟨n₀, hn₀⟩ := hAll c P₀ A' val h
  obtain ⟨-, hN, N, hB⟩ := hn₀ n₀ le_rfl
  obtain ⟨hA, hf⟩ := builtIsAssembledDirectly _ _ _ _ _ _ hB
  obtain ⟨C, hC12, hC1⟩ := hN N hA
  exact ⟨⟨N, C, hf, hC1⟩, ⟨N, C, hf, hC12⟩⟩
end NamesInOrder
