-- Prove2me | Definitions.hex_d6.hex_6e.Def_AutomataTheory
-- name    : AutomataTheory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-23T04:55:45.988386+00:00
-- url     : https://prove2.me/theorems/d66eb252-854d-454d-aae8-9f30f200d9f0
-- title:
--   Automata Theory
-- statement:
--   Definitions and structural lemmas for Automata Theory, from Ching-Tsun Chou's pinned Omega-regular languages and deterministic Muller automata development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ctchou/AutomataTheory/blob/f196548710ce1ba8e7d4aa73b1cf846248ecfcb8/AutomataTheory.lean

import Definitions.hex_cc.hex_37.Def_AutomataTheory_Automata_Basic
import Definitions.hex_9a.hex_e2.Def_AutomataTheory_Automata_Concat
import Definitions.hex_f0.hex_91.Def_AutomataTheory_Automata_Congr
import Definitions.hex_d1.hex_a3.Def_AutomataTheory_Automata_Det
import Definitions.hex_39.hex_50.Def_AutomataTheory_Automata_DetConcat
import Definitions.hex_8f.hex_0e.Def_AutomataTheory_Automata_DetProd
import Definitions.hex_ac.hex_2e.Def_AutomataTheory_Automata_Hist
import Definitions.hex_32.hex_7f.Def_AutomataTheory_Automata_Loop
import Definitions.hex_9d.hex_14.Def_AutomataTheory_Automata_OI2
import Definitions.hex_9d.hex_3b.Def_AutomataTheory_Automata_PSet
import Definitions.hex_7f.hex_b0.Def_AutomataTheory_Automata_Pair
import Definitions.hex_18.hex_2a.Def_AutomataTheory_Automata_Prod
import Definitions.hex_ba.hex_ca.Def_AutomataTheory_Automata_Sum
import Definitions.hex_0c.hex_3c.Def_AutomataTheory_Congruences_Basic
import Definitions.hex_2d.hex_1a.Def_AutomataTheory_Congruences_BuchiCongr
import Definitions.hex_75.hex_fa.Def_AutomataTheory_Languages_Basic
import Definitions.hex_9a.hex_82.Def_AutomataTheory_Languages_ChouekaLemma
import Definitions.hex_c8.hex_f4.Def_AutomataTheory_Languages_DetMullerLang
import Definitions.hex_4c.hex_90.Def_AutomataTheory_Languages_OmegaRegLang
import Definitions.hex_ef.hex_15.Def_AutomataTheory_Languages_RegLang
import Definitions.hex_84.hex_30.Def_AutomataTheory_Mathlib_Imports
import Definitions.hex_8d.hex_f3.Def_AutomataTheory_Mathlib_InfGraphRamsey
import Definitions.hex_b3.hex_d9.Def_AutomataTheory_Sequences_Basic
import Definitions.hex_a2.hex_14.Def_AutomataTheory_Sequences_InfOcc
import Definitions.hex_7a.hex_c4.Def_AutomataTheory_Sequences_Segments
import Definitions.hex_80.hex_d5.Def_AutomataTheory_Sequences_Temporal
set_option autoImplicit true


