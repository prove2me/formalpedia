-- Prove2me | Definitions.hex_45.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteCommCreationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteCommCreationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T12:42:33.275485+00:00
-- url     : https://prove2.me/theorems/45951936-bbae-538c-b02a-bda0b5789729
-- title:
--   Finite Comm Creation Statement
-- statement:
--   Definitions and structural lemmas for Finite Comm Creation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FiniteCommCreationStatement.lean

import Mathlib
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteCommCreation
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


