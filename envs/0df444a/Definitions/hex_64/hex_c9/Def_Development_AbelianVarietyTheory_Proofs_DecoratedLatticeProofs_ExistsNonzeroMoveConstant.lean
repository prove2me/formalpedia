-- Prove2me | Definitions.hex_64.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroMoveConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroMoveConstant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-11T06:08:09.816018+00:00
-- url     : https://prove2.me/theorems/64c990e7-c8ed-5654-b1c1-27afda1732fb
-- title:
--   Exists Nonzero Move Constant
-- statement:
--   Definitions and structural lemmas for Exists Nonzero Move Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsNonzeroMoveConstant.lean

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_7a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairAlongChainStatement
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedWeilVacuumEqVacuumOfMovedLatticesStatement
import Definitions.hex_1a.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicTranslateOneEqStandardLatticeStatement
import Definitions.hex_cf.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharConjFixedEqOneStatement
import Definitions.hex_d7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeChainStandardPairStatement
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
noncomputable section
namespace GlobalTheory.AdForm.VacBase
end GlobalTheory.AdForm.VacBase


