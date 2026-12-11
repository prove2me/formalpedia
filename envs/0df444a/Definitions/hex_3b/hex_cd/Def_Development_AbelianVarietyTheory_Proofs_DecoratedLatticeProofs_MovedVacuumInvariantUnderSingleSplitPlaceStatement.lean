-- Prove2me | Definitions.hex_3b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedVacuumInvariantUnderSingleSplitPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedVacuumInvariantUnderSingleSplitPlaceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:42:14.926897+00:00
-- url     : https://prove2.me/theorems/3bcd87c7-4f57-58cd-8af3-6066f8b0f5f3
-- title:
--   Moved Vacuum Invariant Under Single Split Place Statement
-- statement:
--   Definitions and structural lemmas for Moved Vacuum Invariant Under Single Split Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MovedVacuumInvariantUnderSingleSplitPlaceStatement.lean

import Mathlib
import Definitions.hex_f7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedVacuumInvariantUnderSingleSplitPlace
import Mathlib
import Definitions.hex_01.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacTIff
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.KJInf Formalism.L2.Ker
open GlobalTheory.SeeSaw GlobalTheory.Unf


