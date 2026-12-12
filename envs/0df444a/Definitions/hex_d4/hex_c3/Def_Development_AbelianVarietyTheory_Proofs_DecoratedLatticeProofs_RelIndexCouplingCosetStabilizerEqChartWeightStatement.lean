-- Prove2me | Definitions.hex_d4.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexCouplingCosetStabilizerEqChartWeightStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexCouplingCosetStabilizerEqChartWeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:09:50.676096+00:00
-- url     : https://prove2.me/theorems/d4c3541e-ceba-53bb-942d-76b87be86e89
-- title:
--   Rel Index Coupling Coset Stabilizer Eq Chart Weight Statement
-- statement:
--   Definitions and structural lemmas for Rel Index Coupling Coset Stabilizer Eq Chart Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RelIndexCouplingCosetStabilizerEqChartWeightStatement.lean

import Mathlib
import Definitions.hex_b7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RelIndexCouplingCosetStabilizerEqChartWeight
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_c4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToBlocksMulFinZero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


