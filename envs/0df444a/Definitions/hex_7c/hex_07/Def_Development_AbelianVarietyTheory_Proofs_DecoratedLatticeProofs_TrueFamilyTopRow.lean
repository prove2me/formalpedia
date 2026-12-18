-- Prove2me | Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRow
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueFamilyTopRow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:31:30.486992+00:00
-- url     : https://prove2.me/theorems/7c072691-831b-5e98-8ace-88a6f64f7640
-- title:
--   True Family Top Row
-- statement:
--   Definitions and structural lemmas for True Family Top Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TrueFamilyTopRow.lean

import Mathlib
import Definitions.hex_6b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FamCol
import Definitions.hex_a0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNonzeroJetScaleTrueColumnsStatement
import Definitions.hex_07.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTranslatesOfValuesFramesStatement
import Definitions.hex_87.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueColumnsRealDataSpecStatement
import Definitions.hex_26.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelPartLawsOfColumnPinsStatement
import Definitions.hex_6f.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLastPeriodClassDataOfLastStepStatement
import Definitions.hex_b1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRowFormReadingLevelFormLastSpaceStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw GlobalTheory.Fam GlobalTheory.MiS GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdForm
end GlobalTheory.AdForm


