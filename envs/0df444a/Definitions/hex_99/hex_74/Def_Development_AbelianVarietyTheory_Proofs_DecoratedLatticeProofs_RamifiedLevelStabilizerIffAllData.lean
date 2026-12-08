-- Prove2me | Definitions.hex_99.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedLevelStabilizerIffAllData
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedLevelStabilizerIffAllData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T02:55:49.122014+00:00
-- url     : https://prove2.me/theorems/9974636b-08a5-5372-86a9-a70b668e1b41
-- title:
--   Ramified Level Stabilizer Iff All Data
-- statement:
--   Definitions and structural lemmas for Ramified Level Stabilizer Iff All Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RamifiedLevelStabilizerIffAllData.lean

import Mathlib
import Definitions.hex_6c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SOnCols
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeeSaw
end GlobalTheory.SeeSaw
end


