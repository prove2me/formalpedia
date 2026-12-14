-- Prove2me | Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawSupportOffLevelOfLatticeShape
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeesawSupportOffLevelOfLatticeShape
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:12:25.696595+00:00
-- url     : https://prove2.me/theorems/6f9cc477-d40b-590b-b194-48aac134d593
-- title:
--   Seesaw Support Off Level Of Lattice Shape
-- statement:
--   Definitions and structural lemmas for Seesaw Support Off Level Of Lattice Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeesawSupportOffLevelOfLatticeShape.lean

import Mathlib
import Definitions.hex_08.hex_48.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_VacOfShape
import Definitions.hex_b8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFirstStepFlatMapSupportAllStatement
import Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselSecondStepFlatSupportRamifiedStatement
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
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl
namespace GlobalTheory.SeeSaw
variable {D : D7}
end GlobalTheory.SeeSaw
end


