-- Prove2me | Definitions.hex_3f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMemMultiplicitySpaceBaseLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMemMultiplicitySpaceBaseLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:10.991571+00:00
-- url     : https://prove2.me/theorems/3ffe1b9f-7c14-5547-91b2-afc758103de1
-- title:
--   Theta Lift Mem Multiplicity Space Base Level
-- statement:
--   Definitions and structural lemmas for Theta Lift Mem Multiplicity Space Base Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftMemMultiplicitySpaceBaseLevel.lean

import Mathlib
import Definitions.hex_4d.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_ThetaFireRow
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ec.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterConjugate
import Definitions.hex_dc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftOfMemLevel
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftMemLevelOfDatumFlagCharacterStatement
import Definitions.hex_2f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftIntertwinesLiftsSmoothVectorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ThetaLevelP
end GlobalTheory.ThetaLevelP


