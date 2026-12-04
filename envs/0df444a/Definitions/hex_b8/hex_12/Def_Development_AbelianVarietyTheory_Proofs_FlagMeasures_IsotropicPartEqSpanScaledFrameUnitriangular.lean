-- Prove2me | Definitions.hex_b8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicPartEqSpanScaledFrameUnitriangular
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicPartEqSpanScaledFrameUnitriangular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:37:55.898919+00:00
-- url     : https://prove2.me/theorems/b8129d1b-94d3-503b-b815-ba73671aaed4
-- title:
--   Isotropic Part Eq Span Scaled Frame Unitriangular
-- statement:
--   Definitions and structural lemmas for Isotropic Part Eq Span Scaled Frame Unitriangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicPartEqSpanScaledFrameUnitriangular.lean

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealEqOfLocalSpansEqStatement
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIffStatement
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmulStatement
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanCoefficientIdealEqSpanFrameScaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowLatXS
end GlobalTheory.RowLatXS


