-- Prove2me | Definitions.hex_91.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBesselCoefficientCompactLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralBesselCoefficientCompactLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T06:37:49.685371+00:00
-- url     : https://prove2.me/theorems/91613327-15f1-535d-a210-201aeb24db49
-- title:
--   Lintegral Bessel Coefficient Compact Le
-- statement:
--   Definitions and structural lemmas for Lintegral Bessel Coefficient Compact Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralBesselCoefficientCompactLe.lean

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_d8.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFormConvergesEquivariantHermitianStatement
import Definitions.hex_87.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormIdentityBesselCoefficientQuotientStatement
import Definitions.hex_f2.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralCompactLeQuotientMeasureBesselStatement
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRep
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariant
import Definitions.hex_af.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompact
import Definitions.hex_49.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWN
import Definitions.hex_13.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsQuotMeasSset
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
namespace GlobalTheory.SgInf
end GlobalTheory.SgInf


