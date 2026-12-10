-- Prove2me | Definitions.hex_6c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalCuspidalFormsGLTotallyComplex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T05:01:42.417422+00:00
-- url     : https://prove2.me/theorems/6c374919-e6ec-573b-b048-a63726b7c997
-- title:
--   Finite Dimensional Cuspidal Forms GLTotally Complex
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Cuspidal Forms GLTotally Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalCuspidalFormsGLTotallyComplex.lean

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_30.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBallStatement
import Definitions.hex_e4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeSupWiderBandGenCentralEigenformsStatement
import Definitions.hex_8f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBanStatement
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBandStatement
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsUniformlySmallOutsideCompactBandStatement
import Definitions.hex_8b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotallyBoundedSupOfEquicontinuousInvariantTailsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
namespace GlobalTheory.HCF
end GlobalTheory.HCF
end


