-- Prove2me | Definitions.hex_5e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDerivativeBoundSetting
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinDerivativeBoundSetting
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:20.836718+00:00
-- url     : https://prove2.me/theorems/5e13a071-1863-5ed5-b4f8-3aed4aa5ac63
-- title:
--   Eisenstein Derivative Bound Setting
-- statement:
--   Definitions and structural lemmas for Eisenstein Derivative Bound Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinDerivativeBoundSetting.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_22.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyUniformModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
end


