-- Prove2me | Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeNormOneLeviWittFrameStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeNormOneLeviWittFrameStabilizer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T12:48:48.155848+00:00
-- url     : https://prove2.me/theorems/b2073fb7-a21c-57be-8abd-c3dc90f689af
-- title:
--   Finite Covolume Norm One Levi Witt Frame Stabilizer
-- statement:
--   Definitions and structural lemmas for Finite Covolume Norm One Levi Witt Frame Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteCovolumeNormOneLeviWittFrameStabilizer.lean

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeNeTopOfContinuousMulEquivSubgroup
import Definitions.hex_06.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicFrameDecompositionOfWittFrameStatement
import Definitions.hex_e0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOneAdelicGLLocallyCompactDiscreteFiniteCovolStatement
import Definitions.hex_2e.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicLeviNormOneLastColumnProdEquivStatement
import Definitions.hex_c6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundamentalDomainProdLtTopStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
namespace GlobalTheory.ResidueEisenstein
end GlobalTheory.ResidueEisenstein


