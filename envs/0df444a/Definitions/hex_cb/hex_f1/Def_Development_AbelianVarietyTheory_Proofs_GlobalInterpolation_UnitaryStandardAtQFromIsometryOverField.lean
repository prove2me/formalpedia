-- Prove2me | Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryStandardAtQFromIsometryOverField
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryStandardAtQFromIsometryOverField
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:55:57.942128+00:00
-- url     : https://prove2.me/theorems/cbf13f8e-da3f-5570-a9f9-e1fd30f499ef
-- title:
--   Unitary Standard At QFrom Isometry Over Field
-- statement:
--   Definitions and structural lemmas for Unitary Standard At QFrom Isometry Over Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitaryStandardAtQFromIsometryOverField.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_bd.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinearEquivDescendsOfPreservesImageStatement
import Definitions.hex_6a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryFourfoldLatticePreservesRationalVectorsStatement
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourfoldLatticeIsometryDenominatorCoprimeStatement
import Definitions.hex_4f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InverseIsometryFourfoldLatticeDenominatorCoprimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
namespace GlobalTheory.KapIsom
end GlobalTheory.KapIsom


