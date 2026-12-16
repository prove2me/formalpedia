-- Prove2me | Definitions.hex_ce.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerEigen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerEigen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T16:12:46.868917+00:00
-- url     : https://prove2.me/theorems/ceaed577-076c-5586-87c0-86dc00302e64
-- title:
--   Config BStabilizer Eigen
-- statement:
--   Definitions and structural lemmas for Config BStabilizer Eigen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBStabilizerEigen.lean

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_94.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerLocalEvalStatement
import Definitions.hex_3a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerGlobalEvalStatement
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerThetaEvalStatement
import Definitions.hex_ec.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerPeriodEvalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped Classical
namespace GlobalTheory.ConeSoB
end GlobalTheory.ConeSoB


