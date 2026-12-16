-- Prove2me | Definitions.hex_f5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecay
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecay
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:00:17.849554+00:00
-- url     : https://prove2.me/theorems/f56ea6a0-0e22-5805-a370-1429c003ebdc
-- title:
--   Schwartz Siegel Domain Decay
-- statement:
--   Definitions and structural lemmas for Schwartz Siegel Domain Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzSiegelDomainDecay.lean

import Mathlib
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_07.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelBlocksUnitaryFrameStatement
import Definitions.hex_7b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelEvaluationStatement
import Definitions.hex_06.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFrameModelVacuumStatement
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
namespace GlobalTheory.ThKTorus
end GlobalTheory.ThKTorus


