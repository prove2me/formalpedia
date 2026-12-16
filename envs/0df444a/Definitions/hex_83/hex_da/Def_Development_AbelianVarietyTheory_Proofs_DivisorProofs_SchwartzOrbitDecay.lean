-- Prove2me | Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:22:54.385543+00:00
-- url     : https://prove2.me/theorems/83dab493-7c98-5469-a04b-3f521ea60e8f
-- title:
--   Schwartz Orbit Decay
-- statement:
--   Definitions and structural lemmas for Schwartz Orbit Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzOrbitDecay.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_82.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSiegelDomainDecayStatement
import Definitions.hex_3b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReductionStatement
import Definitions.hex_dd.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnifStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay
namespace GlobalTheory.ThKSoDecay
end GlobalTheory.ThKSoDecay


