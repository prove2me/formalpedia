-- Prove2me | Definitions.hex_ae.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:43:43.914579+00:00
-- url     : https://prove2.me/theorems/ae2eeaba-dacd-5a5c-8749-5505608d43f6
-- title:
--   Matched Pair Line Derivative Theta
-- statement:
--   Definitions and structural lemmas for Matched Pair Line Derivative Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairLineDerivativeTheta.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_fd.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApproxStatement
import Definitions.hex_21.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
noncomputable section
open scoped Classical
namespace GlobalTheory.ThetaOrbit
end GlobalTheory.ThetaOrbit


