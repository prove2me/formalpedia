-- Prove2me | Definitions.hex_d9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMatchedDescentIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMatchedDescentIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:44:58.931384+00:00
-- url     : https://prove2.me/theorems/d9dde399-bfd1-51fb-a309-167ad64a7f97
-- title:
--   Theta Matched Descent Identity
-- statement:
--   Definitions and structural lemmas for Theta Matched Descent Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMatchedDescentIdentity.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_e9.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomialStatement
import Definitions.hex_c0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairThetaUniformBoundFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open Filter Topology
noncomputable section
open scoped Classical
namespace GlobalTheory.ThetaDerivFirst
end GlobalTheory.ThetaDerivFirst


