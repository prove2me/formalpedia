-- Prove2me | Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:23:28.070729+00:00
-- url     : https://prove2.me/theorems/6d71954b-4748-5664-92ea-bdf7d8cc746f
-- title:
--   Commutes All Of Commutes Rational Unitary Points
-- statement:
--   Definitions and structural lemmas for Commutes All Of Commutes Rational Unitary Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutesAllOfCommutesRationalUnitaryPoints.lean

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RatDenseEnd
end GlobalTheory.RatDenseEnd
namespace GlobalTheory.RatDenseEnd
def pt {ι : Type} {n : ℕ} (Y : ι → Matrix (Fin n) (Fin n) ℂ) : ι × Fin n × Fin n → ℂ :=
  fun p => Y p.1 p.2.1 p.2.2
end GlobalTheory.RatDenseEnd
namespace GlobalTheory.RatDenseEnd
end GlobalTheory.RatDenseEnd


