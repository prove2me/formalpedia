-- Prove2me | Definitions.hex_e3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KeepsLatticeAtPlaceOfIntegralLocalBasisConjugate
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_KeepsLatticeAtPlaceOfIntegralLocalBasisConjugate
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:42:36.030139+00:00
-- url     : https://prove2.me/theorems/e3229f88-873b-5c1e-82d5-f6b71b6e88b9
-- title:
--   Keeps Lattice At Place Of Integral Local Basis Conjugate
-- statement:
--   Definitions and structural lemmas for Keeps Lattice At Place Of Integral Local Basis Conjugate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KeepsLatticeAtPlaceOfIntegralLocalBasisConjugate.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
namespace GlobalTheory.KeepInt
end GlobalTheory.KeepInt


