-- Prove2me | Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:05:56.86134+00:00
-- url     : https://prove2.me/theorems/56030f91-473e-518f-8721-7b90ecdebdda
-- title:
--   Exists Infinite Decomp
-- statement:
--   Definitions and structural lemmas for Exists Infinite Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsInfiniteDecomp.lean

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_QuadraticClassFieldTheory
import Definitions.hex_79.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EtaProdEqOfEverywhereNormDiv
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_5c.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol
open scoped TensorProduct
namespace GlobalTheory.TraceClasses
def IsValue {R : Type} [CommRing R] (d x : R) : Prop := ∃ a b, x = a ^ 2 - d * b ^ 2
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
section Local
variable {F K}
end Local
section Global
variable {F K}
variable {L : Type} [Field L] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
  (e : Module.Basis (Fin 2) K L) (h0 : e 0 = 1) {d : K} (h1 : e 1 * e 1 = algebraMap K L d)
include h0 h1
end Global
end GlobalTheory.TraceClasses


