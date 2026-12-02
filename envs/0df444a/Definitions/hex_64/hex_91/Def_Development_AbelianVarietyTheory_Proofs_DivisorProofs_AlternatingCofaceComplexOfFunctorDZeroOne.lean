-- Prove2me | Definitions.hex_64.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCofaceComplexOfFunctorDZeroOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T10:23:41.308135+00:00
-- url     : https://prove2.me/theorems/64919421-f320-5999-a9a0-7718390cf147
-- title:
--   Alternating Coface Complex Of Functor DZero One
-- statement:
--   Definitions and structural lemmas for Alternating Coface Complex Of Functor DZero One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingCofaceComplexOfFunctorDZeroOne.lean

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
namespace GlobalTheory.CartanStep
variable {T : Type 1} [Category.{0} T]
abbrev altCx (X : CosimplicialObject T) (F : T ⥤ AddCommGrpCat.{1}) : CochainComplex AddCommGrpCat.{1} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{1}).obj (X ⋙ F)
end GlobalTheory.CartanStep


