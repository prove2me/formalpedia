-- Prove2me | Definitions.hex_d3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsAlgClosureAlgebraicClosureRat
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsAlgClosureAlgebraicClosureRat
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T15:33:19.719134+00:00
-- url     : https://prove2.me/theorems/d33a8da3-f138-4369-9356-2e0d62e6bc10
-- title:
--   Is Alg Closure Algebraic Closure Rat
-- statement:
--   Definitions and structural lemmas for Is Alg Closure Algebraic Closure Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsAlgClosureAlgebraicClosureRat.lean

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_c1.hex_b2.Def_ReciprocityTheory_GaloisValuations_GlobalB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
namespace GlobalTheory.V.FrobQ
instance isAlgClosure_algebraicClosure_rat : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
  let i : Algebra ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.instAlgebra ℚ (R := ℚ)
  have h : IsAlgClosure ℚ (AlgebraicClosure ℚ) := inferInstance
  convert h
  exact Subsingleton.elim _ _
end GlobalTheory.V.FrobQ


