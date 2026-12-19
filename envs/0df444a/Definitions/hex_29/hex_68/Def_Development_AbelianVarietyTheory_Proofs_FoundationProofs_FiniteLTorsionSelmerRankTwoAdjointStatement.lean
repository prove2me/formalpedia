-- Prove2me | Definitions.hex_29.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteLTorsionSelmerRankTwoAdjointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteLTorsionSelmerRankTwoAdjointStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T13:38:48.716494+00:00
-- url     : https://prove2.me/theorems/29681cdf-4549-53ad-a317-9663d004621e
-- title:
--   Finite LTorsion Selmer Rank Two Adjoint Statement
-- statement:
--   Definitions and structural lemmas for Finite LTorsion Selmer Rank Two Adjoint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FiniteLTorsionSelmerRankTwoAdjointStatement.lean

import Mathlib
import Definitions.hex_ea.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteLTorsionSelmerRankTwoAdjoint
import Definitions.hex_98.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulMemAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix


