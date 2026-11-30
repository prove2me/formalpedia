-- Prove2me | Definitions.hex_98.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_ExistsIsAlgebraicRatFuncFractionRingDedekind
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:47:00.767729+00:00
-- url     : https://prove2.me/theorems/987f5346-263c-413b-b6fa-c532ed7d2055
-- title:
--   Exists Is Algebraic Rat Func Fraction Ring Dedekind
-- statement:
--   Definitions and structural lemmas for Exists Is Algebraic Rat Func Fraction Ring Dedekind, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/WeylGroupActions/ExistsIsAlgebraicRatFuncFractionRingDedekind.lean

import Mathlib
import Definitions.hex_26.hex_de.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_HasDerivAtExpReal
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt Formalism.QuantumDeterminants
noncomputable section
namespace GlobalTheory.CompanionTheory.HolCoef.CapLW
section perm
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
end perm
section order
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
end order
end GlobalTheory.CompanionTheory.HolCoef.CapLW


