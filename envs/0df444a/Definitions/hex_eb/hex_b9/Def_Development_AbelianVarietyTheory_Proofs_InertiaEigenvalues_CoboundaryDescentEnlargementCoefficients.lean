-- Prove2me | Definitions.hex_eb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDescentEnlargementCoefficients
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryDescentEnlargementCoefficients
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:03:16.384148+00:00
-- url     : https://prove2.me/theorems/ebb90717-5fac-5214-b957-1220aedb9dd9
-- title:
--   Coboundary Descent Enlargement Coefficients
-- statement:
--   Definitions and structural lemmas for Coboundary Descent Enlargement Coefficients, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryDescentEnlargementCoefficients.lean

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_46.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MulVecMemLatS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module
namespace GlobalTheory.UseLoc.DescBD
section Abstract
end Abstract
section Gen
variable {l : ℕ} [Fact l.Prime]
end Gen
end GlobalTheory.UseLoc.DescBD


