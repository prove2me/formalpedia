-- Prove2me | Definitions.hex_c4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOne
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionMulOne
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:17:10.673874+00:00
-- url     : https://prove2.me/theorems/c4a50718-21df-54ce-b7d0-dd0d2a638470
-- title:
--   Coeff De Rham Plus Action Mul One
-- statement:
--   Definitions and structural lemmas for Coeff De Rham Plus Action Mul One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffDeRhamPlusActionMulOne.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
namespace GlobalTheory.BKGal.JumpDR
section Abstract
variable {R O B K V C : Type} [CommSemiring R] [Semiring O] [Algebra R O] [Semiring B] [Algebra R B]
  [CommSemiring K] [AddCommMonoid V] [Module K V] [Semiring C] [Module K C]
end Abstract
end GlobalTheory.BKGal.JumpDR


