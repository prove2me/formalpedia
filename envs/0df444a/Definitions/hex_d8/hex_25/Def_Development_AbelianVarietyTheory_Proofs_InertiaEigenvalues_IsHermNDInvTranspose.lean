-- Prove2me | Definitions.hex_d8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHermNDInvTranspose
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHermNDInvTranspose
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:00.085216+00:00
-- url     : https://prove2.me/theorems/d825685c-f9d0-527c-9eb9-d616157aa4ac
-- title:
--   Is Herm NDInv Transpose
-- statement:
--   Definitions and structural lemmas for Is Herm NDInv Transpose, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsHermNDInvTranspose.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdelicModulus.Row
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def transposeGL {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (g : GL n A) : GL n A :=
  ⟨g.1ᵀ, (g⁻¹).1ᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
end GlobalTheory.AdelicModulus.Row


