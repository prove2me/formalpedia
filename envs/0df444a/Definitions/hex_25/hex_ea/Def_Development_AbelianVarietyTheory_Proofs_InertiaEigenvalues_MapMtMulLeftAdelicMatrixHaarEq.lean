-- Prove2me | Definitions.hex_25.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEq
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEq
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T21:38:17.496145+00:00
-- url     : https://prove2.me/theorems/25ea7d30-c67a-5438-9c83-1447ab2f4730
-- title:
--   Map Mt Mul Left Adelic Matrix Haar Eq
-- statement:
--   Definitions and structural lemmas for Map Mt Mul Left Adelic Matrix Haar Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMtMulLeftAdelicMatrixHaarEq.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_fc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPiEqOfMapAddHaarEq
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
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
namespace GlobalTheory
def matrixColumns (R : Type) [AddCommGroup R] (n m : ℕ) :
    Matrix (Fin n) (Fin m) R ≃+ (Fin m → Fin n → R) where
  toFun x j i := x i j
  invFun y := Matrix.of fun i j => y j i
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
end GlobalTheory


