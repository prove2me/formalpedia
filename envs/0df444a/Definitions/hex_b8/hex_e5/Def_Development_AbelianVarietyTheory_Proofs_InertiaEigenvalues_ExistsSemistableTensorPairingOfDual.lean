-- Prove2me | Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableTensorPairingOfDual
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableTensorPairingOfDual
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T20:58:02.787745+00:00
-- url     : https://prove2.me/theorems/b8e57e55-505b-50d1-a269-42f93a735acc
-- title:
--   Exists Semistable Tensor Pairing Of Dual
-- statement:
--   Definitions and structural lemmas for Exists Semistable Tensor Pairing Of Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSemistableTensorPairingOfDual.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_6a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RTensorPairingEqZeroOfFlipInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
namespace GlobalTheory.PMon.StPairing
section
variable {F : Type} [Field F] {B : Type} [CommRing B] [Algebra F B]
  {V V' : Type} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
def tensorPairing (m : V →ₗ[F] V' →ₗ[F] F) : V ⊗[F] B →ₗ[F] V' ⊗[F] B →ₗ[F] B :=
  (TensorProduct.map₂ m (LinearMap.mul F B)).compr₂ (TensorProduct.lid F B).toLinearMap
end
end GlobalTheory.PMon.StPairing


