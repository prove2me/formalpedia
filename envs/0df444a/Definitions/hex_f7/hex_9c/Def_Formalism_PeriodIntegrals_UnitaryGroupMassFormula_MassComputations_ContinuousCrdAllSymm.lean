-- Prove2me | Definitions.hex_f7.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousCrdAllSymm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:10:38.639744+00:00
-- url     : https://prove2.me/theorems/f79cdd09-dbb9-5a6e-8b34-2eecff2483a4
-- title:
--   Continuous Crd All Symm
-- statement:
--   Definitions and structural lemmas for Continuous Crd All Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/ContinuousCrdAllSymm.lean

import Definitions.hex_86.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_AlgebraMapMemOv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataMassesW.KCptW
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation MassDataLevelSSteps.LatTop MassDataLevelSSteps Matrix
section Hat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] {n : ℕ}
def crdAll : (Fin n → Af F ⊗[F] E) ≃ₗ[Af F] (Fin n → Fin (Module.finrank F E) → Af F) :=
  LinearEquiv.piCongrRight fun _ => (Algebra.TensorProduct.basis (Af F) (Module.finBasis F E)).equivFun
end Hat
end MassDataMassesW.KCptW
namespace MassDataMassesW
end MassDataMassesW


