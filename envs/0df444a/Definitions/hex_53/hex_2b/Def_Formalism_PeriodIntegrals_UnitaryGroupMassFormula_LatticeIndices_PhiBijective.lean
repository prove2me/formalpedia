-- Prove2me | Definitions.hex_53.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PhiBijective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:27:28.036784+00:00
-- url     : https://prove2.me/theorems/532beaae-7e22-5ae5-86bc-5277ee2dd3d0
-- title:
--   Phi Bijective
-- statement:
--   Definitions and structural lemmas for Phi Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PhiBijective.lean

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfParts
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSplit
open scoped TensorProduct
variable {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
def phi (σ : E →ₐ[F] E) (ι : E →ₐ[F] K) : K ⊗[F] E →ₐ[K] K × K :=
  Algebra.TensorProduct.lift (Algebra.ofId K (K × K)) (ι.prod (ι.comp σ)) (fun _ _ => Commute.all _ _)
end MassDataIdxSplit
namespace MassDataIdxSteps
open Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
def EmbP {D : Formalism.BasicNotions.D7} (X : HidaSetting D) (p : TypX X) : Prop :=
  Nonempty (X.B.I.E →ₐ[X.B.I.F] FpX X p)
end MassDataIdxSteps


