-- Prove2me | solution 1 for Formalism.IndefR.Eqv.splitEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:49:03.847049+00:00
-- url     : https://prove2.me/submissions/79820ec4-93b7-4e81-93db-f8d0d51c8e5e

import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_f5.hex_58.Def_Formalism_LocalToGlobal_UnitaryNorms_RealPl
import Definitions.hex_a8.hex_c5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InfEmbUnique
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField NumberField.InfinitePlace.Completion
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.IndefR.Eqv
theorem _root_.solution (x : Ainf D.host.F ⊗[D.host.F] D.host.E) (τ : D.what₂.Tau) : splitEquiv D x τ = thetaC D τ x := rfl
end Formalism.IndefR.Eqv
