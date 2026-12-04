-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.isHolPar_parW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:54:13.843483+00:00
-- url     : https://prove2.me/submissions/cc87512f-5a14-46f5-a4a0-9699c13492ad

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UniformModerateGrowthLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {W : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
namespace GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
theorem _root_.solution (κ : ∀ τ : D.what₂.Tau, Fin (W.sig (tauE D τ)).1 ⊕ Fin (W.sig (tauE D τ)).2 → ℤ)
    (h : ∀ τ, Formalism.L2.NTheta.HolOK _ _ (κ τ)) : IsHolPar (parW W κ) :=
  fun τ => ⟨_, _, κ τ, h τ, rfl⟩
end GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
