-- Prove2me | Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
-- name    : Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:12.002788+00:00
-- url     : https://prove2.me/theorems/b688777c-d8d9-5824-9d00-ac89a468090f
-- title:
--   Orbit Der Mult
-- statement:
--   Definitions and structural lemmas for Orbit Der Mult, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbitDerMult.lean

import Definitions.hex_f0.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsLowPairZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
namespace Formalism.IndefR.Tow
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical in

def OrbitDerMult (D : D7) : Prop :=
  ∀ (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) {Ss : D.what₂.Tau → SPar} (M : DSModel V Ss)
    (J : Set (GA D V)) (χ : GA D V → ℂ) (T : MMap M), IsMultMap θ M J χ T →
    ∀ τ, ∀ X ∈ lieAt V τ, ∀ (v : M.Vec) (w : M.sm τ),
      HasDerivAt (fun t : ℝ => M.rep τ (NormedSpace.exp (t • X)) (v τ)) (w : M.H τ) 0 →
      ∀ x, HasDerivAt (fun t : ℝ => T v (x * oneP θ V τ X t)) (T (Function.update v τ w) x) 0
end Formalism.IndefR.Tow
end


