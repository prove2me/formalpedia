-- Prove2me | Definitions.hex_d3.hex_92.Def_Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_RelShape
-- name    : Formalism_LocalToGlobal_Divisibility_JetBounds_JetCounting_RelShape
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T08:01:09.181933+00:00
-- url     : https://prove2.me/theorems/d392c0fd-7efa-46a3-88a1-955412b6b802
-- title:
--   Rel Shape
-- statement:
--   Definitions and structural lemmas for Rel Shape, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/JetBounds/JetCounting/RelShape.lean

import Definitions.hex_2d.hex_18.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TwoPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.DIV.C
open Formalism.DworkPowerSeriesWeights (Integral mvExp serAlong)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open MvPowerSeries
def RelShape {K : Type} [NormedField K] [CharZero K] {P Z : Type} (x : P → MvPowerSeries Z K)
    (g : Z → MvPowerSeries Z K) (E : MvPowerSeries Z K) (Ψ : MvPowerSeries P K) : Prop :=
  ∀ (τ : Type) [Fintype τ] (U0 Φ : MvPowerSeries (P ⊕ τ) K) (Ψ' : MvPowerSeries τ K), Integral U0 →
    constantCoeff Φ = 0 → constantCoeff Ψ' = 0 →
    Simeq Φ (serAlong Sum.inl Ψ + serAlong Sum.inr Ψ') →
    ∃ U : MvPowerSeries (Z ⊕ τ) K, Integral U ∧
      subst (Sum.elim (fun p => serAlong Sum.inl (x p)) (fun t => (X (Sum.inr t) : MvPowerSeries (Z ⊕ τ) K)))
          (mvExp (-Φ) * U0) =
        subst (Sum.elim (fun z => serAlong Sum.inl (g z)) (fun t => (X (Sum.inr t) : MvPowerSeries (Z ⊕ τ) K))) U *
          serAlong Sum.inl E * serAlong Sum.inr (mvExp (-Ψ'))
end Formalism.L2.DIV.C


