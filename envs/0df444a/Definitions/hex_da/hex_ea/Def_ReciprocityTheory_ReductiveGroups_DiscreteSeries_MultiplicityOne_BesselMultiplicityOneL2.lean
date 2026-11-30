-- Prove2me | Definitions.hex_da.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BesselMultiplicityOneL2
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BesselMultiplicityOneL2
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:21:39.336256+00:00
-- url     : https://prove2.me/theorems/daea2c2d-cba9-5cb0-973c-8c9380586214
-- title:
--   Bessel Multiplicity One L2
-- statement:
--   Definitions and structural lemmas for Bessel Multiplicity One L2, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BesselMultiplicityOneL2.lean

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.MainNotions.S
def IsL2BoundedBessel {k r : ℕ} (L : LocBessel k r) (B : L.Hs → L.Wp) : Prop :=
  ∃ (μG ν : Measure (Mt k r)) (C : ℝ), Formalism.FourierDecayAlt.B.IsHaarOn (GV k r) μG ∧
    IsQuotMeas μG ((L.μW.prod L.μN).map fun p => fun i j => (Matrix.of p.2 * Matrix.of p.1) i j) ν ∧
    ∀ v ∈ smoothVecs (k := k) (r := r) L.σ,
      ∫⁻ x : Mt k r, ‖B (L.σ (Matrix.of x) v)‖ₑ ^ 2 ∂ν ≤ ENNReal.ofReal (C * ‖v‖ ^ 2)
def HasDecay {k r : ℕ} (L : LocBessel k r) (a : ℝ) : Prop :=
  ∃ w ∈ smoothVecs (k := k) (r := r) L.σ, ‖w‖ = 1 ∧
    ∃ C : ℝ, ∀ x ∈ GV k r, ‖⟪w, L.σ x w⟫_ℂ‖ ≤ C * gN x ^ (-a)
def BesselMultiplicityOneL2 : Prop :=
  ∀ (k r : ℕ) (L : LocBessel k r) (B₁ B₂ : L.Hs → L.Wp), L.c ≠ 0 → 1 ≤ k → HasDecay L (aM k r) →
    IsBesselMapSm (k := k) (r := r) L.z (psi k r L.z L.c) L.σ L.π B₁ →
    IsBesselMapSm (k := k) (r := r) L.z (psi k r L.z L.c) L.σ L.π B₂ →
    IsL2BoundedBessel L B₁ → IsL2BoundedBessel L B₂ →
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ v ∈ smoothVecs (k := k) (r := r) L.σ, a • B₁ v + b • B₂ v = 0
end ReciprocityTheory.ChartRestriction.DS.Mult1


