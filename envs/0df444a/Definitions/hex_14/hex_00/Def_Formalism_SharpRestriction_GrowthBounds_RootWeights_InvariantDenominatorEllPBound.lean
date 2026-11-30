-- Prove2me | Definitions.hex_14.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorEllPBound
-- name    : Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorEllPBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T05:55:34.052399+00:00
-- url     : https://prove2.me/theorems/1400f6ff-055c-4f51-ab16-55e51ddb9261
-- title:
--   Invariant Denominator Ell PBound
-- statement:
--   Definitions and structural lemmas for Invariant Denominator Ell PBound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantDenominatorEllPBound.lean

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
def ellP {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V) (W : Submodule K V) : ℕ :=
  sSup {k | ∃ a b, a ≠ b ∧ ((k : ℤ) • rootW a b) ∈ wtsOf E W}
def InvariantDenominatorEllPBound : Prop :=
  ∀ (p n' : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (_S : UniformizedDVR p O),
    AdmissibleDVR p n' O →
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]
      [FiniteDimensional (KK O) V] (E : GLOps n (KK O) V), IsGLRep E →
      ∀ M : Submodule O V, UZLattice E M → MQ (K := KK O) M = ⊤ →
      ∀ Inv : Module.End (KK O) V, IsInvProj E Inv →
        ∀ x ∈ M, ((p : O) ^ (N0 n * deF p n (ellP E (MQ M)))) • Inv x ∈ M
end Formalism.MainNotions.G.GLWeightTheory


