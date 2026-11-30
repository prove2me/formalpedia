-- Prove2me | Definitions.hex_3d.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_SelfDualLatticesOneOrbit
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_SelfDualLatticesOneOrbit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T22:54:53.278306+00:00
-- url     : https://prove2.me/theorems/3dc3e324-ac67-5d17-a789-be267141f6ed
-- title:
--   Self Dual Lattices One Orbit
-- statement:
--   Definitions and structural lemmas for Self Dual Lattices One Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HenselianStabilizerConjugacy/SelfDualLatticesOneOrbit.lean

import Definitions.hex_0d.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_LocEExistsDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
namespace PI.SelfDualHermitianLattices
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
def SelfDualLatticesOneOrbit : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Model F E), M.OK →
    ∀ (V : Type) [AddCommGroup V] [Module E V] (H : HermSp M V) (Λ₁ Λ₂ : Submodule M.L.O V),
      IsSelfDual H Λ₁ → IsSelfDual H Λ₂ →
      ∃ g : V ≃ₗ[E] V, IsUnitary H g ∧ img g Λ₁ = Λ₂
end PI.SelfDualHermitianLattices


