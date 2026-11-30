-- Prove2me | Definitions.hex_3b.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FiniteExtensionTopology_Imports
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T20:15:56.174131+00:00
-- url     : https://prove2.me/theorems/3b7f3d39-8fae-4170-8fa2-67a10a0f38dd
-- title:
--   Imports
-- statement:
--   Definitions and structural lemmas for Imports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FiniteExtensionTopology/Imports.lean

import Definitions.hex_b4.hex_53.Def_Formalism_PeriodIntegrals_FinExtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.FinExtTop
open PI.FinExtTop
def S1 : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Free O O']
    [Module.Finite O O'],
    (ℓ : O) ≠ 0 →
    ∃ (_ : Algebra ℤ_[ℓ] O') (_ : IsScalarTower ℤ_[ℓ] O O') (_ : Module.Finite ℤ_[ℓ] O'),
      Function.Injective (algebraMap ℤ_[ℓ] O')
def S2 : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (O O' : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O]
    [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] [Module.Free O O']
    [Module.Finite O O'],
    PadicCoeff ℓ O → @PadicCoeff ℓ O' _ _ _ (moduleTopology O O')
def S3 : Prop :=
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [TopologicalSpace O'],
    IsAdic (IsLocalRing.maximalIdeal O') →
    ∃ (_ : TopologicalSpace (FractionRing O')) (_ : IsTopologicalAddGroup (FractionRing O'))
      (_ : ContinuousSMul O' (FractionRing O')), FracTop O'
def S4 : Prop :=
  ∀ (O' : Type) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [TopologicalSpace O']
    [IsTopologicalRing O'] [T2Space O'] (X' d : Type) [Fintype d] [DecidableEq d]
    (R' : Subalgebra O' (X' → Matrix d d (FractionRing O'))), Module.Finite O' R' →
    ∃ (_ : TopologicalSpace R') (_ : IsModuleTopology O' R'),
      IsTopologicalAddGroup R' ∧ ContinuousConstSMul O' R' ∧ ContinuousMul R' ∧
      IsTopologicalRing R' ∧ IsFGTop O' R'
end PI.UnitaryGroupMassFormula.FinExtTop


