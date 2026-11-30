-- Prove2me | Definitions.hex_9f.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DivisibilityInvariantMulLinear
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:56:58.332208+00:00
-- url     : https://prove2.me/theorems/9fd7cb61-8af9-5fd6-8949-394446e950c9
-- title:
--   Divisibility Invariant Mul Linear
-- statement:
--   Definitions and structural lemmas for Divisibility Invariant Mul Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DivisibilityInvariantMulLinear.lean

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.ArcLiftingSetup
section R2
open PowerSeries
def DivisibilityInvariant {O : Type} [CommRing O] (ϖ : O) (e : ℕ) (f : PowerSeries O) (i m : ℕ) : Prop :=
  ¬ ϖ ^ (m + 1) ∣ coeff i f ∧ ∀ t : ℕ, 1 ≤ t → ϖ ^ (m + 1 - e * t) ∣ coeff (i + t) f
end R2
section Kap
end Kap
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
section KillerBridge
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
def Pi0Stable : Prop := ∃ u ∈ W.AΔ, W.γA W.gam W.π₀ = W.π₀ * u
def piNc (T : LocLat G Qp LL O) (c : ZMod n) : Submodule O (W.DD T) where
  carrier := {x | InFNc W T c W.π₀ x}
  zero_mem' := ⟨0, (W.NΔ T).zero_mem, smul_zero _, (smul_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨y₁, h₁, e₁, rfl⟩ ⟨y₂, h₂, e₂, rfl⟩
    exact ⟨y₁ + y₂, (W.NΔ T).add_mem h₁ h₂, by rw [smul_add, e₁, e₂], (smul_add _ _ _).symm⟩
  smul_mem' := by
    rintro a _ ⟨y, h, e, rfl⟩
    exact ⟨a • y, (W.NΔ T).smul_mem a h, by rw [smul_comm, e], smul_comm _ _ _⟩
end KillerBridge
end Formalism.MainNotions.ArcLiftingSetup


