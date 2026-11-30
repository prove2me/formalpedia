-- Prove2me | Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:13:24.414755+00:00
-- url     : https://prove2.me/theorems/7c54e6e6-517e-4dbb-b2d0-94397c28cce0
-- title:
--   Killer Lev Core Of
-- statement:
--   Definitions and structural lemmas for Killer Lev Core Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillerLevCoreOf.lean

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
section Gen
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
end Gen
section Red
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
abbrev numI (e : ℕ) (α : ℕ → ℤ) : LetA O n := ∏ s ∈ Finset.range e, ps W s ^ (α s).toNat
abbrev denI (e : ℕ) (α : ℕ → ℤ) : LetA O n := ∏ s ∈ Finset.range e, ps W s ^ (-(α s)).toNat
def PsStable : Prop :=
  ∀ t, ∃ r ∈ W.AΔ, ∃ r' ∈ W.AΔ, r * r' = 1 ∧ W.γA W.gam (ps W t) = r * ps W t
end Red
section Step
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
def chiL (ell : ℕ) : Oˣ := W.χΓ W.gam ^ ((PD.p : ℤ) ^ ell)
def PsUnitE : Prop := ∀ s, IsUnit (ιE (ps W s))
def PsCoprime : Prop :=
  ∀ s t, s ≠ t → ∃ κ : ℕ, ∃ x ∈ W.AΔ, ∃ y ∈ W.AΔ, lA W ^ κ = x * ps W s + y * ps W t
def LevGrad : Prop :=
  ∀ ell s, s < ell →
    (∀ g ∈ W.AΔ, ∃ h ∈ W.AΔ, (W.γA W.gam ^ (PD.p ^ ell)) g - g = ps W s * h) ∧
    ∃ h ∈ W.AΔ, (W.γA W.gam ^ (PD.p ^ ell)) (ps W s) -
      algebraMap O (LetA O n) (chiL W ell : O) * ps W s = ps W s ^ 2 * h
def Cong (s : ℕ) (x y : LetA O n) : Prop :=
  ∃ κ : ℕ, ∃ h ∈ W.AΔ, lA W ^ κ * (x - y) = ps W s * h
end Step
section Main
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
end Main
section Core
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
end Core
end Formalism.MainNotions.UnusedSlot80.KL


