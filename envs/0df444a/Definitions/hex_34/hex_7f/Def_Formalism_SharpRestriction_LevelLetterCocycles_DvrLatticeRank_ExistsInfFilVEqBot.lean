-- Prove2me | Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:49:45.31714+00:00
-- url     : https://prove2.me/theorems/347fcf3b-f5d5-514f-a5bf-fcc6c39503d1
-- title:
--   Exists Inf Fil VEq Bot
-- statement:
--   Definitions and structural lemmas for Exists Inf Fil VEq Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
namespace Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
section Ser
variable {LL : Type} [Field LL] {V : Type} [AddCommGroup V] [Module LL V]
def LB (m : ℤ) (f : ℤ → V) : Prop := ∀ k < m, f k = 0
def smulS (g : PowerSeries LL) (f : ℤ → V) : ℤ → V :=
  fun k => ∑ᶠ j : ℕ, PowerSeries.coeff j g • f (k - j)
end Ser
section Cnt
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
def sumAt {r : ℕ} (e : Fin r → ℤ → E) (j : ℤ) : (Fin r → LL) →ₗ[LL] E :=
  ∑ m, (LinearMap.proj m : (Fin r → LL) →ₗ[LL] LL).smulRight (e m j)
def Ub {r : ℕ} (Fil : ℤ → Submodule LL E) (e : Fin r → ℤ → E) (j : ℤ) :
    Submodule LL (Fin r → LL) :=
  ⨅ (i : ℤ) (_ : i < j), (Fil (-i + 1)).comap (sumAt e i)
variable {r : ℕ} {Fil : ℤ → Submodule LL E} (hFa : Antitone Fil) (D : Submodule LL E)
  [FiniteDimensional LL D] {e : Fin r → ℤ → E}
end Cnt
section Quo
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]
end Quo
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
section Fil
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
end Fil
end Formalism.MainNotions.N.Ln34.CrystallineExponents
end


