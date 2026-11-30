-- Prove2me | Definitions.hex_18.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_UnitriangularFrameLift
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T12:16:41.274048+00:00
-- url     : https://prove2.me/theorems/18d32381-4506-58e0-8d9e-bc2899ea6367
-- title:
--   Unitriangular Frame Lift
-- statement:
--   Definitions and structural lemmas for Unitriangular Frame Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/UnitriangularFrameLift.lean

import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_bf.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ClauseAOfIdentityFlag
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
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def EqualFlagsScalar : Prop :=
  ∀ (K E : Type) [Field K] [Field E] [NumberField E] [StarRing E] [Algebra K E] (S : HSpace E) (r : ℕ) (T : E)
    (F F' : FlagG S r T), T ≠ 0 →
    (∀ x : E, algebraMap K E (Algebra.trace K E x) = x + star x) →
    (∀ j, F'.Xa j = F.Xa j) → F'.Xplus = F.Xplus → Relevant K F F' →
    ∃ c : E, c * star c = 1 ∧ (∀ a, F'.e a - c • F.e a ∈ F.Xa a.val) ∧ F'.z - c • F.z ∈ F.X
def ScalarRootOfUnity : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : E) (Λ : Submodule (𝓞 E) S.V)
    (F F' : LFlag S r T) (c : E), StarConj E →
    F'.fl.z ∈ Λ → (∀ d : E, d • F.fl.z ∈ Lsub Λ F → ∃ o : 𝓞 E, (o : E) = d) →
    c * star c = 1 → F'.fl.z - c • F.fl.z ∈ Xsp F → F'.fl.X = F.fl.X →
    ∃ o : 𝓞 E, (o : E) = c ∧ ∃ N : ℕ, 0 < N ∧ o ^ N = 1
def ScalarCongruentOne : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : HSpace E) (r : ℕ) (T : ℕ) (Λ : Submodule (𝓞 E) S.V) (g : ℕ)
    (F F' : LFlag S r (T : E)) (o : 𝓞 E),
    Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ → F.fl.z ∈ Λ → IsAdmissible Λ g F F' →
    F'.fl.z - (o : E) • F.fl.z ∈ Xsp F →
    ∀ P : HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal → (T : 𝓞 E) ∉ P.asIdeal → o - 1 ∈ P.asIdeal
def RootsOfUnityFormal : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (ζ : R) (N : ℕ) (g1 g2 : ℕ) (P1 P2 : Ideal R), 0 < N → ζ ^ N = 1 →
    g1.Prime → g2.Prime → g1 ≠ g2 → P1 ≠ ⊤ → P2 ≠ ⊤ → (g1 : R) ∈ P1 → (g2 : R) ∈ P2 → ζ - 1 ∈ P1 → ζ - 1 ∈ P2 → ζ = 1
def ExistsPrimeAbove : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (p : ℕ), p.Prime → ∃ P : HeightOneSpectrum (𝓞 E), (p : 𝓞 E) ∈ P.asIdeal
def UnitriangularFrameLift (D : D7) : Prop :=
  ∀ (T : D.host.E) (Λ : Submodule (𝓞 D.host.E) (hS D).V) (F F' : LFlag (hS D) D.R.rS T),
    FixedHyp D Λ F → IsLift Λ F' → IsFixedConv Λ (gS D) F' →
    (∀ a, F'.fl.e a - F.fl.e a ∈ Xflag F a.val) → F'.fl.z - F.fl.z ∈ Xsp F →
    ∃ n ∈ NLam Λ F, ∀ a, n (F.fl.e a) = F'.fl.e a
end Formalism.MainNotions.BridgeLemma
end


