-- Prove2me | Definitions.hex_45.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_KillWinFromCut
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:39:23.287308+00:00
-- url     : https://prove2.me/theorems/45d17b53-e3e5-57f8-9f2c-ac10ea81fb55
-- title:
--   Kill Win From Cut
-- statement:
--   Definitions and structural lemmas for Kill Win From Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/KillWinFromCut.lean

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.MainNotions.UnusedSlot80.CutU
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.WachCoordinates.Br
section Core
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
def RATCore (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 5 ≤ PD.p → ∀ (A : ArcP n) (a : ZMod n) (e : ℕ) (E₀ : ℕ) (E : ℕ → ℤ), E₀ ≤ 1 →
    (∀ s < e, -(A.Hs a e s : ℤ) ≤ E s ∧ E s ≤ A.Hs a e s) →
    ∀ f : W.EE, InFr W a 1 (abelian₂ W A a e) f →
      (∀ s < e, ∃ κ : ℕ, ∃ f₁ f₂ : W.EE, lE W κ * f = f₁ + f₂ ∧
        InFr W a (ps W s ^ (E s).toNat)
          (ps W s ^ (-(E s)).toNat * ∏ t ∈ (Finset.range e).erase s, ps W t ^ A.Hs a e t) f₁ ∧
        InFr W a (W.π₀ * abelian₂ W A a e) 1 f₂) →
      (E₀ = 1 → ∃ κ : ℕ, ∃ f₁ f₂ : W.EE, lE W κ * f = f₁ + f₂ ∧
        InFr W a W.π₀ (abelian₂ W A a e) f₁ ∧ InFr W a (W.π₀ * abelian₂ W A a e) 1 f₂) →
      ∃ f₁ f₂ : W.EE, f = f₁ + f₂ ∧
        InFr W a (W.π₀ ^ E₀ * ∏ s ∈ Finset.range e, ps W s ^ (E s).toNat)
          (∏ s ∈ Finset.range e, ps W s ^ (-(E s)).toNat) f₁ ∧
        InFr W a (W.π₀ * abelian₂ W A a e) 1 f₂
def InvLevCore (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.LiftingTheory.CaseA W → 5 ≤ PD.p → ∀ (a : ZMod n) (s : ℕ) (T : Finset ℕ) (e : ℕ → ℕ), s ∉ T →
    ∀ f : W.EE, InFr W a 1 (∏ t ∈ T, ps W t ^ e t) f →
    (∃ κ : ℕ, InFr W a (ps W s) (∏ t ∈ T, ps W t ^ e t) (lE W κ * (W.γE W.gam f - f))) →
    ∃ (κ : ℕ) (x : O), InFr W a (ps W s) (∏ t ∈ T, ps W t ^ e t)
      (lE W κ * f - algebraMap (LetA O n) W.EE (letE a) * algebraMap O W.EE x)
def KillWinFromCut [IsDomain O] (W : LocWach PD LL O v n) : Prop :=
  Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W → KillerLevCore W → Formalism.MainNotions.UnusedSlot80.KL.PsStable W → W.π₀ ∈ W.AΔ → RATCore W → InvLevCore W →
    Formalism.MainNotions.UnusedSlot80.UnivF.KillWinCore W
end Core
end Formalism.MainNotions.UnusedSlot80.CutU


