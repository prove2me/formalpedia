-- Prove2me | Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
-- name    : ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:14:03.532221+00:00
-- url     : https://prove2.me/theorems/5250206b-e111-5f87-a93e-1d5f1cadf4bf
-- title:
--   Pull Dominate Statement
-- statement:
--   Definitions and structural lemmas for Pull Dominate Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/PullDominateStatement.lean

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
def PullRWStatement : Prop :=
  ∀ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (h : X' → X) (hc : Continuous h)
    (L : LocPot X) (s : X → X → ℂ),
    rW (L.pullback h hc) (fun x y => s (h x) (h y)) = rW L s ∘ h ∧
      bdry (fun x y => s (h x) (h y)) = h ⁻¹' bdry s
def PullPshStatement : Prop :=
  ∀ {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (A : FinHolAtlas e X)
    (A' : FinHolAtlas e' X') (h : X' → X) (hh : HoloMap A' A h) (P : LocPot X) (U : Set X)
    (f : X → ℝ), IsOpen U → IsPotential A P →
      (A.SmoothOn U f → A'.SmoothOn (h ⁻¹' U) (f ∘ h)) ∧
      (IsPsh A P → IsPsh A' (P.pullback h hh.1)) ∧
      (A.SmoothOn U f → IsPshOn A U (P + LocPot.ofFun f) →
        IsPshOn A' (h ⁻¹' U) (P.pullback h hh.1 + LocPot.ofFun (f ∘ h)))
def PullDominateStatement : Prop :=
  ∀ {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] [CompactSpace X']
    [T2Space X'] (A : FinHolAtlas e X) (A' : FinHolAtlas e' X') (h : X' → X) (hh : HoloMap A' A h)
    (Θ : LocPot X) (Θ' : LocPot X'), IsPotential A Θ → IsPotential A' Θ' → IsPosPot A' Θ' →
      ∃ K : ℝ, 0 ≤ K ∧ IsPsh A' (Θ'.rsmul K + (Θ.pullback h hh.1).rsmul (-1))
def RegFamilyC2Pullback : Prop :=
  ∀ {e e' : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (A : FinHolAtlas e X)
    (A' : FinHolAtlas e' X') (h : X' → X) (hh : HoloMap A' A h) (s : X → X → ℂ) (ph : X → ℝ)
    (phT : ℝ → X → ℝ), A.SmoothOn (bdry s)ᶜ ph →
    (∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), A.Smooth (phT t)) → IsRegFamilyC2 A s ph phT →
      IsRegFamilyC2 A' (fun x y => s (h x) (h y)) (ph ∘ h) (fun t => phT t ∘ h)
end
end ReciprocityTheory.AnForm.P


