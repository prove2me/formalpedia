-- Prove2me | Definitions.hex_2e.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwistedModuleFiniteProjectiveRank
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:50:04.69113+00:00
-- url     : https://prove2.me/theorems/2e999393-17ce-50e2-b9b8-b43bb78c5148
-- title:
--   Twisted Module Finite Projective Rank
-- statement:
--   Definitions and structural lemmas for Twisted Module Finite Projective Rank, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TwistedModuleFiniteProjectiveRank.lean

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.Ar.TwModule
open GlobalTheory.CompanionTheory.Ar
variable {O : Type} [CommRing O] (s : O ≃+* O) (L : Type) [AddCommGroup L] [Module O L]
def twOut {n : ℕ} (f : (Fin n → O) →ₗ[O] L) : (Fin n → O) →ₗ[O] TwMod s L where
  toFun v := (show TwMod s L from f (fun i => s (v i)))
  map_add' v w := by
    have : (fun i => s ((v + w) i)) = (fun i => s (v i)) + (fun i => s (w i)) := by
      funext i; simp
    show f (fun i => s ((v + w) i)) = f (fun i => s (v i)) + f (fun i => s (w i))
    rw [this, map_add]
  map_smul' c v := by
    have : (fun i => s ((c • v) i)) = s c • (fun i => s (v i)) := by
      funext i; simp
    show f (fun i => s ((c • v) i)) = s c • f (fun i => s (v i))
    rw [this, map_smul]
def twIn {n : ℕ} (r : L →ₗ[O] (Fin n → O)) : TwMod s L →ₗ[O] (Fin n → O) where
  toFun x := fun i => s.symm (r (show L from x) i)
  map_add' x y := by
    funext i
    have h : r (show L from x + y) i = r (show L from x) i + r (show L from y) i :=
      congrFun (map_add r (show L from x) (show L from y)) i
    exact (congrArg s.symm h).trans (map_add s.symm _ _)
  map_smul' c x := by
    funext i
    have h : r (show L from c • x) i = s c * r (show L from x) i :=
      congrFun (map_smul r (s c) (show L from x)) i
    refine (congrArg s.symm h).trans ?_
    show s.symm (s c * r (show L from x) i) = c * s.symm (r (show L from x) i)
    rw [map_mul, s.symm_apply_apply]
end GlobalTheory.CompanionTheory.Ar.TwModule
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar


