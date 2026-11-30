-- Prove2me | Definitions.hex_6c.hex_6a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_LinearFormDegree_InvFun
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:40:38.344741+00:00
-- url     : https://prove2.me/theorems/6c6ac6e6-ad44-455a-8fcb-587fa7b9c7cc
-- title:
--   Inv Fun
-- statement:
--   Definitions and structural lemmas for Inv Fun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PlaceDivisors/LinearFormDegree/InvFun.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
namespace ReciprocityTheory.ChartRestriction.G.LF.InvFun
variable {σ R : Type} [CommRing R]
section Inv
variable [Fintype σ] [DecidableEq σ]
def lin (A : Matrix σ σ R) (f : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun i => ∑ j, C (A i j) * f j
def nl (φ : σ → MvPowerSeries σ R) (L : Matrix σ σ R) : σ → MvPowerSeries σ R :=
  fun i => φ i - lin L (fun j => X j) i
def it (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R) : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | n + 1 => lin M (fun j => X j - subst (it φ L M n) (nl φ L j))
end Inv
section Inv2
variable [Fintype σ] [DecidableEq σ] (φ : σ → MvPowerSeries σ R) (L M : Matrix σ σ R)
  (hnl : ∀ i, 2 ≤ (nl φ L i).order)
def lim (i : σ) : MvPowerSeries σ R := fun e => coeff e (it φ L M e.degree i)
end Inv2
section Main
variable [Fintype σ] [DecidableEq σ]
end Main
end ReciprocityTheory.ChartRestriction.G.LF.InvFun


