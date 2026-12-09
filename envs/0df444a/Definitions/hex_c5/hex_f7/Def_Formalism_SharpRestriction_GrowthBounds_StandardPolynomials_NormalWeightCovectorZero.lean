-- Prove2me | Definitions.hex_c5.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NormalWeightCovectorZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:51:15.099865+00:00
-- url     : https://prove2.me/theorems/c5f77c3b-4c08-533f-93b5-cf3979565f7b
-- title:
--   Normal Weight Covector Zero
-- statement:
--   Definitions and structural lemmas for Normal Weight Covector Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NormalWeightCovectorZero.lean

import Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
section Wts
variable {X : Loc}
variable {K : Type} [CommRing K] {σ : Type}
end Wts
section Soft
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
def sgKS (O : Type) [CommRing O] [IsDomain O] (X : Loc) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) : RHH O X :=
  MvPolynomial.X ((topStart X j, true), 0) ^ (X.p ^ (segDists X.TT j).get i) * MvPolynomial.X ((topOdd X j i, false), 0)
def dgKS (X : Loc) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) : X.TT × Bool → ℕ := fun l =>
  X.p ^ (segDists X.TT j).get i * dX (topStart X j, true) l + dX (topOdd X j i, false) l
def sgKW (O : Type) [CommRing O] [IsDomain O] (X : Loc) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) (c : Fin X.m) :
    RHH O X :=
  MvPolynomial.X ((topOdd X j i, true), c.succ) * MvPolynomial.X ((topStart X j, true), 0) ^ (X.p ^ (segDists X.TT j).get i)
def dgKW (X : Loc) (j : Fin (numSeg X.TT)) (i : Fin (segS X.TT j)) : X.TT × Bool → ℕ := fun l =>
  dX (topOdd X j i, true) l + X.p ^ (segDists X.TT j).get i * dX (topStart X j, true) l
def sgLoc (O : Type) [CommRing O] [IsDomain O] (X : Loc) : RHH O X :=
  ∏ j : Fin (numSeg X.TT), MvPolynomial.X ((topStart X j, true), 0) ^ (X.p ^ segG X.TT j - 1)
def dgLoc (X : Loc) : X.TT × Bool → ℕ := fun l =>
  ∑ j : Fin (numSeg X.TT), (X.p ^ segG X.TT j - 1) * dX (topStart X j, true) l
end Soft
end Formalism.MainNotions.ColumnSystems.Pf


