-- Prove2me | Definitions.hex_c4.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IdentityLiftWeightedHomog
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:20:08.807806+00:00
-- url     : https://prove2.me/theorems/c4f36f69-d84d-5dcf-a084-ecc31d276c83
-- title:
--   Identity Lift Weighted Homog
-- statement:
--   Definitions and structural lemmas for Identity Lift Weighted Homog, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/IdentityLiftWeightedHomog.lean

import Definitions.hex_c9.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MultidegAdd
import Definitions.hex_18.hex_52.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PsiRes0Ne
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
abbrev VarH (X : Loc) := (X.TT × Bool) × Fin (X.m + 1)
def wN (X : Loc) : VarH X → ℕ := fun v =>
  if (v.1.2 = true ∧ 1 ≤ v.2.val) ∨ (v.1.2 = false ∧ v.2.val < 1) then 1 else 0
def dX {X : Loc} (x l : X.TT × Bool) : ℕ := if x = l then 1 else 0
def wL (X : Loc) (l : X.TT × Bool) : VarH X → ℕ := fun v => dX v.1 l
section Grad
variable {X : Loc}
variable {K : Type} [CommRing K]
end Grad
section Int
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
end Int
section Lift
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O]
end Lift
section FacCalc
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O]
end FacCalc
structure SoftOK {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF X.p X.n') O] (w : O) (f : RHH O X) (od : ℕ) (sg : RHH O X) (dg : X.TT × Bool → ℕ) : Prop where
  fac : IsFac w f od sg
  sgHom : ∀ m ∈ sg.support, ndM X m = od
  liftPol : lift1 X O w f ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg
  sgPol : sg ∈ Pol (KK O) (ι := X.TT × Bool) (X.m + 1) dg
end Formalism.MainNotions.ColumnSystems.Pf


