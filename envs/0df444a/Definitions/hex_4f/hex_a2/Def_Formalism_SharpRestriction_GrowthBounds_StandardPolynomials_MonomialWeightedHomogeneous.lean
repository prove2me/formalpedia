-- Prove2me | Definitions.hex_4f.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialWeightedHomogeneous
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T21:19:16.168771+00:00
-- url     : https://prove2.me/theorems/4fa249c0-c6bb-5e1f-8f52-38fa9a799c25
-- title:
--   Monomial Weighted Homogeneous
-- statement:
--   Definitions and structural lemmas for Monomial Weighted Homogeneous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialWeightedHomogeneous.lean

import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
import Definitions.hex_da.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreDef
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
open Formalism.MainNotions.G MvPolynomial
section Small
variable {X : Loc} {O : Type} [CommRing O] [IsDomain O]
end Small
section Ord
variable {X : Loc} [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF X.p X.n') O] {w : O}
  {g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n')}
  {J : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)] {B : J → Type} [∀ j, Fintype (B j)] {M : Type} [Fintype M]
end Ord
def multMk0 (X : Loc) (β : GlobalTheory X) : IM X → ℕ
  | Sum.inr (Sum.inr (Sum.inr _)) => 0
  | a => multMk X β a
end Formalism.MainNotions.ColumnSystems.Pf


