-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.hDeltaEquiv_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:49.000252+00:00
-- url     : https://prove2.me/submissions/c16e4984-4a87-4975-8325-8baf1d391f75

import Mathlib
import Definitions.hex_c2.hex_5b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_Linear
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Theorems.hex_a7.hex_45.Thm_P2M_GroundTheory_Arith_SchemeCoh_H___naturality_5bd251632428

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
noncomputable section
open CategoryTheory Opposite TopologicalSpace Limits Abelian AlgebraicGeometry
universe w w' u
variable {X : TopCat.{u}} {ι : Type w} (U : ι → Opens X)
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  {S S' : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact) (hS' : S'.ShortExact) (α : S ⟶ S')
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [Injective S.X₂] [Injective S'.X₂] (m : ℕ)
    (x : Sheaf.H.{w'} S.X₃ (m + 1)) :
    hDeltaEquiv hS' m (Sheaf.H.map α.τ₃ (m + 1) x) =
      Sheaf.H.map α.τ₁ (m + 2) (hDeltaEquiv hS m x) :=
  H.δ_naturality hS hS' α (m + 1) (m + 2) rfl x
end GroundTheory.Arith.SchemeCoh
