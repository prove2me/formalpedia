-- Prove2me | solution 1 for GlobalTheory.ZH.PureWt.translate_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:24:44.144091+00:00
-- url     : https://prove2.me/submissions/7a48392f-8d52-4fbb-8e56-1a188f721787

import Mathlib
import Definitions.hex_57.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasWtZero
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_9b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CoordOfHasWeight
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasTorusWeightIffTorusEquivariant
import Theorems.hex_89.hex_2b.Thm_GlobalTheory_GtBaseChange_translate_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PureWt
variable {S : Scheme.{0}} {E : SplitExt S} {G : Over S} [GrpObj G] (D : E.GtDatum G)
namespace GlobalTheory.ZH.PureWt
theorem _root_.solution {Z : Over S} (τ : Z ⟶ splitTorus S E.X) (g : Z ⟶ G) (V : E.B.left.Opens) (z : Z.left)
    (hz : g.left z ∈ D.q.left ⁻¹ᵁ V) : ((τ ≫ D.i) * g).left z ∈ D.q.left ⁻¹ᵁ V :=
  haveI := D.q_hom
  GtBaseChange.translate_mem D.q D.i D.isKernel τ g V z hz
end GlobalTheory.ZH.PureWt
