-- Prove2me | solution 1 for GlobalTheory.CocInv.aff_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:03.565453+00:00
-- url     : https://prove2.me/submissions/c393f3ba-a52d-4578-926c-47eeb3a78f86

import Mathlib
import Definitions.hex_12.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivativeCechCocycleInvariantVectorFieldIsCobouStatement
import Definitions.hex_57.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionOfNaturalOnAlgebraPointsOfCoverStatement
import Definitions.hex_e9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoboundarySndTr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CocInv
variable {K : Type} [Field K] {A : Over (Sp K)} [GrpObj A]
namespace GlobalTheory.CocInv
theorem _root_.solution (V : A.left.affineOpens) : (Pt.aff (A.hom ≫ 𝟙 (Sp K)) V).In V.1 :=
  V.2.fromSpec_preimage_self.ge
end GlobalTheory.CocInv
