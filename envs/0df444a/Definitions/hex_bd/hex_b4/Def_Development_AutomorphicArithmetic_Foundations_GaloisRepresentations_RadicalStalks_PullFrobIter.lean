-- Prove2me | Definitions.hex_bd.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PullFrobIter
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_PullFrobIter
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T22:41:55.671961+00:00
-- url     : https://prove2.me/theorems/bdb40b23-8490-557f-9cf1-aafb2dab26a3
-- title:
--   Pull Frob Iter
-- statement:
--   Definitions and structural lemmas for Pull Frob Iter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/PullFrobIter.lean

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_91.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackDeRhamMapExists
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRelDimAndDiagonalIsLineBundleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct
namespace UpperTheory.Gal.Ord
section SlopeTestRemainingChoices
open GlobalTheory.Published.AbelianDeRham
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {A : Over (Sp R)} [GrpObj A]
  {A' : Over (Sp R')} [GrpObj A'] {φ : A'.left ⟶ A.left}
end SlopeTestRemainingChoices
section Down
open GlobalTheory.Published.AbelianDeRham
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : Over (Sp K)} [GrpObj A]
  {A' : Over (Sp L)} [GrpObj A'] {φ : A'.left ⟶ A.left}
end Down
end UpperTheory.Gal.Ord


