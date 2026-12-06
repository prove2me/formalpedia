-- Prove2me | solution 2 for GlobalTheory.T.exists_torsion_pair_representative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:22:27.05549+00:00
-- url     : https://prove2.me/submissions/9c531724-3154-408a-85dd-d78b45105951

import Mathlib
import Definitions.hex_b8.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentative
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_f0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionPairRepresentativeStatement
import Theorems.hex_9b.hex_dd.Thm_GlobalTheory_PairScheme_pairRep_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ y : P.D.toPre.X, ∃ (N : Over W.toScheme) (p₀ : QkPtW P.D.toPre W ψW k N), PairRep ψW k y N p₀ := by
  first | exact @GlobalTheory.PairScheme.pairRep_exists | exact GlobalTheory.PairScheme.pairRep_exists | (intros; apply GlobalTheory.PairScheme.pairRep_exists <;> assumption)
end _root_.GlobalTheory.T
