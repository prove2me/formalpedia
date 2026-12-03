-- Prove2me | solution 1 for GlobalTheory.HilbAff.Locus.isOpenMap_fromSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:02.212365+00:00
-- url     : https://prove2.me/submissions/a8731327-ff42-4e2b-82d1-174bcc2186a7

import Mathlib
import Definitions.hex_ae.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapBcComp
import Definitions.hex_2e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackPbMap
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_6a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeModuleComplementSupportCompact
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
import Definitions.hex_73.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportQuotientSpanIffOfIsPushoutStatement
import Definitions.hex_81.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsFiniteFlatRankOfFiniteFlatStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenAffineHilbertChartBasicLocus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open GlobalTheory GlobalTheory.HilbAff GlobalTheory.HilbAff.Locus
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {r N : ℕ}
namespace GlobalTheory.HilbAff.Locus
theorem _root_.solution {T : Scheme.{0}} {U : T.Opens} (hU : IsAffineOpen U) :
    IsOpenMap hU.fromSpec :=
  hU.fromSpec.isOpenEmbedding.isOpenMap
end GlobalTheory.HilbAff.Locus
