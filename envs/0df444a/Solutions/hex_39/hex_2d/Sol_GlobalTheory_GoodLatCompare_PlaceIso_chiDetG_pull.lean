-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.PlaceIso.chiDetG_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:27.392845+00:00
-- url     : https://prove2.me/submissions/25320a4f-ad6d-46e0-a4eb-b2553e58da16

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_31.hex_55.Thm_GlobalTheory_GoodLatCompare_PlaceIso_grp_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
open GlobalTheory.GoodLatCompare.PlaceIso
variable {D : D7} {Pg : Finset (Pl D.host.E)} (P : PlaceIso D Pg) {LL : Type} [Field LL]
namespace GlobalTheory.GoodLatCompare.PlaceIso
theorem _root_.solution (χ : ∀ PP : ↥Pg, (kP PP.1)ˣ →* LLˣ) (g : G0g D.nd) :
    chiDetG D (P.pullChi χ) g = ∏ PP : ↥Pg, χ PP (Matrix.GeneralLinearGroup.det (P.grp g PP)) := by
  rw [chiDetG, MonoidHom.finsetProd_apply]
  refine Fintype.prod_equiv P.pl _ _ fun v => ?_
  rw [grp_apply, Matrix.GeneralLinearGroup.map_det]
  rfl
end GlobalTheory.GoodLatCompare.PlaceIso
