-- Prove2me | solution 1 for GlobalTheory.LinkKappa.ofAdj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:57:38.403827+00:00
-- url     : https://prove2.me/submissions/58cac8ff-f104-41b0-87fe-00b7d43d6f21

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_72.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianLinkMapAdditiveRationalEquivariant
import Theorems.hex_69.hex_50.Thm_GlobalTheory_MixModel_ratMx_adj
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_4f.hex_a6.Thm_GlobalTheory_MixModel_ratMx_smul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.LinkKappa
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule (ofAdj)
variable {D : D7}
namespace GlobalTheory.LinkKappa
theorem _root_.solution (L S : HSp D) {z : Mx D L.rank S.rank} (hz : z ∈ ratMx D L.rank S.rank) :
    ofAdj L S z ∈ ratMx D S.rank L.rank :=
  ratMx_smul _ (ratMx_mul (rat_mem S.gram⁻¹) (ratMx_mul (ratMx_adj hz) (rat_mem L.gram)))
end GlobalTheory.LinkKappa
