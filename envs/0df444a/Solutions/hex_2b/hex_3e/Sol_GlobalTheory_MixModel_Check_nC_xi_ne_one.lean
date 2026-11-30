-- Prove2me | solution 1 for GlobalTheory.MixModel.Check.nC_xi_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:23.415932+00:00
-- url     : https://prove2.me/submissions/341beeb9-3beb-4965-9a19-a2dc8af3410e

import Mathlib
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_20.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_MixedModelTargetHeisenbergAnisotropicPart
import Theorems.hex_46.hex_1b.Thm_GlobalTheory_MixModel_Check_nC_injective
import Theorems.hex_e0.hex_d7.Thm_GlobalTheory_DualPairCompare_embedding_xi_zero_ne_zero
import Theorems.hex_a6.hex_07.Thm_GlobalTheory_MixModel_HypDec_nC_zero
import Theorems.hex_70.hex_31.Thm_GlobalTheory_MixModel_incA_injective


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
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixModel GlobalTheory.MixModel.Check
open GlobalTheory.OrientedHeis HypDec
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.MixModel.Check
theorem _root_.solution (D : D7) : (hypDecThree D).nC (xiSkew D 1) ≠ 1 := fun h => by
  have h1 := congrArg Subtype.val (nC_injective (hypDecThree D) (h.trans (hypDecThree D).nC_zero.symm))
  have h2 : incA D D.host.xi0 * 1 = 0 := congrFun (congrFun h1 0) 0
  rw [mul_one, ← map_zero (incA D)] at h2
  exact GlobalTheory.DualPairCompare.embedding_xi_zero_ne_zero D (incA_injective h2)
end GlobalTheory.MixModel.Check
