-- Prove2me | solution 1 for GlobalTheory.FinPl.LatMem.compInf_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:00:57.879913+00:00
-- url     : https://prove2.me/submissions/1ef652a9-e621-491f-956f-1d849601012e

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5c.hex_d1.Thm_GlobalTheory_AdelicU_Supp_tens_map_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl Matrix
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LatMem
variable {D : D7}
namespace GlobalTheory.FinPl.LatMem
theorem _root_.solution {a : AE D} (h : infPart D a = 0) (w : NumberField.InfinitePlace D.host.F) :
    GlobalTheory.AdelicU.compInf D.host.F D.host.E w a = 0 := by
  change Algebra.TensorProduct.map ((GlobalTheory.AutFunCompare.evW w).comp (fstA D.host.F)) (AlgHom.id _ _) a = 0
  rw [← GlobalTheory.AdelicU.Supp.tens_map_map]
  change Algebra.TensorProduct.map (GlobalTheory.AutFunCompare.evW w) (AlgHom.id _ _) (infPart D a) = 0
  rw [h, map_zero]
end GlobalTheory.FinPl.LatMem
