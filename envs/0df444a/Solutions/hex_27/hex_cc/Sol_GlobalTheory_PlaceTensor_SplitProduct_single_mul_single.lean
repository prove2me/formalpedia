-- Prove2me | solution 1 for GlobalTheory.PlaceTensor.SplitProduct.single_mul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:29:24.988488+00:00
-- url     : https://prove2.me/submissions/c20a9cca-3b74-4ec5-9eee-d09e49402dd1

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_38.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SingleMulSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceTensor GlobalTheory.PlaceTensor.SplitProduct
variable {D : D7}
namespace GlobalTheory.PlaceTensor.SplitProduct
theorem _root_.solution {u w : FinPl D} (h : u ≠ w) :
    singleV D.host.F u 1 * singleV D.host.F w 1 = 0 := by
  classical
  ext1 z
  show singleV D.host.F u 1 z * singleV D.host.F w 1 z = 0
  by_cases hz : z = u
  · subst hz
    rw [show singleV D.host.F w 1 z = 0 from RestrictedProduct.single_eq_of_ne _ 1 h, mul_zero]
  · rw [show singleV D.host.F u 1 z = 0 from RestrictedProduct.single_eq_of_ne _ 1 hz, zero_mul]
end GlobalTheory.PlaceTensor.SplitProduct
