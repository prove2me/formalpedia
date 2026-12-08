-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.Mem.Chain.iota_ofMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:23:29.408428+00:00
-- url     : https://prove2.me/submissions/c9d5a50b-3f00-4066-b973-de12134dc4ca

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix MatrixOrder ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mem
variable {K : Type} [Field K]
attribute [instance] Chain.inst1 Chain.inst2 Chain.inst3
theorem solution (f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :
    (Chain.ofMap f).iota = f := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Chain.ofMap; try unfold iota; first | rfl | omega | ring | norm_num | simp_all | grind)
