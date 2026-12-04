-- Prove2me | solution 1 for GlobalTheory.SumHecke.infPart_cA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:38.837853+00:00
-- url     : https://prove2.me/submissions/d7131a0f-2c87-4a92-ae16-216a470f3aaf

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_34.hex_08.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsRootNotMem
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_c3.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentComponentOfGroupElement
import Definitions.hex_f9.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilOperatorIdempotentSumVacuumNormalisedSum
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_4a.hex_14.Thm_GlobalTheory_SplitScalar_cA_realIdem
import Theorems.hex_4f.hex_6a.Thm_GlobalTheory_SplitScalar_infPart_realIdem
import Theorems.hex_23.hex_96.Thm_GlobalTheory_SplitScalar_realIdem_mul_of_fin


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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SumHecke
open GlobalTheory.SplitScalar GlobalTheory.SplitHecke
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SumHecke
theorem _root_.solution (a : AE D) (h : infPart D a = 0) : infPart D (cA D a) = 0 := by
  have h1 := realIdem_mul_of_fin h
  have h2 : realIdem D * cA D a = 0 := by
    rw [← cA_realIdem, ← RingHom.map_mul, h1, RingHom.map_zero]
  have h3 := congrArg (infPart D) h2
  rwa [RingHom.map_mul, infPart_realIdem, one_mul, RingHom.map_zero] at h3
end GlobalTheory.SumHecke
