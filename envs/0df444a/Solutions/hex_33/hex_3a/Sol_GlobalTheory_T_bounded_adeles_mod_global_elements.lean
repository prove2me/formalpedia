-- Prove2me | solution 1 for GlobalTheory.T.bounded_adeles_mod_global_elements
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:33:50.118918+00:00
-- url     : https://prove2.me/submissions/180c9358-79fb-4f6c-85cb-8ef4f5fbd7e9

import Mathlib
import Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElements
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_08.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElementsStatement
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_QhtUnip_exists_rat_sub_mem_bdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type) (z : ι → AE F E), ∃ e : ι → E, (fun t => z t - inclR (F := F) (AF F) (e t)) ∈ Bdd F E ι := by
  first | exact @GlobalTheory.QhtUnip.exists_rat_sub_mem_bdd | exact GlobalTheory.QhtUnip.exists_rat_sub_mem_bdd | (intros; apply GlobalTheory.QhtUnip.exists_rat_sub_mem_bdd <;> assumption)
