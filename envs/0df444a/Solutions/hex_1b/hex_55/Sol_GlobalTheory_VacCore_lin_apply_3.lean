-- Prove2me | solution 3 for GlobalTheory.VacCore.lin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:47:52.866486+00:00
-- url     : https://prove2.me/submissions/b00e8b49-b4c4-43cf-8c45-85bbd764c559

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_73.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzComplexStructureVacuumSolutionEqSmul
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacCore
theorem solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b z : V) :
    lin B a b z = 2 * Real.pi * Complex.I * (B z a : ℂ) + 2 * Real.pi * (B z b : ℂ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
