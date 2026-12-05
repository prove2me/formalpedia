-- Prove2me | solution 1 for GlobalTheory.T.absIrrChar_comp_mem_complexIrrCharSet
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:13.705512+00:00
-- url     : https://prove2.me/submissions/206e0673-f07e-466c-b544-a93198204489

import Mathlib
import Definitions.hex_54.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSet
import Mathlib
import Definitions.hex_57.hex_fa.Def_Formalism_LocalToGlobal_Columns_GoodXgFin
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharCompMemComplexIrrCharSetStatement
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_absIrrChar_comp_mem_gxIrrSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
set_option maxHeartbeats 1000000
theorem solution : ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G] {K : Type} [inst_2 : Field K] [inst_3 : CharZero K] (σ : K →+* ℂ) (χ : G → K), IsAbsIrrChar χ → (fun g => σ (χ g)) ∈ Formalism.L2.Col.gxIrrSet (G := G) ℂ := by
  first | exact @GlobalTheory.absIrrChar_comp_mem_gxIrrSet | exact GlobalTheory.absIrrChar_comp_mem_gxIrrSet | (intros; apply GlobalTheory.absIrrChar_comp_mem_gxIrrSet <;> assumption)
