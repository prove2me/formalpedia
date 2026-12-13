-- Prove2me | solution 2 for GlobalTheory.StdLatDeg.coord_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:05.925496+00:00
-- url     : https://prove2.me/submissions/2e487f59-3cfe-471b-8d33-96c8e96acedf

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
omit [NumberField K]
theorem solution {n : ℕ} (i : Fin n) (x : Fin n → K) (j : Fin 1) :
    coord K i x j = x i := by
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
  | (try unfold coord; first | rfl | simp_all | ring | omega | grind | aesop)
