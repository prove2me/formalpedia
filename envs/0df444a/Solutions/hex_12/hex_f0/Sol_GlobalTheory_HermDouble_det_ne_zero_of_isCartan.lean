-- Prove2me | solution 1 for GlobalTheory.HermDouble.det_ne_zero_of_isCartan
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T14:58:44.626478+00:00
-- url     : https://prove2.me/submissions/3cf74088-7664-48af-917f-9d8b92edca40

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAndIwasawaOf
import Definitions.hex_92.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAdeleE
import Definitions.hex_a0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoublingOfHermitianSpace
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3a.hex_13.Thm_GlobalTheory_UnitaryVol_det_ne_zero_of_isCartan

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
noncomputable section
open GlobalTheory GlobalTheory.HermDouble
theorem solution {n : ℕ} {M θ : Matrix (Fin n) (Fin n) ℂ} (h : IsCartan M θ) : M.det ≠ 0 := by
  exact GlobalTheory.UnitaryVol.det_ne_zero_of_isCartan h
