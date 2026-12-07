-- Prove2me | solution 2 for GlobalTheory.InertDivUniq.sum_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:55:25.684125+00:00
-- url     : https://prove2.me/submissions/4bbfc15e-722a-45c9-8c50-fb55c067b980

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardKilledByInType
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertDivUniq
theorem solution (s : List ℕ) (f : ℕ → ℕ) : (s.map f).sum = ∑ i : Fin s.length, f (s.get i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
