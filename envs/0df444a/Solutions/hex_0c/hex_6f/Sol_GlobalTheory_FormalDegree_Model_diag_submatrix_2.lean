-- Prove2me | solution 2 for GlobalTheory.FormalDegree.Model.diag_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:38.993745+00:00
-- url     : https://prove2.me/submissions/5d6b3e9a-8096-4453-a015-4451073adf92

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model
theorem solution {n : ℕ} (π : Equiv.Perm (Fin n)) (d : Fin n → ℂ) (a : Fin n) :
    (Matrix.diagonal d).submatrix π.symm π.symm (π a) (π a) = d a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
