-- Prove2me | solution 3 for GlobalTheory.DualPairCompare.leftMul_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:22.089574+00:00
-- url     : https://prove2.me/submissions/849367a7-6096-47e1-978e-0b65492636bd

import Mathlib
import Definitions.hex_5c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_StdCharIffInt
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {R : Type} [CommRing R] {a b : ℕ}
theorem solution (J Ji : Matrix (Fin a) (Fin a) R) (h1 : Ji * J = 1) (x : Matrix (Fin a) (Fin b) R) :
    leftMul J Ji h1 x = Jiᵀ * x := by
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
  | (try unfold leftMul; first | rfl | simp_all | ring | omega | grind | aesop)
