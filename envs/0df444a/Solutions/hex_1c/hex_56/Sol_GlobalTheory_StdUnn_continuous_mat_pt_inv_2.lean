-- Prove2me | solution 2 for GlobalTheory.StdUnn.continuous_mat_pt_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:25:53.405407+00:00
-- url     : https://prove2.me/submissions/eb48fbc5-0c7d-4ea3-9d01-d31e1ef2958e

import Mathlib
import Definitions.hex_c2.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinPolesStd_3ec38415b2a08096
import Definitions.hex_18.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinSimplePoleOfDoublingMethod_eea702fa33a2d0b6
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_f1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledBasisSkewColumnMatrixGramInverse
import Definitions.hex_96.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousStandardUnitaryChartAndSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdUnn
theorem solution (D : D7) (n : ℕ) : Continuous (fun g : G D n => mat g⁻¹) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold mat; first | fun_prop | continuity | measurability | simp_all | aesop)
