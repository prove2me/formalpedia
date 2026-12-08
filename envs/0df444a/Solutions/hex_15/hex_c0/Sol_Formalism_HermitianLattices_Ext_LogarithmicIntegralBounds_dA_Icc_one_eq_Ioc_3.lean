-- Prove2me | solution 3 for Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.dA_Icc_one_eq_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:15:52.521883+00:00
-- url     : https://prove2.me/submissions/e499f130-0692-4a5a-a300-67365b708948

import Mathlib
import Definitions.hex_20.hex_bd.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MeanSquareHypWIff
import Definitions.hex_09.hex_67.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqDiagA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
open Formalism.HermitianLattices.ZeroFreeRegionGL2
open ArithmeticFunction (vonMangoldt)
theorem solution (M : ℕ) : Icc 1 M = Ioc 0 M := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Icc; try unfold Ioc; first | rfl | omega | ring | norm_num | simp_all | grind)
