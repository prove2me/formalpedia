-- Prove2me | solution 2 for Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds.dA_Icc_one_eq_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:19.037527+00:00
-- url     : https://prove2.me/submissions/feff1ec5-d7f1-43b0-9ade-0df6c942ffce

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
