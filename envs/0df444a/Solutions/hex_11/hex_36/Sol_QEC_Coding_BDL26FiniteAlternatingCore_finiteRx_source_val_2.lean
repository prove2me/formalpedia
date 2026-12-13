-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_source_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:09.73109+00:00
-- url     : https://prove2.me/submissions/d95246cc-6d59-43a3-bea1-516ab11755da

import Definitions.hex_e4.hex_b5.Def_QEC_Coding_FourDimensionalToricCode_Decoder_Multiscale
import Mathlib.LinearAlgebra.StdBasis
import Definitions.hex_b6.hex_7f.Def_QEC_Coding_FiniteAlternatingConstruction_Core
set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.BDL26FiniteAlternatingCore
open MultiscaleDecoder
open Module
attribute [instance] FiniteCochainCarrier.fintypeC0
attribute [instance] FiniteCochainCarrier.fintypeC1
attribute [instance] FiniteCochainCarrier.fintypeC2
theorem solution (depth i : Nat) (h : 2 * i < depth) :
    (finiteRxStepIndex depth i h).castSucc.val = 2 * i := by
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
  | (try unfold finiteRxStepIndex; try unfold depth; try unfold castSucc.val; first | rfl | simp_all | ring | omega | grind | aesop)
