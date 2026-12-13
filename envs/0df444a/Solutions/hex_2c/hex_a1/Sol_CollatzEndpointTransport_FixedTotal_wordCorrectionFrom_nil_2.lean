-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.wordCorrectionFrom_nil
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:23:39.651002+00:00
-- url     : https://prove2.me/submissions/869c1c7e-b331-4bb1-95e8-28b36cf39f6c

import Definitions.hex_28.hex_27.Def_CollatzEndpointTransport_Common_TerrasIntegerAffine
import Definitions.hex_13.hex_b0.Def_CollatzEndpointTransport_Linear_FixedTotalComposition
import Mathlib.Data.List.OfFn
import Definitions.hex_dc.hex_70.Def_CollatzEndpointTransport_Linear_FixedTotalWordCorrection
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
theorem solution (i c : ℕ) :
    wordCorrectionFrom i c [] = c := by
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
  | (try unfold wordCorrectionFrom; first | rfl | simp_all | ring | omega | grind | aesop)
