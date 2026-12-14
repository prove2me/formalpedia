-- Prove2me | solution 2 for CollatzEndpointTransport.FixedTotal.encodeBlocks_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:19:01.640584+00:00
-- url     : https://prove2.me/submissions/250666f6-a2fe-4e56-ba3e-b5fa84ecaad4

import Definitions.hex_28.hex_27.Def_CollatzEndpointTransport_Common_TerrasIntegerAffine
import Definitions.hex_13.hex_b0.Def_CollatzEndpointTransport_Linear_FixedTotalComposition
import Mathlib.Data.List.OfFn
import Definitions.hex_dc.hex_70.Def_CollatzEndpointTransport_Linear_FixedTotalWordCorrection
set_option autoImplicit false
open CollatzEndpointTransport
open CollatzEndpointTransport.FixedTotal
open Nat Finset
theorem solution (k : ℕ) (ks : List ℕ) :
    encodeBlocks (k :: ks) = encodePart k ++ encodeBlocks ks := by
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
  | (try unfold encodePart; try unfold encodeBlocks; first | rfl | omega | ring | norm_num | simp_all | grind)
