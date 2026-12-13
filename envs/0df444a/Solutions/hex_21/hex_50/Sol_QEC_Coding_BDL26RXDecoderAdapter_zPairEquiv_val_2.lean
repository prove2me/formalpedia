-- Prove2me | solution 2 for QEC.Coding.BDL26RXDecoderAdapter.zPairEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.498934+00:00
-- url     : https://prove2.me/submissions/76a278e6-cc5f-4c25-a627-2e67959b331f

import Mathlib
import Definitions.hex_f4.hex_3d.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Regions
import Definitions.hex_19.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Sectors
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation) (S : OddScale)
    (p : P.Z × Fin 2) : (zPairEquiv P S p).val = Sum.inr p := by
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
  | (try unfold zPairEquiv; try unfold val; try unfold Sum.inr; first | rfl | simp_all | ring | omega | grind | aesop)
