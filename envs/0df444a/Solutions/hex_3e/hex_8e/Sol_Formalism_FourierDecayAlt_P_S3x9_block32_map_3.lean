-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.S3x9.block32_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:42:06.230198+00:00
-- url     : https://prove2.me/submissions/46e63c27-96ea-41c3-8b3f-5739f1dc9b92

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ab.hex_17.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Minors
import Definitions.hex_7d.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block32EqZeroOfUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x9
open Matrix Finset
open Formalism.FourierDecayAlt.S3
open Formalism.DoubleCosetMeasures (IsUpUni IsLowUni upUniG)
theorem solution {A B : Type} {r k : ℕ} (f : A → B) (x : Matrix (Idx r k) (Idx r k) A) :
    b32 (x.map f) = (b32 x).map f := by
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
  | (try unfold x.map; try unfold map; first | rfl | omega | ring | norm_num | simp_all | grind)
