-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.S3x9.block32_levi_embedding
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:39:02.575661+00:00
-- url     : https://prove2.me/submissions/9b94e31c-d46a-412c-9706-a6319dc95ff8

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
theorem solution {A : Type} [CommRing A] {r k : ℕ} (h : Matrix (Fin k) (Fin k) A) :
    b32 (hEmb r h) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
