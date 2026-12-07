-- Prove2me | solution 2 for GlobalTheory.IwasawaLowerTri.permMatrix_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:16.56703+00:00
-- url     : https://prove2.me/submissions/4ae98af6-a92a-4433-b737-a37777cb9e1d

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnimodularMulLowerTriangularOfDetN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.IwasawaLowerTri
variable (V F : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F]
theorem solution {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.permMatrix V).map (algebraMap V F) = σ.permMatrix F := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
