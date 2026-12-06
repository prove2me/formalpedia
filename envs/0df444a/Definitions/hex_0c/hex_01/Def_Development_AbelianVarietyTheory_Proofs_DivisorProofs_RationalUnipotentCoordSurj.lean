-- Prove2me | Definitions.hex_0c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordSurj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordSurj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:52:36.826719+00:00
-- url     : https://prove2.me/theorems/0c01a56c-4902-5b4c-8b81-054aad7701de
-- title:
--   Rational Unipotent Coord Surj
-- statement:
--   Definitions and structural lemmas for Rational Unipotent Coord Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalUnipotentCoordSurj.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleAdaptedPlaneLocalFactor
import Definitions.hex_1c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinateAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.UnipDom
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.UnipRat
open Matrix GlobalTheory.LeviLine
variable {R : Type} [CommRing R] {n : ℕ}
def eich (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (x w : Fin n → R) (k : R) : Matrix (Fin n) (Fin n) R :=
  1 - vecMulVec x (J *ᵥ fun i => c (w i)) - vecMulVec w (J *ᵥ fun i => c (x i)) - k • vecMulVec x (J *ᵥ fun i => c (x i))
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
variable {c J}
end GlobalTheory.ThK.UnipRat
namespace GlobalTheory.ThK.UnipRat
open Matrix GlobalTheory.LeviLine
variable {R : Type} [CommRing R] {n m : ℕ}
end GlobalTheory.ThK.UnipRat
end


