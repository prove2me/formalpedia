-- Prove2me | Definitions.hex_c8.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBReducedTripleFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:01:14.277408+00:00
-- url     : https://prove2.me/theorems/c8c31294-5c33-5802-af08-d4b22266946d
-- title:
--   Config BReduced Triple First
-- statement:
--   Definitions and structural lemmas for Config BReduced Triple First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBReducedTripleFirst.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_6b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCtIntSub
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisjointLineMid
import Definitions.hex_48.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NeOfReNe
import Definitions.hex_e3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsShear
import Definitions.hex_70.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdapted
import Definitions.hex_d1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementSkewGood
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallMidJB
noncomputable section
namespace GlobalTheory.SwapShear
open GlobalTheory.LeviPlane
variable {R : Type} [CommRing R] (c : R →+* R) {n : ℕ}
def swapM (J : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  1 - Matrix.vecMulVec a (J *ᵥ fun i => c (b i)) + Matrix.vecMulVec b (J *ᵥ fun i => c (a i))
def shM (J : Matrix (Fin n) (Fin n) R) (P Q : Fin n → R) (t : R) : Matrix (Fin n) (Fin n) R :=
  1 + t • Matrix.vecMulVec P (J *ᵥ fun i => c (Q i)) + c t • Matrix.vecMulVec Q (J *ᵥ fun i => c (P i))
variable {c}
section Forms
variable (hc : ∀ x, c (c x) = x) {J : Matrix (Fin n) (Fin n) R} (hJ : ∀ i j, c (J j i) = -J i j)
include hc hJ
end Forms
end GlobalTheory.SwapShear
namespace GlobalTheory.SwapShear
open GlobalTheory.LeviPlane
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.SwapShear


