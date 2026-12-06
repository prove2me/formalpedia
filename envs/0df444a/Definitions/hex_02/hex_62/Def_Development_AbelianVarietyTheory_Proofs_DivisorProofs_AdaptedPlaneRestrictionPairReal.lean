-- Prove2me | Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:43:15.429426+00:00
-- url     : https://prove2.me/theorems/02621475-7bb1-5ec0-9889-d37a564671a6
-- title:
--   Adapted Plane Restriction Pair Real
-- statement:
--   Definitions and structural lemmas for Adapted Plane Restriction Pair Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
noncomputable section
namespace GlobalTheory.MixedPlane
open Matrix
section Rank
variable {R : Type} [CommRing R] {N k : Type} [Fintype N] [DecidableEq N] [Fintype k] [DecidableEq k]
def rankMat (c : R →+* R) (D : Matrix N N R) (P : Matrix N k R) (C : Matrix k k R) : Matrix N N R :=
  1 + P * C * (D * P.map c)ᵀ
end Rank
end GlobalTheory.MixedPlane
namespace GlobalTheory.MixedPlane
open Matrix
section Plane
variable {R : Type} [CommRing R] {n m : ℕ}
def Pm (x y : Fin n → R) : Matrix (Fin n ⊕ Fin n) (Fin 4) R :=
  Matrix.of fun r i => (![Sum.elim x 0, Sum.elim y 0, Sum.elim 0 x, Sum.elim 0 y] : Fin 4 → Fin n ⊕ Fin n → R) i r
def gram0 : Matrix (Fin 4) (Fin 4) R := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]
def Cm (h : R) : Matrix (Fin 4) (Fin 4) R := !![0, 0, h, 0; -h, 0, 0, -1; 0, 1, -h, 1; -h, 0, 1, -1]
def Cm' (h : R) : Matrix (Fin 4) (Fin 4) R := !![0, -h, 0, -h; 0, 0, 1, 0; h, 0, -h, 1; 0, -1, 1, -1]
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {x y : Fin n → R}
end Plane
end GlobalTheory.MixedPlane
namespace GlobalTheory.MixedPlane
open Matrix
section Cols
variable {R : Type} [CommRing R] {n m : ℕ}
def colF (x : Fin n → R) (ι : Matrix (Fin n) (Fin m) R) : Fin m ⊕ Fin 2 → Fin n ⊕ Fin n → R :=
  Sum.elim (fun j => Sum.elim (fun r => ι r j) (fun r => ι r j)) ![Sum.elim x 0, Sum.elim 0 x]
def colS (x y : Fin n → R) (ι : Matrix (Fin n) (Fin m) R) : Fin m ⊕ Fin 2 → Fin n → R :=
  Sum.elim (fun j r => ι r j) ![x, y]
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {x y : Fin n → R} {ι : Matrix (Fin n) (Fin m) R}
end Cols
end GlobalTheory.MixedPlane
namespace GlobalTheory.MixedPlane
open Matrix
section Assemble
variable {R : Type} [CommRing R] {n m : ℕ}
end Assemble
end GlobalTheory.MixedPlane
namespace GlobalTheory.MixedPlane
open Matrix
section Det
variable {K : Type} [Field K] {n m : ℕ}
end Det
end GlobalTheory.MixedPlane


