-- Prove2me | Definitions.hex_26.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementTorusPart
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T20:58:05.196561+00:00
-- url     : https://prove2.me/theorems/26a46f15-4b51-5654-854a-98555bb806bb
-- title:
--   Exists Levi Element Torus Part
-- statement:
--   Definitions and structural lemmas for Exists Levi Element Torus Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviElementTorusPart.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
noncomputable section
namespace GlobalTheory.AdelicPlaneLevi
open Matrix
section Gen
variable {R : Type} [CommRing R] {n : ℕ} (c : R →+* R) (J : Matrix (Fin n) (Fin n) R)
def fR (u v : Fin n → R) : R := u ⬝ᵥ J *ᵥ (fun i => c (v i))
def lev (x y : Fin n → R) (t s : R) : Matrix (Fin n) (Fin n) R :=
  1 + (t - 1) • vecMulVec x (J *ᵥ fun i => c (y i)) - (s - 1) • vecMulVec y (J *ᵥ fun i => c (x i))
variable {c J}
variable {x y : Fin n → R} (hxx : fR c J x x = 0) (hyy : fR c J y y = 0) (hxy : fR c J x y = 1)
  (hyx : fR c J y x = -1)
include hxx hyy hxy hyx
end Gen
end GlobalTheory.AdelicPlaneLevi
namespace GlobalTheory.AdelicPlaneLevi
open Matrix
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Main
end GlobalTheory.AdelicPlaneLevi
end


