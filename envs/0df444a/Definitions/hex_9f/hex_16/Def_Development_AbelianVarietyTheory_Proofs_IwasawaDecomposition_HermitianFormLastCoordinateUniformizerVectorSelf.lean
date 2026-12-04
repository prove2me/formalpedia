-- Prove2me | Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T13:42:51.006776+00:00
-- url     : https://prove2.me/theorems/9f16c7bc-26f9-51d2-986b-e5dfc16f39d8
-- title:
--   Hermitian Form Last Coordinate Uniformizer Vector Self
-- statement:
--   Definitions and structural lemmas for Hermitian Form Last Coordinate Uniformizer Vector Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HermitianFormLastCoordinateUniformizerVectorSelf.lean

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_cd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoordsStatement
import Definitions.hex_45.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnsPeriodMapDatumOkAndOverLevelPrime
import Definitions.hex_dd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMCastSuccLast
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValDetSubOneLt
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOrbitsOfFiniteFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.TilX
section GenP
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GenP
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
section GenR
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {n : ℕ}
end GenR
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
section GenT
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] {N n : ℕ} (hN : N = n + 1)
def zext {A : Type} [Zero A] (a : Fin n → A) : Fin N → A := fun j => if h : j.1 < n then a ⟨j.1, h⟩ else 0
end GenT
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
section GenU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
end GenU
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
section Gen3
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen3
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
def z0v (B : Base) (X : PreX B.toPre) (u : B.Word) : Fin (B.R.N B.R.m) → B.host.E :=
  fun j => if j.1 + 1 = B.R.N B.R.m then ((X.piT u : 𝓞 B.host.E) : B.host.E) else 0
variable (l : I.Laws) (Z : TC.Later B (I.cols l))
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l))
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
section Gen4
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Gen4
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
section Gen6
variable {E R : Type} [Field E] [CommRing R] {N n : ℕ} (hN : N = n + 1)
end Gen6
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
end GlobalTheory.Mem.Col2.TilX
namespace GlobalTheory.Mem.Col2.TilX
variable {B : Base} {X : PreX B.toPre}
end GlobalTheory.Mem.Col2.TilX
end


