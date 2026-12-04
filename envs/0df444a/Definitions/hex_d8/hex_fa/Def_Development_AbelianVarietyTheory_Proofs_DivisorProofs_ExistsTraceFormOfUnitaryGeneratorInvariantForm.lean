-- Prove2me | Definitions.hex_d8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFormOfUnitaryGeneratorInvariantForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFormOfUnitaryGeneratorInvariantForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:32:45.094098+00:00
-- url     : https://prove2.me/theorems/d8fad3b8-f68e-5ee8-9152-18f691c1ed09
-- title:
--   Exists Trace Form Of Unitary Generator Invariant Form
-- statement:
--   Definitions and structural lemmas for Exists Trace Form Of Unitary Generator Invariant Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTraceFormOfUnitaryGeneratorInvariantForm.lean

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
namespace GlobalTheory.TwLat.BetaEx
variable {K : GlobalTheory.UnitLemma.UQ} {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ}
def sv (G : Matrix (Fin m) (Fin m) K.E) (x y : Fin m → K.E) : K.E :=
  x ⬝ᵥ (G *ᵥ fun j => K.c (y j))
def sf (b : Module.Basis (Fin m) K.E B.A) (G : Matrix (Fin m) (Fin m) K.E) (a z : B.A) : K.E :=
  sv G (b.repr a) (b.repr z)
variable (b : Module.Basis (Fin m) K.E B.A) (G : Matrix (Fin m) (Fin m) K.E)
end GlobalTheory.TwLat.BetaEx
namespace GlobalTheory.TwLat.BetaEx
variable {K : GlobalTheory.UnitLemma.UQ} {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ}
variable (b : Module.Basis (Fin m) K.E B.A) (G : Matrix (Fin m) (Fin m) K.E)
end GlobalTheory.TwLat.BetaEx
namespace GlobalTheory.TwLat.BetaEx
end GlobalTheory.TwLat.BetaEx


