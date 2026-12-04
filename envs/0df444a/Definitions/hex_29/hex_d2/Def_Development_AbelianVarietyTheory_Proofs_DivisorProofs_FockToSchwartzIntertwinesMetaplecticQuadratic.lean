-- Prove2me | Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockToSchwartzIntertwinesMetaplecticQuadratic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:55.904073+00:00
-- url     : https://prove2.me/theorems/29d20174-67f3-59b5-97a9-655506450fb4
-- title:
--   Fock To Schwartz Intertwines Metaplectic Quadratic
-- statement:
--   Definitions and structural lemmas for Fock To Schwartz Intertwines Metaplectic Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockToSchwartzIntertwinesMetaplecticQuadratic.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
namespace GlobalTheory.RealLift.QuadFock
section Tensor
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
def atPlLin (w : ι) : Module.End ℂ (V w) →ₗ[ℂ] Module.End ℂ (⨂[ℂ] i, V i) :=
  (PiTensorProduct.mapMultilinear ℂ V V).toLinearMap (fun _ => LinearMap.id) w
end Tensor
variable {P Q R S : ℕ}
end GlobalTheory.RealLift.QuadFock
namespace GlobalTheory.RealLift.QuadFock
variable {P Q R S : ℕ}
def sgn (a : Ix P Q) (b : Ix R S) : ℝ := (lineSign a b).re
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def eS (w : ι) (a : Ix P Q) (b : Ix R S) (x : ℂ) : ι → Matrix (Ix P Q) (Ix R S) ℂ :=
  Pi.single w (Matrix.single a b x)
end GlobalTheory.RealLift.QuadFock
namespace GlobalTheory.RealLift.QuadFock
variable {P Q R S : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def cu (i : ι × Ix P Q × Ix R S × Bool) : ι → Matrix (Ix P Q) (Ix R S) ℂ :=
  if i.2.2.2 then (sgn i.2.1 i.2.2.1 / 2) • eS i.1 i.2.1 i.2.2.1 1
  else (-(sgn i.2.1 i.2.2.1 / 2)) • eS i.1 i.2.1 i.2.2.1 Complex.I
def cv (i : ι × Ix P Q × Ix R S × Bool) : ι → Matrix (Ix P Q) (Ix R S) ℂ :=
  if i.2.2.2 then eS i.1 i.2.1 i.2.2.1 Complex.I else eS i.1 i.2.1 i.2.2.1 1
end GlobalTheory.RealLift.QuadFock
namespace GlobalTheory.RealLift.QuadFock
end GlobalTheory.RealLift.QuadFock


