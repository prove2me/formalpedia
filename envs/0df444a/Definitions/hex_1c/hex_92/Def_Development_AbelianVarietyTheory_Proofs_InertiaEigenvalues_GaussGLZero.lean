-- Prove2me | Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussGLZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T20:26:13.465348+00:00
-- url     : https://prove2.me/theorems/1c929804-7200-53c4-a54d-8353f218c350
-- title:
--   Gauss GLZero
-- statement:
--   Definitions and structural lemmas for Gauss GLZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaussGLZero.lean

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.FlatConj
def gaussGL {k : Type} [Field k] [Fintype k] [DecidableEq k] (ψ : AddChar k ℂ) (ξ : kˣ →* ℂˣ) (r : ℕ) : ℂ :=
  ∑ x : GL (Fin r) k, (((ξ (Matrix.GeneralLinearGroup.det x))⁻¹ : ℂˣ) : ℂ) * ψ (Matrix.trace (x : Matrix (Fin r) (Fin r) k))
variable {E : Type} [Field E] [NumberField E]
def resField (PP : Formalism.L2.DIV.Pl E) : Field (Formalism.L2.DIV.kP PP) :=
  haveI := PP.isMaximal
  Ideal.Quotient.field PP.asIdeal
def resFintype (PP : Formalism.L2.DIV.Pl E) : Fintype (Formalism.L2.DIV.kP PP) :=
  haveI : Finite (Formalism.L2.DIV.kP PP) := Ideal.finiteQuotientOfFreeOfNeBot PP.asIdeal PP.ne_bot
  Fintype.ofFinite _
def gaussP (PP : Formalism.L2.DIV.Pl E) (ψ : AddChar (Formalism.L2.DIV.kP PP) ℂ) (ξ : (Formalism.L2.DIV.kP PP)ˣ →* ℂˣ) (r : ℕ) : ℂ :=
  @gaussGL (Formalism.L2.DIV.kP PP) (resField PP) (resFintype PP) (Classical.decEq _) ψ ξ r
end GlobalTheory.FlatConj


